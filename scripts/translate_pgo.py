#!/usr/bin/env python3
"""Translate ``rpylean`` with Clang/GCC Profile-Guided Optimization + ThinLTO.

Runs RPython ``--source`` to emit C sources + ``Makefile``, builds an
instrumented binary, profiles it on representative lean4export workloads
(both ``-j 1`` and ``-j auto``), and recompiles with PGO + ThinLTO.
"""

from pathlib import Path
import argparse
import os
import platform
import re
import shutil
import subprocess
import sys

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from _common import find_tests_dir, repo_root


def default_training_corpora() -> list[Path]:
    tests_dir = find_tests_dir()
    found: list[Path] = []
    if tests_dir is not None:
        for name in ("init.ndjson", "cedar.ndjson"):
            for p in (tests_dir / "good" / name, tests_dir / name):
                if p.is_file():
                    found.append(p)
                    break
    if not found:
        # Fallback to the largest cached arena renovation/tutorial fixtures
        # populated by `just test` / `just _ensure-tutorial-cache`.
        cache_root = repo_root() / ".cache"
        for sub in ("renovation", "tutorial"):
            good_dir = cache_root / sub / "good"
            if good_dir.is_dir():
                ranked = sorted(
                    good_dir.glob("*.ndjson"),
                    key=lambda p: (-p.stat().st_size, p.name),
                )
                found.extend(ranked[:5])
    if not found:
        # Final fallback to any bundled fixture in tests/.
        for p in sorted((repo_root() / "tests").rglob("*.ndjson")):
            found.append(p)
            if len(found) >= 5:
                break
    return found


def parse_makefile_var(makefile_text: str, name: str) -> str:
    """Extract a (possibly backslash-continued) variable value from Makefile."""
    lines = makefile_text.splitlines()
    pattern = re.compile(rf"^{re.escape(name)}\s*[:+?]?=(.*)$")
    for i, line in enumerate(lines):
        m = pattern.match(line)
        if m is not None:
            parts = [m.group(1).strip()]
            while parts[-1].endswith("\\") and i + 1 < len(lines):
                parts[-1] = parts[-1][:-1].strip()
                i += 1
                parts.append(lines[i].strip())
            return " ".join(p for p in parts if p)
    return ""


def detect_compiler(cc: str) -> str:
    try:
        out = subprocess.check_output(
            [cc, "--version"],
            stderr=subprocess.STDOUT,
            text=True,
        )
    except OSError:
        return "unknown"
    if "clang" in out.lower():
        return "clang"
    if "gcc" in out.lower() or "free software foundation" in out.lower():
        return "gcc"
    return "unknown"


def find_llvm_profdata() -> list[str]:
    if platform.system() == "Darwin" and shutil.which("xcrun"):
        return ["xcrun", "llvm-profdata"]
    for cand in (
        "llvm-profdata",
        "llvm-profdata-21",
        "llvm-profdata-20",
        "llvm-profdata-19",
        "llvm-profdata-18",
    ):
        if shutil.which(cand):
            return [cand]
    raise SystemExit("error: llvm-profdata not found (required for Clang PGO)")


def run_rpython_source(
    pypy: str,
    rpython: Path,
    target: Path,
    output: Path,
    extra_args: list[str],
) -> Path:
    cmd = [
        pypy,
        str(rpython),
        "--opt=jit",
        "--source",
        f"--output={output}",
        "--batch",
        *extra_args,
        str(target),
    ]
    print(f"[pgo] running: {' '.join(cmd)}", file=sys.stderr, flush=True)
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    assert proc.stdout is not None
    written_re = re.compile(r"\[translation:info\] written:\s+(\S+)")
    source_dir: Path | None = None
    for line in proc.stdout:
        sys.stderr.write(line)
        m = written_re.search(line)
        if m:
            source_dir = Path(m.group(1)).parent
    rc = proc.wait()
    if rc != 0:
        raise SystemExit(f"error: rpython --source exited with code {rc}")
    if source_dir is None or not (source_dir / "Makefile").is_file():
        raise SystemExit(
            "error: could not locate generated Makefile from rpython output"
        )
    return source_dir


def clean_compile_outputs(
    build_dir: Path,
    objects: list[str],
    precompiled_headers: list[str],
    target_name: str,
) -> None:
    for rel in (*objects, *precompiled_headers):
        (build_dir / rel).unlink(missing_ok=True)
    for p in build_dir.glob("*.o"):
        p.unlink(missing_ok=True)
    for p in build_dir.glob("*.gch"):
        p.unlink(missing_ok=True)
    (build_dir / target_name).unlink(missing_ok=True)


def clean_build_dir(
    build_dir: Path,
    objects: list[str],
    precompiled_headers: list[str],
    target_name: str,
) -> None:
    clean_compile_outputs(build_dir, objects, precompiled_headers, target_name)
    for p in build_dir.glob("*.profraw"):
        p.unlink(missing_ok=True)
    for p in build_dir.glob("*.gcda"):
        p.unlink(missing_ok=True)
    shutil.rmtree(build_dir / "pgo_data", ignore_errors=True)
    (build_dir / "rpylean.profdata").unlink(missing_ok=True)


def _join_flags(*flags: str) -> str:
    return " ".join(f for f in flags if f)


def run_make(
    build_dir: Path,
    jobs: int,
    cflagsextra: str,
    ldflagsextra: str,
) -> None:
    cmd = [
        "make",
        "-j",
        str(jobs),
        f"CFLAGSEXTRA={cflagsextra}",
        f"LDFLAGSEXTRA={ldflagsextra}",
    ]
    print(f"[pgo] running in {build_dir}: {' '.join(cmd)}", file=sys.stderr, flush=True)
    subprocess.run(cmd, cwd=build_dir, check=True)


def run_training(exe: Path, corpora: list[Path], env: dict[str, str]) -> None:
    for idx, corpus in enumerate(corpora):
        cmd = [str(exe), "check", "-j", "1", str(corpus)]
        print(f"[pgo] train (-j 1): {corpus.name}", file=sys.stderr, flush=True)
        subprocess.run(cmd, env=env, check=True)
        if idx == 0:
            # Also profile parallel prescan/preparse/fork paths on the first corpus.
            cmd_par = [str(exe), "check", "-j", "auto", str(corpus)]
            print(f"[pgo] train (-j auto): {corpus.name}", file=sys.stderr, flush=True)
            subprocess.run(cmd_par, env=env, check=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Build rpylean-c with PGO + ThinLTO.",
    )
    parser.add_argument("--pypy", default=os.environ.get("PYPY", "pypy"))
    parser.add_argument("--pypy-checkout", default=os.environ.get("PYPY_CHECKOUT", ""))
    parser.add_argument("--output", default=str(repo_root() / "rpylean-c"))
    parser.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 4)
    parser.add_argument("--no-lto", action="store_true", help="Disable LTO")
    parser.add_argument(
        "--no-native", action="store_true", help="Disable -mcpu=native / -march=native"
    )
    parser.add_argument(
        "--source-dir",
        type=Path,
        default=None,
        help="Reuse an existing RPython testing_1/ C source directory (skips rpython --source)",
    )
    parser.add_argument(
        "--train",
        action="append",
        type=Path,
        default=[],
        help="Training .ndjson corpus (repeatable; defaults to lean-kernel-arena init + cedar)",
    )
    args, rpython_extra = parser.parse_known_args(argv)

    output = Path(args.output).resolve()
    corpora = (
        [p.resolve() for p in args.train] if args.train else default_training_corpora()
    )
    if not corpora:
        raise SystemExit(
            "error: no training .ndjson corpora found; pass --train PATH or set LEAN_KERNEL_ARENA"
        )
    for c in corpora:
        if not c.is_file():
            raise SystemExit(f"error: training corpus not found: {c}")

    if args.source_dir is not None:
        build_dir = args.source_dir.resolve()
        if not (build_dir / "Makefile").is_file():
            raise SystemExit(f"error: Makefile not found in {build_dir}")
    else:
        if not args.pypy_checkout:
            raise SystemExit("error: --pypy-checkout or PYPY_CHECKOUT is required")
        rpython = Path(args.pypy_checkout) / "rpython" / "bin" / "rpython"
        target = repo_root() / "targetrpylean.py"
        build_dir = run_rpython_source(
            args.pypy, rpython, target, output, rpython_extra
        )

    makefile_text = (build_dir / "Makefile").read_text()
    cc = parse_makefile_var(makefile_text, "CC") or "cc"
    target_name = parse_makefile_var(makefile_text, "TARGET") or "rpylean-c"
    objects = parse_makefile_var(makefile_text, "OBJECTS").split()
    precompiled_headers = parse_makefile_var(
        makefile_text, "PRECOMPILEDHEADERS"
    ).split()
    base_cflags = parse_makefile_var(makefile_text, "CFLAGSEXTRA")
    base_ldflags = parse_makefile_var(makefile_text, "LDFLAGSEXTRA")

    compiler = detect_compiler(cc)
    if compiler not in ("clang", "gcc"):
        raise SystemExit(f"error: unsupported compiler for PGO: {cc!r}")

    arch_flags = ""
    if not args.no_native:
        if platform.machine().lower() in ("arm64", "aarch64") and compiler == "clang":
            arch_flags = "-mcpu=native"
        else:
            arch_flags = "-march=native"

    lto_flags = ""
    if not args.no_lto:
        lto_flags = "-flto=thin" if compiler == "clang" else "-flto=auto"

    clean_build_dir(build_dir, objects, precompiled_headers, target_name)
    exe = build_dir / target_name

    train_env = os.environ.copy()
    if compiler == "clang":
        profdata = build_dir / "rpylean.profdata"
        gen_flag = "-fprofile-instr-generate"
        gen_extra_cflags: tuple[str, ...] = ()
        use_flag = f"-fprofile-instr-use={profdata}"
        use_extra_cflags = (
            "-Wno-profile-instr-out-of-date",
            "-Wno-profile-instr-unprofiled",
        )
        use_extra_ldflags: tuple[str, ...] = ()
        train_env["LLVM_PROFILE_FILE"] = str(build_dir / "train_%p.profraw")
    else:
        profdir = build_dir / "pgo_data"
        profdir.mkdir(exist_ok=True)
        gen_flag = f"-fprofile-generate={profdir}"
        gen_extra_cflags = ("-fprofile-update=prefer-atomic",)
        use_flag = f"-fprofile-use={profdir}"
        use_extra_cflags = ("-fprofile-correction", "-Wno-missing-profile")
        use_extra_ldflags = use_extra_cflags

    # Pass 1: build instrumented binary and collect training profiles.
    run_make(
        build_dir,
        args.jobs,
        _join_flags(base_cflags, lto_flags, arch_flags, gen_flag, *gen_extra_cflags),
        _join_flags(base_ldflags, lto_flags, gen_flag),
    )
    run_training(exe, corpora, train_env)

    if compiler == "clang":
        profraws = sorted(build_dir.glob("train_*.profraw"))
        if not profraws:
            raise SystemExit("error: no .profraw files produced during PGO training")
        merge_cmd = [
            *find_llvm_profdata(),
            "merge",
            f"-output={profdata}",
            *(str(p) for p in profraws),
        ]
        print(
            f"[pgo] merging {len(profraws)} profile files", file=sys.stderr, flush=True
        )
        subprocess.run(merge_cmd, check=True)
    elif not any(profdir.rglob("*.gcda")):
        raise SystemExit("error: no .gcda files produced during PGO training")

    # Pass 2: rebuild with collected profile data.
    clean_compile_outputs(build_dir, objects, precompiled_headers, target_name)

    run_make(
        build_dir,
        args.jobs,
        _join_flags(base_cflags, lto_flags, arch_flags, use_flag, *use_extra_cflags),
        _join_flags(base_ldflags, lto_flags, use_flag, *use_extra_ldflags),
    )

    tmp_out = output.with_name(output.name + ".pgo.tmp")
    shutil.copy2(exe, tmp_out)
    os.replace(tmp_out, output)
    print(f"[pgo] built PGO binary: {output}", file=sys.stderr, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
