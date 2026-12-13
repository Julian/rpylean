"""Shared stdlib-only helpers for rpylean developer scripts."""

from dataclasses import dataclass
from pathlib import Path
import os
import re
import resource
import subprocess

RE_DARWIN_TIME = re.compile(
    r"^\s*([\d.]+)\s+real\s+([\d.]+)\s+user\s+([\d.]+)\s+sys", re.MULTILINE
)
RE_DARWIN_RSS = re.compile(r"^\s*(\d+)\s+maximum resident set size", re.MULTILINE)
RE_DARWIN_INST = re.compile(r"^\s*(\d+)\s+instructions retired", re.MULTILINE)
RE_DARWIN_CYC = re.compile(r"^\s*(\d+)\s+cycles elapsed", re.MULTILINE)
RE_DARWIN_FOOT = re.compile(r"^\s*(\d+)\s+peak memory footprint", re.MULTILINE)
RE_DARWIN_ICX = re.compile(r"^\s*(\d+)\s+involuntary context switches", re.MULTILINE)
RE_DARWIN_RECLAIMS = re.compile(r"^\s*(\d+)\s+page reclaims", re.MULTILINE)

RE_JIT_TRACING = re.compile(r"^Tracing:\s+\d+\s+([\d.]+)", re.MULTILINE)
RE_JIT_BACKEND = re.compile(r"^Backend:\s+\d+\s+([\d.]+)", re.MULTILINE)
RE_JIT_LOOPS = re.compile(r"^Total # of loops:\s*(\d+)", re.MULTILINE)
RE_JIT_BRIDGES = re.compile(r"^Total # of bridges:\s*(\d+)", re.MULTILINE)
RE_JIT_ABORT = re.compile(r"^abort:[^:]+:\s*(\d+)", re.MULTILINE)
RE_JIT_OPT_OPS = re.compile(r"^opt ops:\s*(\d+)", re.MULTILINE)


@dataclass(frozen=True)
class DarwinTimeMetrics:
    real_s: float | None
    user_s: float | None
    sys_s: float | None
    inst: int | None
    cyc: int | None
    foot_bytes: int | None
    rss_bytes: int | None
    icx: int | None
    reclaims: int | None


@dataclass(frozen=True)
class JitSummary:
    loops: int
    bridges: int
    aborts: int
    tracing_s: float
    backend_s: float
    opt_ops: int

    @property
    def compile_s(self) -> float:
        return self.tracing_s + self.backend_s


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def find_tests_dir(explicit: Path | None = None) -> Path | None:
    candidates: list[Path] = []
    if explicit is not None:
        candidates.append(explicit)
    for var, suffix in (
        ("LEAN_KERNEL_ARENA_TESTS", ()),
        ("LEAN_KERNEL_ARENA", ("_build", "tests")),
    ):
        val = os.environ.get(var)
        if val:
            candidates.append(Path(val).joinpath(*suffix))
    candidates.append(repo_root().parent / "lean-kernel-arena" / "_build" / "tests")
    for path in candidates:
        if path.is_dir():
            return path
    return None


def resolve_corpus(
    spec: str,
    tests_dir: Path | None,
    *,
    error_cls: type[Exception] = FileNotFoundError,
) -> tuple[str, Path]:
    direct = Path(spec)
    if direct.is_file():
        return direct.stem, direct.resolve()
    if tests_dir is None:
        raise error_cls(
            f"Corpus '{spec}' is not a file path and lean-kernel-arena `_build/tests` "
            "was not found. Pass --tests-dir PATH or set LEAN_KERNEL_ARENA_TESTS."
        )
    candidate = tests_dir / (spec if spec.endswith(".ndjson") else f"{spec}.ndjson")
    if not candidate.is_file():
        raise error_cls(f"Corpus not found: {candidate}")
    return candidate.stem, candidate


def binary_supports_jobs(path: Path) -> bool:
    try:
        r = subprocess.run(
            [str(path), "check", "--help"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        return "--jobs" in (r.stdout or "") + (r.stderr or "")
    except (OSError, subprocess.SubprocessError):
        return False


def grow_stack_preexec() -> None:
    """Raise RLIMIT_STACK in a child before exec (pairs with `RPYLEAN_STACK_GROWN=1`)."""
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = hard if hard != resource.RLIM_INFINITY else 1024 * 1024 * 1024
        if target > soft:
            resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
    except (ValueError, OSError):
        pass


def parse_darwin_time_l(stderr: str) -> DarwinTimeMetrics:
    """Parse `/usr/bin/time -l` stderr output on macOS."""
    m_time = RE_DARWIN_TIME.search(stderr)
    m_rss = RE_DARWIN_RSS.search(stderr)
    m_inst = RE_DARWIN_INST.search(stderr)
    m_cyc = RE_DARWIN_CYC.search(stderr)
    m_foot = RE_DARWIN_FOOT.search(stderr)
    m_icx = RE_DARWIN_ICX.search(stderr)
    m_recl = RE_DARWIN_RECLAIMS.search(stderr)
    return DarwinTimeMetrics(
        real_s=float(m_time.group(1)) if m_time else None,
        user_s=float(m_time.group(2)) if m_time else None,
        sys_s=float(m_time.group(3)) if m_time else None,
        inst=int(m_inst.group(1)) if m_inst else None,
        cyc=int(m_cyc.group(1)) if m_cyc else None,
        foot_bytes=int(m_foot.group(1)) if m_foot else None,
        rss_bytes=int(m_rss.group(1)) if m_rss else None,
        icx=int(m_icx.group(1)) if m_icx else None,
        reclaims=int(m_recl.group(1)) if m_recl else None,
    )


def parse_jit_summary_text(txt: str) -> JitSummary:
    """Parse RPython `PYPYLOG=jit-summary:` output."""
    m_tr = RE_JIT_TRACING.search(txt)
    m_be = RE_JIT_BACKEND.search(txt)
    m_lp = RE_JIT_LOOPS.search(txt)
    m_br = RE_JIT_BRIDGES.search(txt)
    m_op = RE_JIT_OPT_OPS.search(txt)
    return JitSummary(
        loops=int(m_lp.group(1)) if m_lp else 0,
        bridges=int(m_br.group(1)) if m_br else 0,
        aborts=sum(int(m.group(1)) for m in RE_JIT_ABORT.finditer(txt)),
        tracing_s=float(m_tr.group(1)) if m_tr else 0.0,
        backend_s=float(m_be.group(1)) if m_be else 0.0,
        opt_ops=int(m_op.group(1)) if m_op else 0,
    )
