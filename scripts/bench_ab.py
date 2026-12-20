#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.14"
# dependencies = [
#     "click>=8.1",
#     "rich>=13.0",
# ]
# ///
"""Sequential A/B performance and soundness verifier for translated `rpylean-c`.

Compares a baseline binary against a candidate binary (default: `./rpylean-c`)
across:
  1. Lean Kernel Arena `perf/*.ndjson` soundness/performance fixtures.
  2. `translated-tests/` (via `just test-translated`).
  3. Sequential back-to-back (and optionally interleaved multi-run) A/B runs on
     arena corpora (default: init, std, cedar, cslib, navier-stokes-euler),
     measuring instructions retired, cycles elapsed, IPC, wall/user/sys time,
     and peak memory footprint.

Typical workflow (`/*rpylean-c*` is gitignored):
  # 1. Build and save a baseline before making edits
  just translate --batch && cp rpylean-c rpylean-c-base

  # 2. Make edits, run unit tests, rebuild candidate
  just test && just translate --batch

  # 3. Verify soundness and benchmark A/B
  just bench ./rpylean-c-base

  # Code-cleanup / refactoring gate (single-threaded -j 1 + parallel -j auto +
  # COW page-reclaim + deterministic GC peak/alloc + hardware-counter JIT/COW
  # perf-fixture + decl-count soundness + icx-skew gates):
  just bench-gate ./rpylean-c-base

  # Same, filtering out a known pre-existing external arena failure if needed:
  just bench-gate ./rpylean-c-base --translated-k "not inductive-split-all"

  # Fast inner-loop refactor check on the two heaviest non-mathlib corpora:
  just bench-gate ./rpylean-c-base --only-bench -c cslib -c navier-stokes-euler --runs 1

  # Multi-run interleaved median on selected corpora (or arbitrary .ndjson paths):
  just bench ./rpylean-c-base -c init -c std -c mathlib --runs 3
"""

from collections.abc import Iterator
from dataclasses import asdict, dataclass
from pathlib import Path
import contextlib
import glob
import hashlib
import json
import math
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

from rich import box
from rich.console import Console
from rich.table import Table
import click

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from _common import (
    binary_supports_jobs,
    find_tests_dir,
    grow_stack_preexec,
    parse_darwin_time_l,
    parse_jit_summary_text,
    repo_root,
)
from _common import (
    resolve_corpus as _resolve_corpus,
)

DEFAULT_CORPORA = ("init", "std", "cedar", "cslib", "navier-stokes-euler")
DEFAULT_PARALLEL_CORPORA = ("cslib", "navier-stokes-euler")
JIT_PERF_FIXTURES = (
    "gf3-matrix-product.ndjson",
    "grind-field-kernel-cancel.ndjson",
    "grind-ring-5.ndjson",
    "magma-list-deep-n21.ndjson",
    "magma-list-deep-n36.ndjson",
    "magma-string-n4.ndjson",
    "magma-string-pair-n9.ndjson",
    "unfold-before-literal-fallback.ndjson",
    "unit-like-eta-nested.ndjson",
)

RE_LINUX_PERF_INST = re.compile(r"^\s*([\d,]+)\s+instructions(?::\S*)?", re.MULTILINE)
RE_LINUX_PERF_CYC = re.compile(r"^\s*([\d,]+)\s+cycles(?::\S*)?", re.MULTILINE)
RE_LINUX_PERF_TIME = re.compile(r"^\s*([\d.]+)\s+seconds time elapsed", re.MULTILINE)
RE_LINUX_PERF_USER = re.compile(r"^\s*([\d.]+)\s+seconds user", re.MULTILINE)
RE_LINUX_PERF_SYS = re.compile(r"^\s*([\d.]+)\s+seconds sys", re.MULTILINE)
RE_LINUX_RSS_KB = re.compile(r"Maximum resident set size \(kbytes\):\s*(\d+)")
RE_LINUX_ICX = re.compile(r"Involuntary context switches:\s*(\d+)")
RE_LINUX_MINFLT = re.compile(r"Minor \(reclaiming a frame\) page faults:\s*(\d+)")

RE_SUMMARY = re.compile(
    r"summary:\s*(\d+)/(\d+)\s+decls\s+checked(?:,\s*peak\s+(\d+)\s+MB,\s*allocated\s+(\d+)\s+MB)?"
)

# Conservative estimate of kernel instructions charged per involuntary context
# switch on macOS arm64 (`ri_instructions`), used to detect icx-masked skew.
DARWIN_ICX_INST_EST = 9000

STATS_KEYS = (
    "summary:",
    "def_eq calls:",
    "def_eq false:",
    "def_eq eqv",
    "def_eq proof-irrel",
    "def_eq identity",
    "max per decl:",
    "k-like fired/bail",
    "whnf steps:",
    "beta reductions:",
    "iota fires:",
    "delta unfolds:",
    "native nat reductions:",
)

STATS_PARITY_PREFIXES = (
    "def_eq calls:",
    "def_eq false:",
    "def_eq eqv hits:",
    "def_eq proof-irrelevance hits:",
    "def_eq identity hits:",
    "max per decl:",
    "k-like fired/bail",
    "whnf steps:",
    "beta reductions:",
    "iota fires:",
    "delta unfolds:",
    "native nat reductions:",
)

_term = shutil.get_terminal_size((184, 25))
console = Console(
    highlight=False,
    width=max(184, _term.columns),
    height=_term.lines or 25,
)


@dataclass
class RunMetrics:
    real_s: float
    user_s: float
    sys_s: float
    inst: int | None
    cyc: int | None
    foot_mib: float | None
    rss_mib: float | None
    summary_lines: list[str]
    decls_checked: int | None = None
    decls_total: int | None = None
    gc_peak_mb: int | None = None
    gc_alloc_mb: int | None = None
    icx: int | None = None
    reclaims: int | None = None
    jit_loops: int | None = None
    jit_bridges: int | None = None
    jit_aborts: int | None = None
    jit_compile_s: float | None = None
    jit_opt_ops: int | None = None
    jit_opt_guards: int | None = None

    @property
    def ipc(self) -> float | None:
        if self.inst is not None and self.cyc:
            return self.inst / self.cyc
        return None


@dataclass
class AggregateMetrics:
    median: RunMetrics
    runs: list[RunMetrics]

    @property
    def inst_spread_pct(self) -> float | None:
        vals = [r.inst for r in self.runs if r.inst is not None]
        if len(vals) < 2 or not self.median.inst:
            return None
        return 100.0 * (max(vals) - min(vals)) / self.median.inst

    @property
    def cyc_spread_pct(self) -> float | None:
        vals = [r.cyc for r in self.runs if r.cyc is not None]
        if len(vals) < 2 or not self.median.cyc:
            return None
        return 100.0 * (max(vals) - min(vals)) / self.median.cyc

    @property
    def wall_spread_pct(self) -> float | None:
        vals = [r.real_s for r in self.runs]
        if len(vals) < 2 or not self.median.real_s:
            return None
        return 100.0 * (max(vals) - min(vals)) / self.median.real_s

    @property
    def user_spread_pct(self) -> float | None:
        vals = [r.user_s for r in self.runs]
        if len(vals) < 2 or not self.median.user_s:
            return None
        return 100.0 * (max(vals) - min(vals)) / self.median.user_s

    @property
    def reclaims_spread_pct(self) -> float | None:
        vals = [r.reclaims for r in self.runs if r.reclaims is not None]
        if len(vals) < 2 or not self.median.reclaims:
            return None
        return 100.0 * (max(vals) - min(vals)) / self.median.reclaims


def resolve_corpus(spec: str, tests_dir: Path | None) -> tuple[str, Path]:
    return _resolve_corpus(spec, tests_dir, error_cls=click.ClickException)


def binary_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()[:12]


def binary_version(path: Path) -> str:
    try:
        r = subprocess.run(
            [str(path), "--version"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        out = (r.stdout or r.stderr).strip().splitlines()
        if r.returncode == 0 and out:
            return out[0]
    except OSError, subprocess.SubprocessError:
        return ""
    return ""


def _extract_stats(stdout: str, stderr: str) -> list[str]:
    return [
        line.strip()
        for line in (stdout + "\n" + stderr).splitlines()
        if any(k in line for k in STATS_KEYS)
    ]


def _parse_summary_metrics(
    summary_lines: list[str],
) -> tuple[int | None, int | None, int | None, int | None]:
    for line in summary_lines:
        m = RE_SUMMARY.search(line)
        if m:
            checked = int(m.group(1))
            total = int(m.group(2))
            gc_peak = int(m.group(3)) if m.group(3) is not None else None
            gc_alloc = int(m.group(4)) if m.group(4) is not None else None
            return checked, total, gc_peak, gc_alloc
    return None, None, None, None


def _parse_jit_summary(
    path: str,
) -> tuple[
    int | None, int | None, int | None, float | None, int | None, int | None
]:
    if not os.path.exists(path):
        return None, None, None, None, None, None
    txt = Path(path).read_text(errors="replace")
    if not txt.strip():
        return 0, 0, 0, 0.0, 0, 0
    js = parse_jit_summary_text(txt)
    return js.loops, js.bridges, js.aborts, js.compile_s, js.opt_ops, js.opt_guards


def _run_darwin(
    binary: Path,
    corpus_path: Path,
    extra: tuple[str, ...],
    pre_args: tuple[str, ...] = (),
    track_jit: bool = True,
) -> RunMetrics:
    env = os.environ.copy()
    env["RPYLEAN_STACK_GROWN"] = "1"
    jit_log: str | None = None
    if track_jit and "--jit" not in pre_args:
        fd, jit_log = tempfile.mkstemp(prefix="rpylean-jit-", suffix=".log")
        os.close(fd)
        env["PYPYLOG"] = f"jit-summary:{jit_log}"
    try:
        r = subprocess.run(
            [
                "/usr/bin/time",
                "-l",
                str(binary),
                *pre_args,
                "check",
                *extra,
                str(corpus_path),
            ],
            capture_output=True,
            text=True,
            env=env,
            preexec_fn=grow_stack_preexec,
            check=False,
        )
        if r.returncode != 0:
            raise click.ClickException(
                f"{binary.name} failed on {corpus_path.name} (rc={r.returncode}):\n"
                f"{r.stderr[-600:]}"
            )
        err = r.stderr
        dm = parse_darwin_time_l(err)
        if dm.real_s is None or dm.user_s is None or dm.sys_s is None:
            raise click.ClickException(
                f"Could not parse `/usr/bin/time -l` output:\n{err[-400:]}"
            )
        jl, jb, ja, jc, jo, jg = (
            _parse_jit_summary(jit_log)
            if jit_log
            else (None, None, None, None, None, None)
        )
        summary_lines = _extract_stats(r.stdout, err)
        dc, dt, gp, ga = _parse_summary_metrics(summary_lines)
        return RunMetrics(
            real_s=dm.real_s,
            user_s=dm.user_s,
            sys_s=dm.sys_s,
            inst=dm.inst,
            cyc=dm.cyc,
            foot_mib=dm.foot_bytes / (1024 * 1024) if dm.foot_bytes is not None else None,
            rss_mib=dm.rss_bytes / (1024 * 1024) if dm.rss_bytes is not None else None,
            summary_lines=summary_lines,
            decls_checked=dc,
            decls_total=dt,
            gc_peak_mb=gp,
            gc_alloc_mb=ga,
            icx=dm.icx,
            reclaims=dm.reclaims,
            jit_loops=jl,
            jit_bridges=jb,
            jit_aborts=ja,
            jit_compile_s=jc,
            jit_opt_ops=jo,
            jit_opt_guards=jg,
        )
    finally:
        if jit_log and os.path.exists(jit_log):
            os.unlink(jit_log)


def _run_linux(
    binary: Path,
    corpus_path: Path,
    extra: tuple[str, ...],
    pre_args: tuple[str, ...] = (),
    track_jit: bool = True,
) -> RunMetrics:
    cmd = [str(binary), *pre_args, "check", *extra, str(corpus_path)]
    env = os.environ.copy()
    env["RPYLEAN_STACK_GROWN"] = "1"
    jit_log: str | None = None
    preexec = grow_stack_preexec
    if track_jit and "--jit" not in pre_args:
        fd, jit_log = tempfile.mkstemp(prefix="rpylean-jit-", suffix=".log")
        os.close(fd)
        env["PYPYLOG"] = f"jit-summary:{jit_log}"
    try:
        if shutil.which("perf"):
            r = subprocess.run(
                ["perf", "stat", "-e", "instructions,cycles", "--", *cmd],
                capture_output=True,
                text=True,
                env=env,
                preexec_fn=preexec,
                check=False,
            )
            if r.returncode != 0:
                raise click.ClickException(
                    f"{binary.name} failed on {corpus_path.name} (rc={r.returncode}):\n"
                    f"{r.stderr[-600:]}"
                )
            err = r.stderr
            m_inst = RE_LINUX_PERF_INST.search(err)
            m_cyc = RE_LINUX_PERF_CYC.search(err)
            m_real = RE_LINUX_PERF_TIME.search(err)
            m_user = RE_LINUX_PERF_USER.search(err)
            m_sys = RE_LINUX_PERF_SYS.search(err)
            jl, jb, ja, jc, jo, jg = (
                _parse_jit_summary(jit_log)
                if jit_log
                else (None, None, None, None, None, None)
            )
            summary_lines = _extract_stats(r.stdout, err)
            dc, dt, gp, ga = _parse_summary_metrics(summary_lines)
            return RunMetrics(
                real_s=float(m_real.group(1)) if m_real else 0.0,
                user_s=float(m_user.group(1)) if m_user else 0.0,
                sys_s=float(m_sys.group(1)) if m_sys else 0.0,
                inst=int(m_inst.group(1).replace(",", "")) if m_inst else None,
                cyc=int(m_cyc.group(1).replace(",", "")) if m_cyc else None,
                foot_mib=None,
                rss_mib=None,
                summary_lines=summary_lines,
                decls_checked=dc,
                decls_total=dt,
                gc_peak_mb=gp,
                gc_alloc_mb=ga,
                jit_loops=jl,
                jit_bridges=jb,
                jit_aborts=ja,
                jit_compile_s=jc,
                jit_opt_ops=jo,
                jit_opt_guards=jg,
            )
        t0 = time.perf_counter()
        if Path("/usr/bin/time").exists():
            r = subprocess.run(
                ["/usr/bin/time", "-v", *cmd],
                capture_output=True,
                text=True,
                env=env,
                preexec_fn=preexec,
                check=False,
            )
        else:
            r = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                env=env,
                preexec_fn=preexec,
                check=False,
            )
        real_s = time.perf_counter() - t0
        if r.returncode != 0:
            raise click.ClickException(
                f"{binary.name} failed on {corpus_path.name} (rc={r.returncode}):\n"
                f"{r.stderr[-600:]}"
            )
        m_rss = RE_LINUX_RSS_KB.search(r.stderr)
        m_icx = RE_LINUX_ICX.search(r.stderr)
        m_recl = RE_LINUX_MINFLT.search(r.stderr)
        jl, jb, ja, jc, jo, jg = (
            _parse_jit_summary(jit_log)
            if jit_log
            else (None, None, None, None, None, None)
        )
        summary_lines = _extract_stats(r.stdout, r.stderr)
        dc, dt, gp, ga = _parse_summary_metrics(summary_lines)
        return RunMetrics(
            real_s=real_s,
            user_s=real_s,
            sys_s=0.0,
            inst=None,
            cyc=None,
            foot_mib=None,
            rss_mib=int(m_rss.group(1)) / 1024.0 if m_rss else None,
            summary_lines=summary_lines,
            decls_checked=dc,
            decls_total=dt,
            gc_peak_mb=gp,
            gc_alloc_mb=ga,
            icx=int(m_icx.group(1)) if m_icx else None,
            reclaims=int(m_recl.group(1)) if m_recl else None,
            jit_loops=jl,
            jit_bridges=jb,
            jit_aborts=ja,
            jit_compile_s=jc,
            jit_opt_ops=jo,
            jit_opt_guards=jg,
        )
    finally:
        if jit_log and os.path.exists(jit_log):
            os.unlink(jit_log)


def run_one(
    label: str,
    binary: Path,
    corpus_name: str,
    corpus_path: Path,
    extra: tuple[str, ...] = (),
    pre_args: tuple[str, ...] = (),
    quiet: bool = False,
    track_jit: bool = True,
    parallel_mode: bool = False,
) -> RunMetrics:
    eff_track_jit = track_jit and not parallel_mode
    if platform.system() == "Darwin":
        m = _run_darwin(binary, corpus_path, extra, pre_args, eff_track_jit)
    else:
        m = _run_linux(binary, corpus_path, extra, pre_args, eff_track_jit)
    if not quiet:
        parts = [
            f"{label:14s}",
            f"{corpus_name:20s}",
            f"real={m.real_s:6.2f}s user={m.user_s:6.2f}s sys={m.sys_s:5.2f}s",
        ]
        if not parallel_mode:
            if m.inst is not None:
                parts.append(f"inst={m.inst / 1e9:7.2f}G")
            if m.cyc is not None:
                parts.append(f"cyc={m.cyc / 1e9:6.2f}G")
            if m.ipc is not None:
                parts.append(f"ipc={m.ipc:.2f}")
        elif m.reclaims is not None:
            parts.append(f"recl={m.reclaims:9,d}")
        if m.foot_mib is not None:
            parts.append(f"foot={m.foot_mib:7.1f}MiB")
        if m.rss_mib is not None:
            parts.append(f"rss={m.rss_mib:6.1f}MiB")
        if m.icx is not None:
            parts.append(f"icx={m.icx}")
        if m.jit_loops is not None and (m.jit_loops > 0 or (m.jit_bridges or 0) > 0):
            ms = round((m.jit_compile_s or 0.0) * 1000)
            parts.append(f"jit={m.jit_loops}L/{m.jit_bridges}B({ms}ms)")
        console.print("  ".join(parts))
        for line in m.summary_lines:
            console.print(f"    [dim]{line}[/dim]")
    return m


def aggregate(runs: list[RunMetrics]) -> AggregateMetrics:
    if len(runs) == 1:
        return AggregateMetrics(median=runs[0], runs=runs)
    insts = [r.inst for r in runs if r.inst is not None]
    cycs = [r.cyc for r in runs if r.cyc is not None]
    foots = [r.foot_mib for r in runs if r.foot_mib is not None]
    rsss = [r.rss_mib for r in runs if r.rss_mib is not None]
    dchecked = [r.decls_checked for r in runs if r.decls_checked is not None]
    dtotal = [r.decls_total for r in runs if r.decls_total is not None]
    gc_peaks = [r.gc_peak_mb for r in runs if r.gc_peak_mb is not None]
    gc_allocs = [r.gc_alloc_mb for r in runs if r.gc_alloc_mb is not None]
    icxs = [r.icx for r in runs if r.icx is not None]
    recls = [r.reclaims for r in runs if r.reclaims is not None]
    jloops = [r.jit_loops for r in runs if r.jit_loops is not None]
    jbridges = [r.jit_bridges for r in runs if r.jit_bridges is not None]
    jaborts = [r.jit_aborts for r in runs if r.jit_aborts is not None]
    jcomps = [r.jit_compile_s for r in runs if r.jit_compile_s is not None]
    jops = [r.jit_opt_ops for r in runs if r.jit_opt_ops is not None]
    jguards = [r.jit_opt_guards for r in runs if r.jit_opt_guards is not None]
    med = RunMetrics(
        real_s=statistics.median(r.real_s for r in runs),
        user_s=statistics.median(r.user_s for r in runs),
        sys_s=statistics.median(r.sys_s for r in runs),
        inst=int(statistics.median(insts)) if insts else None,
        cyc=int(statistics.median(cycs)) if cycs else None,
        foot_mib=statistics.median(foots) if foots else None,
        rss_mib=statistics.median(rsss) if rsss else None,
        summary_lines=runs[-1].summary_lines,
        decls_checked=min(dchecked) if dchecked else None,
        decls_total=max(dtotal) if dtotal else None,
        gc_peak_mb=int(statistics.median(gc_peaks)) if gc_peaks else None,
        gc_alloc_mb=int(statistics.median(gc_allocs)) if gc_allocs else None,
        icx=int(statistics.median(icxs)) if icxs else None,
        reclaims=int(statistics.median(recls)) if recls else None,
        jit_loops=int(statistics.median(jloops)) if jloops else None,
        jit_bridges=int(statistics.median(jbridges)) if jbridges else None,
        jit_aborts=int(statistics.median(jaborts)) if jaborts else None,
        jit_compile_s=statistics.median(jcomps) if jcomps else None,
        jit_opt_ops=int(statistics.median(jops)) if jops else None,
        jit_opt_guards=int(statistics.median(jguards)) if jguards else None,
    )
    return AggregateMetrics(median=med, runs=runs)


def _check_decl_counts(
    prefix: str, old: RunMetrics, new: RunMetrics, regressions: list[str]
) -> None:
    if old.decls_checked is not None or new.decls_checked is not None:
        if old.decls_checked != new.decls_checked or old.decls_total != new.decls_total:
            regressions.append(
                f"{prefix}: decl count mismatch "
                f"{old.decls_checked}/{old.decls_total} -> {new.decls_checked}/{new.decls_total}"
            )
        elif (
            new.decls_checked is not None
            and new.decls_total is not None
            and new.decls_checked != new.decls_total
        ):
            regressions.append(
                f"{prefix}: incomplete check ({new.decls_checked}/{new.decls_total} decls)"
            )


def _check_gc_stats(
    prefix: str,
    old: RunMetrics,
    new: RunMetrics,
    regressions: list[str],
    max_gc_peak_reg: float | None,
    max_gc_alloc_reg: float | None,
    *,
    abs_floor_mb: int = 4,
    require_present: bool = False,
) -> None:
    if require_present and old.gc_peak_mb is not None and new.gc_peak_mb is None:
        regressions.append(
            f"{prefix}: missing GC peak/allocated summary stats in candidate"
        )
        return
    if (
        max_gc_peak_reg is not None
        and old.gc_peak_mb is not None
        and new.gc_peak_mb is not None
    ):
        abs_p = new.gc_peak_mb - old.gc_peak_mb
        dp = pct_delta(float(old.gc_peak_mb), float(new.gc_peak_mb))
        if abs_p > abs_floor_mb and dp > max_gc_peak_reg:
            regressions.append(
                f"{prefix}: GC peak regressed {old.gc_peak_mb} -> {new.gc_peak_mb} MB "
                f"({dp:+.2f}%, limit {max_gc_peak_reg:+.2f}% / +{abs_floor_mb} MB)"
            )
    if (
        max_gc_alloc_reg is not None
        and old.gc_alloc_mb is not None
        and new.gc_alloc_mb is not None
    ):
        abs_a = new.gc_alloc_mb - old.gc_alloc_mb
        da = pct_delta(float(old.gc_alloc_mb), float(new.gc_alloc_mb))
        if abs_a > abs_floor_mb and da > max_gc_alloc_reg:
            regressions.append(
                f"{prefix}: GC allocated regressed {old.gc_alloc_mb} -> {new.gc_alloc_mb} MB "
                f"({da:+.2f}%, limit {max_gc_alloc_reg:+.2f}% / +{abs_floor_mb} MB)"
            )


def _check_jit_invariants(
    prefix: str,
    old: RunMetrics,
    new: RunMetrics,
    regressions: list[str],
    *,
    max_opt_ops_reg: float = 15.0,
    min_opt_ops_for_gate: int = 1000,
) -> None:
    old_loops = old.jit_loops or 0
    new_loops = new.jit_loops or 0
    old_bridges = old.jit_bridges or 0
    new_bridges = new.jit_bridges or 0
    old_aborts = old.jit_aborts or 0
    new_aborts = new.jit_aborts or 0
    old_ops = old.jit_opt_ops or 0
    new_ops = new.jit_opt_ops or 0

    if old_loops > 0 and new_loops == 0:
        regressions.append(f"{prefix}: JIT loops dropped from {old_loops} to 0")
    if (
        old.jit_aborts is not None
        and new.jit_aborts is not None
        and new_aborts > old_aborts
    ):
        regressions.append(
            f"{prefix}: JIT aborts increased {old_aborts} -> {new_aborts}"
        )
    if old_loops > 0:
        bridge_limit = old_bridges + max(4, int(old_bridges * 0.25))
        if new_bridges > bridge_limit:
            regressions.append(
                f"{prefix}: JIT bridges regressed {old_bridges} -> {new_bridges} "
                f"(limit {bridge_limit})"
            )
    if old_ops >= min_opt_ops_for_gate and new_ops > 0:
        dops = pct_delta(float(old_ops), float(new_ops))
        if dops > max_opt_ops_reg:
            regressions.append(
                f"{prefix}: JIT opt_ops bloated {old_ops} -> {new_ops} "
                f"({dops:+.1f}%, limit +{max_opt_ops_reg:.0f}%)"
            )


def _fmt_jit_cell(old: RunMetrics, new: RunMetrics) -> str:
    if new.jit_loops is None:
        return "n/a"
    ms = round((new.jit_compile_s or 0.0) * 1000)
    show_ab = (old.jit_aborts or 0) > 0 or (new.jit_aborts or 0) > 0

    def _tok(m: RunMetrics) -> str:
        base = f"{m.jit_loops}/{m.jit_bridges}"
        if show_ab:
            base += f"/{m.jit_aborts or 0}Ab"
        return base

    new_tok = _tok(new)
    if old.jit_loops is not None and _tok(old) != new_tok:
        return f"{_tok(old)}->{new_tok} ({ms}ms)"
    return f"{new_tok} ({ms}ms)"


def style_gc_delta(
    old_p: int | None, new_p: int | None, old_a: int | None, new_a: int | None
) -> str:
    if old_p is None or new_p is None or old_a is None or new_a is None:
        return "n/a"
    dp = new_p - old_p
    da = new_a - old_a
    text = f"{dp:+d}/{da:+d}MB"
    if dp >= 5:
        return f"[red]{text}[/red]"
    if dp <= -5:
        return f"[green]{text}[/green]"
    return f"[dim]{text}[/dim]"


def _parse_stats_parity_map(summary_lines: list[str]) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in summary_lines:
        for pref in STATS_PARITY_PREFIXES:
            if line.startswith(pref):
                out[pref] = line[len(pref) :].strip()
                break
    return out


def run_stats_parity_check(
    baseline: Path,
    candidate: Path,
    corpus_name: str,
    corpus_path: Path,
) -> list[str]:
    """Run `-j 1 --stats` on baseline and candidate and require exact parity
    of every deterministic kernel reduction counter and max table census."""
    old_extra: tuple[str, ...] = (
        ("-j", "1", "--stats") if binary_supports_jobs(baseline) else ("--stats",)
    )
    new_extra: tuple[str, ...] = (
        ("-j", "1", "--stats") if binary_supports_jobs(candidate) else ("--stats",)
    )
    om = run_one(
        baseline.name,
        baseline,
        corpus_name,
        corpus_path,
        extra=old_extra,
        quiet=True,
        track_jit=False,
    )
    nm = run_one(
        candidate.name,
        candidate,
        corpus_name,
        corpus_path,
        extra=new_extra,
        quiet=True,
        track_jit=False,
    )
    regressions: list[str] = []
    prefix = f"stats-parity/{corpus_name}"
    _check_decl_counts(prefix, om, nm, regressions)
    old_map = _parse_stats_parity_map(om.summary_lines)
    new_map = _parse_stats_parity_map(nm.summary_lines)
    if not old_map or not new_map:
        regressions.append(
            f"{prefix}: missing --stats output (baseline={len(old_map)}, candidate={len(new_map)})"
        )
    else:
        for key in STATS_PARITY_PREFIXES:
            ov = old_map.get(key)
            nv = new_map.get(key)
            if ov != nv:
                regressions.append(f"{prefix}: `{key}` drifted `{ov}` -> `{nv}`")
    if not regressions:
        deq = new_map.get("def_eq calls:", "?")
        whnf = new_map.get("whnf steps:", "?")
        beta = new_map.get("beta reductions:", "?")
        console.print(
            f"[green]Stats parity ({corpus_name}):[/green] EXACT MATCH "
            f"[dim](def_eq={deq}, whnf={whnf}, beta={beta})[/dim]"
        )
    else:
        console.print(f"[red]Stats parity ({corpus_name}):[/red] DRIFT DETECTED")
    return regressions


def run_limits_check(
    baseline: Path,
    candidate: Path,
    corpus_name: str,
    corpus_path: Path,
    jit_fixture: Path | None = None,
) -> list[str]:
    """Verify the `has_limits=True` / `def_eq_hooked=True` path via
    `--max-wall-time-per-decl 60s` on a corpus and (optionally) a JIT fixture."""
    old_j1: tuple[str, ...] = ("-j", "1") if binary_supports_jobs(baseline) else ()
    new_j1: tuple[str, ...] = ("-j", "1") if binary_supports_jobs(candidate) else ()
    limit_args = ("--max-wall-time-per-decl", "60s")
    regressions: list[str] = []
    notes: list[str] = []

    targets: list[tuple[str, Path, float, bool]] = [
        (corpus_name, corpus_path, 1.5, False)
    ]
    if jit_fixture is not None and jit_fixture.is_file():
        targets.append((jit_fixture.stem, jit_fixture, 2.5, True))

    for tname, tpath, inst_lim, check_jit in targets:
        om = run_one(
            baseline.name,
            baseline,
            tname,
            tpath,
            extra=old_j1 + limit_args,
            quiet=True,
            track_jit=check_jit,
        )
        nm = run_one(
            candidate.name,
            candidate,
            tname,
            tpath,
            extra=new_j1 + limit_args,
            quiet=True,
            track_jit=check_jit,
        )
        prefix = f"limits/{tname}"
        _check_decl_counts(prefix, om, nm, regressions)
        if check_jit:
            _check_jit_invariants(
                prefix,
                om,
                nm,
                regressions,
                max_opt_ops_reg=15.0,
                min_opt_ops_for_gate=500,
            )
        if om.inst is not None and nm.inst is not None and om.inst > 0:
            di = pct_delta(float(om.inst), float(nm.inst))
            notes.append(f"{tname} inst={di:+.2f}%")
            if di > inst_lim:
                regressions.append(
                    f"{prefix}: instructions regressed {om.inst / 1e9:.2f}G -> "
                    f"{nm.inst / 1e9:.2f}G ({di:+.2f}%, limit +{inst_lim:.1f}%)"
                )
        else:
            notes.append(f"{tname} wall={om.real_s:.2f}s->{nm.real_s:.2f}s")
    status = (
        "[green]Limits check (--max-wall-time-per-decl 60s):[/green] PASSED"
        if not regressions
        else "[red]Limits check (--max-wall-time-per-decl 60s):[/red] REGRESSED"
    )
    console.print(f"{status}  [dim]({', '.join(notes)})[/dim]")
    return regressions


def run_perf_fixtures(
    binary: Path,
    tests_dir: Path | None,
    baseline: Path | None = None,
    check_cow_perf: bool = False,
    jit_runs: int = 3,
) -> tuple[list[str], dict[str, dict[str, object]]]:
    if tests_dir is None:
        console.print(
            "[yellow]WARNING:[/yellow] arena tests dir not found; skipping perf fixtures."
        )
        return [], {}
    perf_entries: list[tuple[str, int]] = []
    good_perf = sorted(glob.glob(str(tests_dir / "good" / "perf" / "*.ndjson")))
    bad_perf = sorted(glob.glob(str(tests_dir / "bad" / "perf" / "*.ndjson")))
    if good_perf or bad_perf:
        for f in good_perf:
            perf_entries.append((f, 0))
        for f in bad_perf:
            perf_entries.append((f, 1))
    else:
        for f in sorted(glob.glob(str(tests_dir / "perf" / "*.ndjson"))):
            base = os.path.basename(f)
            stem = base.removesuffix(".ndjson")
            yaml_path = tests_dir.parent.parent / "tests" / "perf" / f"{stem}.yaml"
            expect: int | None = None
            if yaml_path.is_file():
                for line in yaml_path.read_text(errors="replace").splitlines():
                    s = line.strip()
                    if s.startswith("outcome:"):
                        out = s.split(":", 1)[1].strip()
                        if out == "reject":
                            expect = 1
                        elif out == "accept":
                            expect = 0
                        break
            if expect is None:
                expect = (
                    1
                    if base.startswith("refute-")
                    or base.endswith(("-bad.ndjson", "-fail.ndjson"))
                    else 0
                )
            perf_entries.append((f, expect))
    if not perf_entries:
        console.print(
            f"[yellow]WARNING:[/yellow] no perf fixtures under {tests_dir / 'good' / 'perf'} or {tests_dir / 'perf'}"
        )
        return [], {}
    jit_notes: list[str] = []
    jit_warnings: list[str] = []
    regressions: list[str] = []
    jit_perf_data: dict[str, dict[str, object]] = {}
    cand_has_jobs = binary_supports_jobs(binary)
    base_has_jobs = binary_supports_jobs(baseline) if baseline is not None else False
    old_j1: tuple[str, ...] = ("-j", "1") if base_has_jobs else ()
    new_j1: tuple[str, ...] = ("-j", "1") if cand_has_jobs else ()

    jit_table: Table | None = None
    if baseline is not None:
        jit_table = Table(
            title=f"JIT Perf Fixtures: {baseline.name} -> {binary.name} (median of {jit_runs} interleaved -j 1 runs)",
            box=box.SIMPLE_HEAVY,
        )
        jit_table.add_column("fixture", style="bold", no_wrap=True)
        jit_table.add_column("inst", justify="right", no_wrap=True)
        jit_table.add_column("inst Δ", justify="right", no_wrap=True)
        jit_table.add_column("wall (s)", justify="right", no_wrap=True)
        jit_table.add_column("JIT L/B", justify="right", no_wrap=True)
        jit_table.add_column("opt ops/G", justify="right", no_wrap=True)
        jit_table.add_column("gc P/A Δ", justify="right", no_wrap=True)
        if check_cow_perf and cand_has_jobs:
            jit_table.add_column("-j 4 wall", justify="right", no_wrap=True)

    for f, expect in perf_entries:
        base = os.path.basename(f)
        # Bare invocation (without RPYLEAN_STACK_GROWN) exercises rstack re-exec and defaults.
        t0 = time.perf_counter()
        r = subprocess.run([str(binary), "check", f], capture_output=True, check=False)
        dt = time.perf_counter() - t0
        if r.returncode != expect:
            msg = r.stderr.decode("utf-8", "replace")[:400]
            raise click.ClickException(
                f"PERF FIXTURE FAIL {base}: rc={r.returncode} expected={expect}\n{msg}"
            )
        if base in JIT_PERF_FIXTURES:
            stem = base[:-7]
            note = f"{stem}={dt:.2f}s"
            fpath = Path(f)
            j4_cell = "n/a"
            if baseline is not None and expect == 0:
                old_runs: list[RunMetrics] = []
                new_runs: list[RunMetrics] = []
                for i in range(jit_runs):
                    if i % 2 == 0:
                        old_runs.append(
                            run_one(
                                baseline.name,
                                baseline,
                                stem,
                                fpath,
                                extra=old_j1,
                                quiet=True,
                                track_jit=True,
                            )
                        )
                        new_runs.append(
                            run_one(
                                binary.name,
                                binary,
                                stem,
                                fpath,
                                extra=new_j1,
                                quiet=True,
                                track_jit=True,
                            )
                        )
                    else:
                        new_runs.append(
                            run_one(
                                binary.name,
                                binary,
                                stem,
                                fpath,
                                extra=new_j1,
                                quiet=True,
                                track_jit=True,
                            )
                        )
                        old_runs.append(
                            run_one(
                                baseline.name,
                                baseline,
                                stem,
                                fpath,
                                extra=old_j1,
                                quiet=True,
                                track_jit=True,
                            )
                        )
                old_agg = aggregate(old_runs)
                new_agg = aggregate(new_runs)
                om = old_agg.median
                nm = new_agg.median
                prefix = f"perf/{base}"
                _check_decl_counts(prefix, om, nm, regressions)
                _check_jit_invariants(
                    prefix,
                    om,
                    nm,
                    regressions,
                    max_opt_ops_reg=15.0,
                    min_opt_ops_for_gate=500,
                )
                _check_gc_stats(
                    prefix,
                    om,
                    nm,
                    regressions,
                    max_gc_peak_reg=5.0,
                    max_gc_alloc_reg=None,
                    abs_floor_mb=4,
                    require_present=True,
                )
                if om.inst is not None and nm.inst is not None:
                    di = pct_delta(float(om.inst), float(nm.inst))
                    inst_str = (
                        f"{om.inst / 1e9:4.2f}->{nm.inst / 1e9:4.2f}G"
                        if max(om.inst, nm.inst) >= 1_000_000_000
                        else f"{om.inst / 1e6:5.1f}->{nm.inst / 1e6:5.1f}M"
                    )
                    inst_d = style_delta(di, deadband=1.0)
                    if om.inst >= 500_000_000:
                        if di > 2.5:
                            regressions.append(
                                f"{prefix}: JIT instructions regressed {om.inst / 1e9:.2f}G -> "
                                f"{nm.inst / 1e9:.2f}G ({di:+.2f}%, limit +2.50%)"
                            )
                    elif di > 5.0 and (nm.inst - om.inst) > 25_000_000:
                        regressions.append(
                            f"{prefix}: JIT instructions regressed {om.inst / 1e6:.1f}M -> "
                            f"{nm.inst / 1e6:.1f}M ({di:+.2f}%, limit +5.00% / +25M)"
                        )
                else:
                    inst_str, inst_d = "n/a", "n/a"

                wall_limit = max(om.real_s * 1.5, om.real_s + 0.15)
                if nm.real_s > wall_limit:
                    regressions.append(
                        f"{prefix}: wall regressed {om.real_s:.2f}s -> {nm.real_s:.2f}s (limit {wall_limit:.2f}s)"
                    )
                note = f"{stem}={om.real_s:.2f}s->{nm.real_s:.2f}s"
                if om.jit_opt_ops is not None and nm.jit_opt_ops is not None:
                    og = om.jit_opt_guards or 0
                    ng = nm.jit_opt_guards or 0
                    ops_str = f"{om.jit_opt_ops}/{og}->{nm.jit_opt_ops}/{ng}"
                else:
                    ops_str = "n/a"
                if (
                    nm.jit_loops == 0
                    and nm.inst is not None
                    and nm.inst >= 500_000_000
                ):
                    jit_warnings.append(
                        f"{stem}: 0 JIT loops despite {nm.inst / 1e9:.2f}G inst (blind spot?)"
                    )
                elif (
                    (nm.jit_loops or 0) > 0
                    and (nm.jit_bridges or 0) >= 10
                    and (nm.jit_bridges or 0) / (nm.jit_loops or 1) >= 5.0
                ):
                    jit_warnings.append(
                        f"{stem}: high bridge/loop ratio ({nm.jit_loops}L/{nm.jit_bridges}B)"
                    )
                gc_str = style_gc_delta(
                    om.gc_peak_mb, nm.gc_peak_mb, om.gc_alloc_mb, nm.gc_alloc_mb
                )
                jit_perf_data[base] = {"baseline": asdict(om), "candidate": asdict(nm)}

                if check_cow_perf and cand_has_jobs:
                    ct0 = time.perf_counter()
                    cr = subprocess.run(
                        [str(binary), "check", "-j", "4", f],
                        capture_output=True,
                        check=False,
                    )
                    cdt = time.perf_counter() - ct0
                    if cr.returncode != expect:
                        msg = cr.stderr.decode("utf-8", "replace")[:400]
                        raise click.ClickException(
                            f"PERF FIXTURE FAIL (-j 4) {base}: rc={cr.returncode} expected={expect}\n{msg}"
                        )
                    cow_ref = nm.real_s
                    if base_has_jobs:
                        bt0 = time.perf_counter()
                        br = subprocess.run(
                            [str(baseline), "check", "-j", "4", f],
                            capture_output=True,
                            check=False,
                        )
                        if br.returncode == expect:
                            cow_ref = time.perf_counter() - bt0
                    cow_limit = max(cow_ref * 1.6, cow_ref + 0.20)
                    if cdt > cow_limit:
                        regressions.append(
                            f"{prefix} (-j 4 COW): wall regressed {cow_ref:.2f}s -> {cdt:.2f}s (limit {cow_limit:.2f}s)"
                        )
                    j4_cell = f"{cow_ref:.2f}->{cdt:.2f}"
                    note += f" (j4:{cdt:.2f}s)"

                assert jit_table is not None
                row = [
                    stem,
                    inst_str,
                    inst_d,
                    f"{om.real_s:.2f}->{nm.real_s:.2f}",
                    _fmt_jit_cell(om, nm),
                    ops_str,
                    gc_str,
                ]
                if check_cow_perf and cand_has_jobs:
                    row.append(j4_cell)
                jit_table.add_row(*row)
            elif check_cow_perf and cand_has_jobs:
                ct0 = time.perf_counter()
                cr = subprocess.run(
                    [str(binary), "check", "-j", "4", f],
                    capture_output=True,
                    check=False,
                )
                cdt = time.perf_counter() - ct0
                if cr.returncode != expect:
                    msg = cr.stderr.decode("utf-8", "replace")[:400]
                    raise click.ClickException(
                        f"PERF FIXTURE FAIL (-j 4) {base}: rc={cr.returncode} expected={expect}\n{msg}"
                    )
                cow_limit = max(dt * 1.6, dt + 0.20)
                if cdt > cow_limit:
                    regressions.append(
                        f"perf/{base} (-j 4 COW): wall regressed {dt:.2f}s -> {cdt:.2f}s (limit {cow_limit:.2f}s)"
                    )
                note += f" (j4:{cdt:.2f}s)"
            jit_notes.append(note)
    extra_note = f"  [dim]({', '.join(jit_notes)})[/dim]" if jit_notes else ""
    console.print(
        f"[green]Perf fixtures:[/green] {len(perf_entries)}/{len(perf_entries)} PASSED{extra_note}"
    )
    if jit_table is not None and jit_table.row_count > 0:
        console.print(jit_table)
    for w in jit_warnings:
        console.print(f"[yellow]JIT WARNING:[/yellow] {w}")
    return regressions, jit_perf_data


def run_translated_tests(candidate: Path, translated_k: str | None = None) -> None:
    root = repo_root()
    default_bin = (root / "rpylean-c").resolve()
    if candidate.resolve() != default_bin:
        console.print(
            f"[yellow]NOTE:[/yellow] `translated-tests/` invokes {default_bin}; "
            f"ensure it matches {candidate}."
        )
    pytest_args = ["translated-tests/"]
    if translated_k:
        pytest_args.extend(["-k", translated_k])
    if shutil.which("just"):
        r = subprocess.run(
            ["just", "test-translated", *pytest_args], cwd=str(root), check=False
        )
        if r.returncode != 0:
            raise SystemExit(r.returncode)
        return
    pypy_checkout = os.environ.get("PYPY_CHECKOUT")
    if not pypy_checkout:
        raise click.ClickException(
            "Cannot run translated-tests: neither `just` nor `PYPY_CHECKOUT` is set. "
            "Pass --skip-translated to skip."
        )
    env = os.environ.copy()
    env["PYTHONPATH"] = f"{pypy_checkout}:{root}"
    r = subprocess.run(
        [os.environ.get("PYPY", "pypy"), f"{pypy_checkout}/pytest.py", *pytest_args],
        cwd=str(root),
        env=env,
        check=False,
    )
    if r.returncode != 0:
        raise SystemExit(r.returncode)


def pct_delta(old: float, new: float) -> float:
    return 100.0 * (new - old) / old if old else 0.0


def geomean_delta_pct(pairs: list[tuple[float, float]]) -> float | None:
    valid = [(a, b) for a, b in pairs if a > 0 and b > 0]
    if not valid:
        return None
    log_sum = sum(math.log(b / a) for a, b in valid)
    return 100.0 * (math.exp(log_sum / len(valid)) - 1.0)


def style_delta(delta_pct: float, deadband: float = 0.25) -> str:
    text = f"{delta_pct:+6.2f}%"
    if delta_pct <= -deadband:
        return f"[green]{text}[/green]"
    if delta_pct >= deadband:
        return f"[red]{text}[/red]"
    return f"[dim]{text}[/dim]"


def style_mib_delta(delta_mib: float, deadband: float = 2.0) -> str:
    text = f"{delta_mib:+6.1f}MiB"
    if delta_mib <= -deadband:
        return f"[green]{text}[/green]"
    if delta_mib >= deadband:
        return f"[red]{text}[/red]"
    return f"[dim]{text}[/dim]"


def _fmt_count(n: int) -> str:
    if n >= 1_000_000:
        return f"{n / 1_000_000:5.2f}M"
    if n >= 1_000:
        return f"{n / 1_000:5.0f}K"
    return f"{n:6d}"


def render_summary(
    old_label: str,
    new_label: str,
    results: dict[str, tuple[AggregateMetrics, AggregateMetrics]],
    runs: int,
    max_inst_reg: float | None,
    max_cyc_reg: float | None,
    max_foot_reg: float | None,
    *,
    max_wall_reg: float | None = None,
    max_user_reg: float | None = None,
    max_reclaims_reg: float | None = None,
    max_gc_peak_reg: float | None = None,
    max_gc_alloc_reg: float | None = None,
    gc_abs_floor_mb: int = 4,
    require_gc_present: bool = False,
    check_jit_drop: bool = False,
    parallel_mode: bool = False,
    title_suffix: str = "",
) -> list[str]:
    title = f"A/B Summary: {old_label} -> {new_label}{title_suffix}"
    if runs > 1:
        title += f" (median of {runs} interleaved runs)"
    table = Table(title=title, box=box.SIMPLE_HEAVY, show_footer=True)
    table.add_column("corpus", style="bold", footer="geomean", no_wrap=True)

    regressions: list[str] = []

    if parallel_mode:
        table.add_column("wall (s)", justify="right", no_wrap=True)
        table.add_column("wall Δ", justify="right", no_wrap=True)
        table.add_column("user (s)", justify="right", no_wrap=True)
        table.add_column("user Δ", justify="right", no_wrap=True)
        table.add_column("sys (s)", justify="right", no_wrap=True)
        table.add_column("reclaims", justify="right", no_wrap=True)
        table.add_column("recl Δ", justify="right", no_wrap=True)
        table.add_column("foot Δ", justify="right", no_wrap=True)
        has_pgc = any(
            (o.median.gc_peak_mb is not None and n.median.gc_peak_mb is not None)
            for o, n in results.values()
        )
        if has_pgc:
            table.add_column("gc P/A Δ", justify="right", no_wrap=True)
        if runs > 1:
            table.add_column("wall spread", justify="right", no_wrap=True)

        wall_pairs: list[tuple[float, float]] = []
        user_pairs: list[tuple[float, float]] = []
        recl_pairs: list[tuple[float, float]] = []

        for corpus, (old_agg, new_agg) in results.items():
            old = old_agg.median
            new = new_agg.median
            _check_decl_counts(f"{corpus} (parallel)", old, new, regressions)
            _check_gc_stats(
                f"{corpus} (parallel)",
                old,
                new,
                regressions,
                max_gc_peak_reg,
                max_gc_alloc_reg,
                abs_floor_mb=gc_abs_floor_mb,
                require_present=require_gc_present,
            )

            dw = pct_delta(old.real_s, new.real_s)
            wall_str = f"{old.real_s:5.2f} -> {new.real_s:5.2f}"
            wall_d = style_delta(dw, deadband=1.0)
            wall_pairs.append((old.real_s, new.real_s))
            if max_wall_reg is not None and dw > max_wall_reg:
                regressions.append(
                    f"{corpus} (parallel): wall regressed {dw:+.2f}% (limit {max_wall_reg:+.2f}%)"
                )

            du = pct_delta(old.user_s, new.user_s)
            user_str = f"{old.user_s:5.2f} -> {new.user_s:5.2f}"
            user_d = style_delta(du, deadband=0.75)
            user_pairs.append((old.user_s, new.user_s))
            if max_user_reg is not None and du > max_user_reg:
                regressions.append(
                    f"{corpus} (parallel): user CPU regressed {du:+.2f}% (limit {max_user_reg:+.2f}%)"
                )

            sys_str = f"{old.sys_s:4.2f} -> {new.sys_s:4.2f}"

            if old.reclaims is not None and new.reclaims is not None:
                dr = pct_delta(float(old.reclaims), float(new.reclaims))
                recl_str = f"{_fmt_count(old.reclaims)} -> {_fmt_count(new.reclaims)}"
                recl_d = style_delta(dr, deadband=1.0)
                recl_pairs.append((float(old.reclaims), float(new.reclaims)))
                if max_reclaims_reg is not None and dr > max_reclaims_reg:
                    regressions.append(
                        f"{corpus} (parallel): page reclaims (COW) regressed {dr:+.2f}% (limit {max_reclaims_reg:+.2f}%)"
                    )
            else:
                recl_str, recl_d = "n/a", "n/a"

            if old.foot_mib is not None and new.foot_mib is not None:
                df = new.foot_mib - old.foot_mib
                foot_d = style_mib_delta(df)
                if max_foot_reg is not None and df > max_foot_reg:
                    regressions.append(
                        f"{corpus} (parallel): peak footprint regressed {df:+.1f} MiB (limit {max_foot_reg:+.1f} MiB)"
                    )
            elif old.rss_mib is not None and new.rss_mib is not None:
                df = new.rss_mib - old.rss_mib
                foot_d = style_mib_delta(df)
                if max_foot_reg is not None and df > max_foot_reg:
                    regressions.append(
                        f"{corpus} (parallel): max RSS regressed {df:+.1f} MiB (limit {max_foot_reg:+.1f} MiB)"
                    )
            else:
                foot_d = "n/a"

            row = [
                corpus,
                wall_str,
                wall_d,
                user_str,
                user_d,
                sys_str,
                recl_str,
                recl_d,
                foot_d,
            ]
            if has_pgc:
                row.append(
                    style_gc_delta(
                        old.gc_peak_mb, new.gc_peak_mb, old.gc_alloc_mb, new.gc_alloc_mb
                    )
                )
            if runs > 1:
                s_old = old_agg.wall_spread_pct
                s_new = new_agg.wall_spread_pct
                if s_old is not None and s_new is not None:
                    style = "yellow" if max(s_old, s_new) > 10.0 else "dim"
                    row.append(f"[{style}]{s_old:.1f}% / {s_new:.1f}%[/{style}]")
                else:
                    row.append("n/a")
            table.add_row(*row)

        gw = geomean_delta_pct(wall_pairs)
        gu = geomean_delta_pct(user_pairs)
        gr = geomean_delta_pct(recl_pairs)
        table.columns[2].footer = (
            style_delta(gw, deadband=1.0) if gw is not None else "n/a"
        )
        table.columns[4].footer = (
            style_delta(gu, deadband=0.75) if gu is not None else "n/a"
        )
        table.columns[7].footer = (
            style_delta(gr, deadband=1.0) if gr is not None else "n/a"
        )
        console.print()
        console.print(table)
        noisy = [
            c
            for c, (o, n) in results.items()
            if max(o.wall_spread_pct or 0.0, n.wall_spread_pct or 0.0) > 10.0
        ]
        if noisy:
            console.print(
                f"[yellow]NOISE WARNING:[/yellow] high parallel wall spread (>10%) on "
                f"{', '.join(noisy)} — re-run on a quieter host if wall gate is borderline."
            )
        noisy_ur = [
            c
            for c, (o, n) in results.items()
            if max(
                o.user_spread_pct or 0.0,
                n.user_spread_pct or 0.0,
                o.reclaims_spread_pct or 0.0,
                n.reclaims_spread_pct or 0.0,
            )
            > 3.0
        ]
        if noisy_ur:
            console.print(
                f"[yellow]NOISE WARNING:[/yellow] high parallel user/reclaim spread (>3%) on "
                f"{', '.join(noisy_ur)} — verify on a quieter host if borderline."
            )
        return regressions

    table.add_column("inst (G)", justify="right", no_wrap=True)
    table.add_column("inst Δ", justify="right", no_wrap=True)
    table.add_column("cyc (G)", justify="right", no_wrap=True)
    table.add_column("cyc Δ", justify="right", no_wrap=True)
    table.add_column("wall (s)", justify="right", no_wrap=True)
    table.add_column("wall Δ", justify="right", no_wrap=True)
    table.add_column("IPC", justify="right", no_wrap=True)
    table.add_column("foot Δ", justify="right", no_wrap=True)
    has_gc = any(
        (o.median.gc_peak_mb is not None and n.median.gc_peak_mb is not None)
        for o, n in results.values()
    )
    if has_gc:
        table.add_column("gc P/A Δ", justify="right", no_wrap=True)
    has_jit = any(
        (n.median.jit_loops or 0) > 0 or (o.median.jit_loops or 0) > 0
        for o, n in results.values()
    )
    if has_jit:
        table.add_column("JIT L/B", justify="right", no_wrap=True)
    if runs > 1:
        table.add_column("cyc spread", justify="right", no_wrap=True)

    inst_pairs: list[tuple[float, float]] = []
    cyc_pairs: list[tuple[float, float]] = []
    wall_pairs = []
    icx_warnings: list[str] = []

    for corpus, (old_agg, new_agg) in results.items():
        old = old_agg.median
        new = new_agg.median
        _check_decl_counts(corpus, old, new, regressions)
        _check_gc_stats(
            corpus,
            old,
            new,
            regressions,
            max_gc_peak_reg,
            max_gc_alloc_reg,
            abs_floor_mb=gc_abs_floor_mb,
            require_present=require_gc_present,
        )

        if old.inst is not None and new.inst is not None:
            di = pct_delta(old.inst, new.inst)
            inst_str = f"{old.inst / 1e9:7.2f} -> {new.inst / 1e9:7.2f}"
            inst_d = style_delta(di, deadband=0.15)
            inst_pairs.append((float(old.inst), float(new.inst)))
            if max_inst_reg is not None and di > max_inst_reg:
                regressions.append(
                    f"{corpus}: instructions regressed {di:+.2f}% (limit {max_inst_reg:+.2f}%)"
                )
            if (
                platform.system() == "Darwin"
                and old.icx is not None
                and new.icx is not None
                and old.inst > 0
            ):
                icx_diff = old.icx - new.icx
                skew_pct = 100.0 * abs(icx_diff) * DARWIN_ICX_INST_EST / old.inst
                if skew_pct >= 0.4:
                    adj_old = old.inst - DARWIN_ICX_INST_EST * old.icx
                    adj_new = new.inst - DARWIN_ICX_INST_EST * new.icx
                    if adj_old > 0 and adj_new > 0:
                        adj_di = pct_delta(float(adj_old), float(adj_new))
                        icx_warnings.append(
                            f"{corpus} (icx {old.icx}->{new.icx}, raw {di:+.2f}%, est. user {adj_di:+.2f}%)"
                        )
                        if (
                            icx_diff > 0
                            and max_inst_reg is not None
                            and di <= max_inst_reg
                            and adj_di > max_inst_reg + 0.25
                        ):
                            regressions.append(
                                f"{corpus}: icx-skewed instructions may mask regression "
                                f"(raw {di:+.2f}%, icx {old.icx}->{new.icx}, est. user {adj_di:+.2f}% > "
                                f"{max_inst_reg + 0.25:+.2f}%) — re-run on a quieter host"
                            )
        else:
            inst_str, inst_d = "n/a", "n/a"

        if old.cyc is not None and new.cyc is not None:
            dc = pct_delta(old.cyc, new.cyc)
            cyc_str = f"{old.cyc / 1e9:6.2f} -> {new.cyc / 1e9:6.2f}"
            cyc_d = style_delta(dc, deadband=0.5)
            cyc_pairs.append((float(old.cyc), float(new.cyc)))
            if max_cyc_reg is not None and dc > max_cyc_reg:
                regressions.append(
                    f"{corpus}: cycles regressed {dc:+.2f}% (limit {max_cyc_reg:+.2f}%)"
                )
        else:
            cyc_str, cyc_d = "n/a", "n/a"

        dw = pct_delta(old.real_s, new.real_s)
        wall_str = f"{old.real_s:6.2f} -> {new.real_s:6.2f}"
        wall_d = style_delta(dw, deadband=0.5)
        wall_pairs.append((old.real_s, new.real_s))
        if max_wall_reg is not None and dw > max_wall_reg:
            regressions.append(
                f"{corpus}: wall regressed {dw:+.2f}% (limit {max_wall_reg:+.2f}%)"
            )
        if max_user_reg is not None:
            du = pct_delta(old.user_s, new.user_s)
            if du > max_user_reg:
                regressions.append(
                    f"{corpus}: user CPU regressed {du:+.2f}% (limit {max_user_reg:+.2f}%)"
                )
        if (
            max_reclaims_reg is not None
            and old.reclaims is not None
            and new.reclaims is not None
        ):
            dr = pct_delta(float(old.reclaims), float(new.reclaims))
            if dr > max_reclaims_reg:
                regressions.append(
                    f"{corpus}: page reclaims regressed {dr:+.2f}% (limit {max_reclaims_reg:+.2f}%)"
                )

        if old.ipc is not None and new.ipc is not None:
            ipc_str = f"{old.ipc:4.2f}->{new.ipc:4.2f}"
        else:
            ipc_str = "n/a"

        if old.foot_mib is not None and new.foot_mib is not None:
            df = new.foot_mib - old.foot_mib
            foot_d = style_mib_delta(df)
            if max_foot_reg is not None and df > max_foot_reg:
                regressions.append(
                    f"{corpus}: peak footprint regressed {df:+.1f} MiB (limit {max_foot_reg:+.1f} MiB)"
                )
        elif old.rss_mib is not None and new.rss_mib is not None:
            df = new.rss_mib - old.rss_mib
            foot_d = style_mib_delta(df)
            if max_foot_reg is not None and df > max_foot_reg:
                regressions.append(
                    f"{corpus}: max RSS regressed {df:+.1f} MiB (limit {max_foot_reg:+.1f} MiB)"
                )
        else:
            foot_d = "n/a"

        if check_jit_drop:
            _check_jit_invariants(corpus, old, new, regressions)

        row = [
            corpus,
            inst_str,
            inst_d,
            cyc_str,
            cyc_d,
            wall_str,
            wall_d,
            ipc_str,
            foot_d,
        ]
        if has_gc:
            row.append(
                style_gc_delta(
                    old.gc_peak_mb, new.gc_peak_mb, old.gc_alloc_mb, new.gc_alloc_mb
                )
            )
        if has_jit:
            row.append(_fmt_jit_cell(old, new))
        if runs > 1:
            s_old = old_agg.cyc_spread_pct
            s_new = new_agg.cyc_spread_pct
            if s_old is not None and s_new is not None:
                style = "yellow" if max(s_old, s_new) > 5.0 else "dim"
                row.append(f"[{style}]{s_old:.1f}% / {s_new:.1f}%[/{style}]")
            else:
                row.append("n/a")
        table.add_row(*row)

    gi = geomean_delta_pct(inst_pairs)
    gc = geomean_delta_pct(cyc_pairs)
    gw = geomean_delta_pct(wall_pairs)
    table.columns[2].footer = (
        style_delta(gi, deadband=0.15) if gi is not None else "n/a"
    )
    table.columns[4].footer = style_delta(gc, deadband=0.5) if gc is not None else "n/a"
    table.columns[6].footer = style_delta(gw, deadband=0.5) if gw is not None else "n/a"
    console.print()
    console.print(table)
    noisy_inst = [
        f"{c} ({max(o.inst_spread_pct or 0.0, n.inst_spread_pct or 0.0):.1f}%)"
        for c, (o, n) in results.items()
        if max(o.inst_spread_pct or 0.0, n.inst_spread_pct or 0.0) > 1.0
    ]
    if noisy_inst:
        console.print(
            f"[yellow]NOISE WARNING:[/yellow] high instruction spread (>1.0%) on "
            f"{', '.join(noisy_inst)} — host load/preemption affecting counters; re-run on a quieter host."
        )
    if icx_warnings:
        console.print(
            f"[yellow]ICX SKEW WARNING:[/yellow] preemption divergence (>0.4% inst bias) on "
            f"{', '.join(icx_warnings)}."
        )
    noisy = [
        c
        for c, (o, n) in results.items()
        if max(o.cyc_spread_pct or 0.0, n.cyc_spread_pct or 0.0) > 5.0
    ]
    if noisy:
        console.print(
            f"[yellow]NOISE WARNING:[/yellow] high cycle spread (>5%) on "
            f"{', '.join(noisy)} — host preemption detected; trust `inst Δ` or re-run on a quieter host."
        )
    if has_jit:
        bridge_heavy = [
            f"{c} ({n.median.jit_loops}L/{n.median.jit_bridges}B)"
            for c, (_, n) in results.items()
            if (n.median.jit_loops or 0) > 0
            and (n.median.jit_bridges or 0) >= 10
            and (n.median.jit_bridges or 0) / (n.median.jit_loops or 1) >= 5.0
        ]
        if bridge_heavy:
            console.print(
                f"[yellow]JIT BRIDGE WARNING:[/yellow] high bridge/loop ratio on "
                f"{', '.join(bridge_heavy)} — run `./scripts/xray.py jit <corpus> --traces` to inspect guards."
            )
    return regressions


@contextlib.contextmanager
def _caffeinate_guard(enabled: bool) -> Iterator[None]:
    """Prevent macOS idle sleep while long A/B benchmarks are running."""
    proc: subprocess.Popen[bytes] | None = None
    if enabled and platform.system() == "Darwin":
        caffeinate = shutil.which("caffeinate")
        if caffeinate is not None:
            try:
                proc = subprocess.Popen(
                    [caffeinate, "-i", "-w", str(os.getpid())],
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )
            except OSError:
                proc = None
    try:
        yield
    finally:
        if proc is not None and proc.poll() is None:
            try:
                proc.terminate()
                try:
                    proc.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    try:
                        proc.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        pass
            except OSError:
                pass


@click.command(context_settings={"help_option_names": ["-h", "--help"]})
@click.argument(
    "baseline", type=click.Path(exists=True, dir_okay=False, path_type=Path)
)
@click.argument(
    "candidate",
    default=None,
    required=False,
    type=click.Path(exists=True, dir_okay=False, path_type=Path),
)
@click.option(
    "--label",
    default=None,
    help="Short label for candidate in logs (default: candidate basename).",
)
@click.option(
    "--baseline-label",
    default=None,
    help="Short label for baseline in logs (default: baseline basename).",
)
@click.option(
    "-c",
    "--corpus",
    "corpora",
    multiple=True,
    help=(
        "Arena corpus name or .ndjson path to benchmark (repeatable; "
        f"default: {', '.join(DEFAULT_CORPORA)})."
    ),
)
@click.option(
    "--tests-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=None,
    envvar="LEAN_KERNEL_ARENA_TESTS",
    help="Path to lean-kernel-arena `_build/tests` (or set LEAN_KERNEL_ARENA_TESTS).",
)
@click.option(
    "-j",
    "--jobs",
    default="1",
    show_default=True,
    help="Worker count passed via -j for A/B corpus runs ('1' for single-threaded counters, or 'auto'/N).",
)
@click.option(
    "--runs",
    type=click.IntRange(min=1),
    default=None,
    help="Number of interleaved A/B passes per corpus (default: 3 with --refactor-gate, else 1).",
)
@click.option(
    "--warmup",
    is_flag=True,
    help="Run one unmeasured warmup pass per corpus before timing.",
)
@click.option(
    "--skip-perf",
    is_flag=True,
    help="Skip `perf/*.ndjson` arena soundness/perf fixtures.",
)
@click.option(
    "--skip-translated",
    is_flag=True,
    help="Skip `translated-tests/` pytest suite.",
)
@click.option(
    "--translated-k",
    default=None,
    metavar="EXPR",
    help="Optional pytest `-k` filter forwarded to `translated-tests/`.",
)
@click.option(
    "--only-bench",
    is_flag=True,
    help="Shorthand for `--skip-perf --skip-translated`.",
)
@click.option(
    "--parallel-check",
    is_flag=True,
    help="Also run an interleaved `-j auto` A/B checking wall, user CPU, COW page reclaims, and footprint.",
)
@click.option(
    "--with-mathlib",
    is_flag=True,
    help="Also include `mathlib` in the `-j auto` parallel & COW regression check.",
)
@click.option(
    "--refactor-gate",
    is_flag=True,
    help=(
        "Full cleanup/refactoring regression gate: 3 interleaved runs (median), strict -j 1 "
        "inst/cyc/GC peak+alloc/foot/JIT/decl-count gates, hardware-counter JIT+COW perf/ guards, "
        "icx-skew checks, and -j auto COW/parallel gates."
    ),
)
@click.option(
    "--jit-ab",
    is_flag=True,
    help="Also measure candidate `--jit off` vs `JIT on` on the benchmarked corpora.",
)
@click.option(
    "--stats",
    is_flag=True,
    help="Also run candidate with `--stats` on the last corpus.",
)
@click.option(
    "--stats-parity",
    is_flag=True,
    help="Verify exact kernel reduction-counter parity (`-j 1 --stats`) between baseline and candidate.",
)
@click.option(
    "--skip-stats-parity",
    is_flag=True,
    help="Skip `--stats` parity check in `--refactor-gate`.",
)
@click.option(
    "--max-inst-regression",
    type=float,
    default=None,
    metavar="PCT",
    help="Exit 2 if any corpus regresses instructions retired by more than PCT%.",
)
@click.option(
    "--max-cyc-regression",
    type=float,
    default=None,
    metavar="PCT",
    help="Exit 2 if any corpus regresses cycles elapsed by more than PCT%.",
)
@click.option(
    "--max-wall-regression",
    type=float,
    default=None,
    metavar="PCT",
    help="Exit 2 if any corpus regresses wall time by more than PCT%.",
)
@click.option(
    "--max-user-regression",
    type=float,
    default=None,
    metavar="PCT",
    help="Exit 2 if any corpus regresses total user CPU time by more than PCT%.",
)
@click.option(
    "--max-reclaims-regression",
    type=float,
    default=None,
    metavar="PCT",
    help="Exit 2 if any corpus regresses page reclaims (COW faults) by more than PCT%.",
)
@click.option(
    "--max-foot-regression",
    type=float,
    default=None,
    metavar="MIB",
    help="Exit 2 if any corpus regresses peak memory footprint by more than MIB MiB.",
)
@click.option(
    "--max-gc-peak-regression",
    type=float,
    default=None,
    metavar="PCT",
    help="Exit 2 if any corpus regresses monotonic GC peak MB (`rgc.PEAK_MEMORY`) by more than PCT% (with >4 MB floor; >16 MB in parallel mode).",
)
@click.option(
    "--max-gc-alloc-regression",
    type=float,
    default=None,
    metavar="PCT",
    help="Optional: exit 2 if end-of-run GC committed snapshot (`rgc.TOTAL_ALLOCATED_MEMORY`) rises by more than PCT% (phase-sensitive; off by default).",
)
@click.option(
    "--no-caffeinate",
    is_flag=True,
    help="Do not spawn macOS `caffeinate -i` to prevent idle sleep during benchmarking.",
)
@click.option(
    "--json",
    "json_out",
    type=click.Path(dir_okay=False, path_type=Path),
    default=None,
    help="Write machine-readable JSON results to this path.",
)
def main(
    baseline: Path,
    candidate: Path | None,
    label: str | None,
    baseline_label: str | None,
    corpora: tuple[str, ...],
    tests_dir: Path | None,
    jobs: str,
    runs: int | None,
    warmup: bool,
    skip_perf: bool,
    skip_translated: bool,
    translated_k: str | None,
    only_bench: bool,
    parallel_check: bool,
    with_mathlib: bool,
    refactor_gate: bool,
    jit_ab: bool,
    stats: bool,
    stats_parity: bool,
    skip_stats_parity: bool,
    max_inst_regression: float | None,
    max_cyc_regression: float | None,
    max_wall_regression: float | None,
    max_user_regression: float | None,
    max_reclaims_regression: float | None,
    max_foot_regression: float | None,
    max_gc_peak_regression: float | None,
    max_gc_alloc_regression: float | None,
    no_caffeinate: bool,
    json_out: Path | None,
) -> None:
    """Run soundness checks and sequential A/B benchmarks on rpylean-c.

    BASELINE is the reference `rpylean-c` binary. CANDIDATE defaults to
    `./rpylean-c` in the repository root.
    """
    if candidate is None:
        candidate = repo_root() / "rpylean-c"
        if not candidate.is_file():
            raise click.ClickException(
                f"Default candidate not found at {candidate}; pass CANDIDATE explicitly "
                "or run `just translate --batch`."
            )

    old_bin = baseline.resolve()
    new_bin = candidate.resolve()
    for p in (old_bin, new_bin):
        if not os.access(p, os.X_OK):
            raise click.ClickException(f"Binary is not executable: {p}")

    eff_runs = runs if runs is not None else (3 if refactor_gate else 1)
    if refactor_gate:
        if max_inst_regression is None:
            max_inst_regression = 0.5
        if max_cyc_regression is None:
            max_cyc_regression = 2.0
        if max_foot_regression is None:
            max_foot_regression = 16.0
        if max_gc_peak_regression is None:
            max_gc_peak_regression = 2.0
        if jobs == "1":
            parallel_check = True

    old_label = baseline_label or old_bin.name
    new_label = label or new_bin.name
    resolved_tests_dir = find_tests_dir(tests_dir)

    old_has_jobs = binary_supports_jobs(old_bin)
    new_has_jobs = binary_supports_jobs(new_bin)
    primary_parallel = jobs != "1"
    if primary_parallel:
        if not old_has_jobs:
            raise click.ClickException(
                f"Baseline binary {old_bin} does not support --jobs"
            )
        if not new_has_jobs:
            raise click.ClickException(
                f"Candidate binary {new_bin} does not support --jobs"
            )
    old_jobs_extra: tuple[str, ...] = ("-j", jobs) if old_has_jobs else ()
    new_jobs_extra: tuple[str, ...] = ("-j", jobs) if new_has_jobs else ()

    old_sha = binary_sha256(old_bin)
    new_sha = binary_sha256(new_bin)
    old_ver = binary_version(old_bin)
    new_ver = binary_version(new_bin)
    gate_tag = "  [bold cyan]Mode:[/bold cyan] refactor-gate" if refactor_gate else ""
    console.print(
        f"[bold]Host:[/bold] {platform.system()} {platform.machine()}  "
        f"[bold]Jobs:[/bold] {jobs}  [bold]Runs:[/bold] {eff_runs}{gate_tag}  "
        f"[bold]Baseline:[/bold] {old_label} ({old_sha}{f', {old_ver}' if old_ver else ''})  "
        f"[bold]Candidate:[/bold] {new_label} ({new_sha}{f', {new_ver}' if new_ver else ''})"
    )
    if old_sha == new_sha:
        console.print(
            "[yellow]WARNING:[/yellow] baseline and candidate binaries have identical SHA-256!"
        )

    if only_bench:
        skip_perf = True
        skip_translated = True
        skip_stats_parity = True

    skipped_notes: list[str] = []
    if refactor_gate:
        if skip_perf:
            skipped_notes.append("perf/ JIT+COW+limits fixtures")
        if skip_stats_parity:
            skipped_notes.append("--stats parity")
        if skip_translated:
            skipped_notes.append("translated-tests/")
        elif translated_k:
            skipped_notes.append(f"translated-tests filtered (-k {translated_k!r})")
        if corpora:
            skipped_notes.append(f"subset corpora ({','.join(corpora)})")
        if eff_runs < 3:
            skipped_notes.append(f"runs={eff_runs} (<3)")
        if skipped_notes:
            console.print(
                f"[yellow]WARNING:[/yellow] --refactor-gate is PARTIAL ({'; '.join(skipped_notes)}); "
                "re-run full gate before final sign-off."
            )

    with _caffeinate_guard(not no_caffeinate):
        regressions: list[str] = []
        jit_perf_data: dict[str, dict[str, object]] = {}
        if not skip_perf:
            perf_regs, jit_perf_data = run_perf_fixtures(
                new_bin,
                resolved_tests_dir,
                baseline=old_bin if refactor_gate else None,
                check_cow_perf=refactor_gate or parallel_check,
                jit_runs=min(eff_runs, 3) if refactor_gate else 1,
            )
            regressions.extend(perf_regs)
        if not skip_translated:
            run_translated_tests(new_bin, translated_k=translated_k)

        corpus_specs = corpora if corpora else DEFAULT_CORPORA
        resolved_corpora = [
            resolve_corpus(spec, resolved_tests_dir) for spec in corpus_specs
        ]

        def _find_optional(rel: str) -> Path | None:
            if resolved_tests_dir is None:
                return None
            for cand in (
                resolved_tests_dir / "good" / rel,
                resolved_tests_dir / rel,
            ):
                if cand.is_file():
                    return cand
            return None

        init_path = _find_optional("init.ndjson")

        if (
            stats_parity or (refactor_gate and not skip_stats_parity)
        ) and resolved_corpora:
            sp_name, sp_path = resolved_corpora[0]
            if init_path is not None and not corpora:
                sp_name, sp_path = "init", init_path
            regressions.extend(
                run_stats_parity_check(old_bin, new_bin, sp_name, sp_path)
            )

        if refactor_gate and not skip_perf and resolved_corpora:
            lim_name, lim_path = resolved_corpora[0]
            if init_path is not None and not corpora:
                lim_name, lim_path = "init", init_path
            jit_fix = _find_optional("perf/magma-list-deep-n36.ndjson")
            regressions.extend(
                run_limits_check(
                    old_bin, new_bin, lim_name, lim_path, jit_fixture=jit_fix
                )
            )

        results: dict[str, tuple[AggregateMetrics, AggregateMetrics]] = {}
        for corpus_name, corpus_path in resolved_corpora:
            if warmup:
                run_one(
                    new_label,
                    new_bin,
                    corpus_name,
                    corpus_path,
                    extra=new_jobs_extra,
                    quiet=True,
                    parallel_mode=primary_parallel,
                )
            old_runs: list[RunMetrics] = []
            new_runs: list[RunMetrics] = []
            for i in range(eff_runs):
                # Alternate A/B then B/A across passes to cancel thermal/load drift.
                if i % 2 == 0:
                    old_runs.append(
                        run_one(
                            old_label,
                            old_bin,
                            corpus_name,
                            corpus_path,
                            extra=old_jobs_extra,
                            parallel_mode=primary_parallel,
                        )
                    )
                    new_runs.append(
                        run_one(
                            new_label,
                            new_bin,
                            corpus_name,
                            corpus_path,
                            extra=new_jobs_extra,
                            parallel_mode=primary_parallel,
                        )
                    )
                else:
                    new_runs.append(
                        run_one(
                            new_label,
                            new_bin,
                            corpus_name,
                            corpus_path,
                            extra=new_jobs_extra,
                            parallel_mode=primary_parallel,
                        )
                    )
                    old_runs.append(
                        run_one(
                            old_label,
                            old_bin,
                            corpus_name,
                            corpus_path,
                            extra=old_jobs_extra,
                            parallel_mode=primary_parallel,
                        )
                    )
            results[corpus_name] = (aggregate(old_runs), aggregate(new_runs))

        if stats and resolved_corpora:
            last_name, last_path = resolved_corpora[-1]
            run_one(
                f"{new_label}-st",
                new_bin,
                last_name,
                last_path,
                extra=new_jobs_extra + ("--stats",),
            )

        regressions.extend(
            render_summary(
                old_label,
                new_label,
                results,
                eff_runs,
                max_inst_regression,
                max_cyc_regression,
                max_foot_regression,
                max_wall_reg=max_wall_regression,
                max_user_reg=max_user_regression,
                max_reclaims_reg=max_reclaims_regression,
                max_gc_peak_reg=max_gc_peak_regression,
                max_gc_alloc_reg=max_gc_alloc_regression,
                gc_abs_floor_mb=16 if primary_parallel else 4,
                require_gc_present=refactor_gate,
                check_jit_drop=refactor_gate,
                parallel_mode=primary_parallel,
                title_suffix=f" (-j {jobs})",
            )
        )

        parallel_results: dict[str, tuple[AggregateMetrics, AggregateMetrics]] = {}
        if (parallel_check or with_mathlib) and not primary_parallel:
            if not (old_has_jobs and new_has_jobs):
                console.print(
                    "[yellow]NOTE:[/yellow] skipping parallel check (baseline or candidate lacks --jobs)."
                )
            else:
                par_specs = list(corpora if corpora else DEFAULT_PARALLEL_CORPORA)
                if with_mathlib and "mathlib" not in par_specs:
                    par_specs.append("mathlib")
                par_corpora = [
                    resolve_corpus(spec, resolved_tests_dir) for spec in par_specs
                ]
                console.print(
                    "\n[bold]Parallel & COW Regression Check (`-j auto`):[/bold]"
                )
                par_extra = ("-j", "auto")
                for corpus_name, corpus_path in par_corpora:
                    old_runs = []
                    new_runs = []
                    for i in range(eff_runs):
                        if i % 2 == 0:
                            old_runs.append(
                                run_one(
                                    old_label,
                                    old_bin,
                                    corpus_name,
                                    corpus_path,
                                    extra=par_extra,
                                    parallel_mode=True,
                                )
                            )
                            new_runs.append(
                                run_one(
                                    new_label,
                                    new_bin,
                                    corpus_name,
                                    corpus_path,
                                    extra=par_extra,
                                    parallel_mode=True,
                                )
                            )
                        else:
                            new_runs.append(
                                run_one(
                                    new_label,
                                    new_bin,
                                    corpus_name,
                                    corpus_path,
                                    extra=par_extra,
                                    parallel_mode=True,
                                )
                            )
                            old_runs.append(
                                run_one(
                                    old_label,
                                    old_bin,
                                    corpus_name,
                                    corpus_path,
                                    extra=par_extra,
                                    parallel_mode=True,
                                )
                            )
                    parallel_results[corpus_name] = (
                        aggregate(old_runs),
                        aggregate(new_runs),
                    )

                p_wall = (
                    max_wall_regression
                    if max_wall_regression is not None
                    else (5.0 if refactor_gate else None)
                )
                p_user = (
                    max_user_regression
                    if max_user_regression is not None
                    else (3.0 if refactor_gate else None)
                )
                p_recl = (
                    max_reclaims_regression
                    if max_reclaims_regression is not None
                    else (5.0 if refactor_gate else None)
                )
                p_foot = (
                    max(max_foot_regression or 0.0, 32.0)
                    if refactor_gate
                    else max_foot_regression
                )
                p_gc_peak = (
                    max(max_gc_peak_regression or 0.0, 5.0)
                    if refactor_gate
                    else max_gc_peak_regression
                )
                p_gc_alloc = max_gc_alloc_regression
                regressions.extend(
                    render_summary(
                        old_label,
                        new_label,
                        parallel_results,
                        eff_runs,
                        None,
                        None,
                        p_foot,
                        max_wall_reg=p_wall,
                        max_user_reg=p_user,
                        max_reclaims_reg=p_recl,
                        max_gc_peak_reg=p_gc_peak,
                        max_gc_alloc_reg=p_gc_alloc,
                        gc_abs_floor_mb=16,
                        require_gc_present=refactor_gate,
                        parallel_mode=True,
                        title_suffix=" (-j auto, COW/parallel)",
                    )
                )

        if jit_ab:
            jit_results: dict[str, tuple[AggregateMetrics, AggregateMetrics]] = {}
            console.print(
                "\n[bold]JIT Impact Check (`--jit off` vs `JIT on` on candidate):[/bold]"
            )
            for corpus_name, corpus_path in resolved_corpora:
                off_m = run_one(
                    f"{new_label}:off",
                    new_bin,
                    corpus_name,
                    corpus_path,
                    extra=new_jobs_extra,
                    pre_args=("--jit", "off"),
                    track_jit=False,
                    parallel_mode=primary_parallel,
                )
                jit_results[corpus_name] = (aggregate([off_m]), results[corpus_name][1])
            render_summary(
                f"{new_label} (--jit off)",
                f"{new_label} (JIT on)",
                jit_results,
                1,
                None,
                None,
                None,
                parallel_mode=primary_parallel,
            )

        if json_out is not None:
            payload = {
                "host": {"system": platform.system(), "machine": platform.machine()},
                "jobs": jobs,
                "baseline": {
                    "path": str(old_bin),
                    "sha256": old_sha,
                    "version": old_ver,
                },
                "candidate": {
                    "path": str(new_bin),
                    "sha256": new_sha,
                    "version": new_ver,
                },
                "runs": eff_runs,
                "jit_perf_fixtures": jit_perf_data,
                "corpora": {
                    c: {
                        "baseline": asdict(o.median),
                        "candidate": asdict(n.median),
                        "baseline_runs": [asdict(r) for r in o.runs],
                        "candidate_runs": [asdict(r) for r in n.runs],
                    }
                    for c, (o, n) in results.items()
                },
                "parallel_corpora": {
                    c: {
                        "baseline": asdict(o.median),
                        "candidate": asdict(n.median),
                        "baseline_runs": [asdict(r) for r in o.runs],
                        "candidate_runs": [asdict(r) for r in n.runs],
                    }
                    for c, (o, n) in parallel_results.items()
                },
                "regressions": regressions,
            }
            json_out.write_text(json.dumps(payload, indent=2) + "\n")
            console.print(f"Wrote JSON report to {json_out}")

        if regressions:
            console.print("\n[bold red]REGRESSION GATE FAILED:[/bold red]")
            for msg in regressions:
                console.print(f"  [red]- {msg}[/red]")
            sys.exit(2)
        elif refactor_gate:
            if skipped_notes:
                console.print(
                    f"\n[bold yellow]REFACTOR GATE PASSED (PARTIAL: {', '.join(skipped_notes)})[/bold yellow]"
                )
            else:
                console.print("\n[bold green]REFACTOR GATE PASSED[/bold green]")


if __name__ == "__main__":
    main()
