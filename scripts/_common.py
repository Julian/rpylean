"""Shared stdlib-only helpers for rpylean developer scripts."""

from dataclasses import dataclass, field
from pathlib import Path
import collections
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
RE_JIT_OPT_GUARDS = re.compile(r"^opt guards:\s*(\d+)", re.MULTILINE)
RE_JIT_NVIRTUALS = re.compile(r"^nvirtuals:\s*(\d+)", re.MULTILINE)
RE_JIT_NVHOLES = re.compile(r"^nvholes:\s*(\d+)", re.MULTILINE)
RE_JIT_NVREUSED = re.compile(r"^nvreused:\s*(\d+)", re.MULTILINE)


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
    opt_guards: int = 0
    nvirtuals: int = 0
    nvholes: int = 0
    nvreused: int = 0

    @property
    def compile_s(self) -> float:
        return self.tracing_s + self.backend_s


@dataclass
class JitTraceHealth:
    """Structural quality diagnostics parsed from `PYPYLOG=jit-log-opt:`."""

    loops: int = 0
    bridges: int = 0
    loop_body_allocs: int = 0
    max_loop_body_allocs: int = 0
    bridge_allocs: int = 0
    const_thunk_val_reads: int = 0
    env_prev_derefs: int = 0
    max_env_chain: int = 0
    limit_check_guards: int = 0
    lam_node_guards: int = 0
    loop_alloc_types: collections.Counter[str] = field(
        default_factory=collections.Counter
    )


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
    rel = spec if spec.endswith(".ndjson") else f"{spec}.ndjson"
    for candidate in (tests_dir / "good" / rel, tests_dir / rel):
        if candidate.is_file():
            return candidate.stem, candidate
    raise error_cls(f"Corpus not found: {tests_dir / 'good' / rel} or {tests_dir / rel}")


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
    m_gd = RE_JIT_OPT_GUARDS.search(txt)
    m_nv = RE_JIT_NVIRTUALS.search(txt)
    m_nh = RE_JIT_NVHOLES.search(txt)
    m_nr = RE_JIT_NVREUSED.search(txt)
    return JitSummary(
        loops=int(m_lp.group(1)) if m_lp else 0,
        bridges=int(m_br.group(1)) if m_br else 0,
        aborts=sum(int(m.group(1)) for m in RE_JIT_ABORT.finditer(txt)),
        tracing_s=float(m_tr.group(1)) if m_tr else 0.0,
        backend_s=float(m_be.group(1)) if m_be else 0.0,
        opt_ops=int(m_op.group(1)) if m_op else 0,
        opt_guards=int(m_gd.group(1)) if m_gd else 0,
        nvirtuals=int(m_nv.group(1)) if m_nv else 0,
        nvholes=int(m_nh.group(1)) if m_nh else 0,
        nvreused=int(m_nr.group(1)) if m_nr else 0,
    )


_RE_TRACE_OFF = re.compile(r"^\+\d+:\s*")
_RE_ALLOC_OP = re.compile(
    r"^(p\d+)\s*=\s*(?:new_with_vtable|new_array(?:_clear)?|new)\("
)
_RE_SETFIELD_OBJ = re.compile(
    r"^setfield_gc\((p\d+),.*descr=<Field[PRNS]\s+[^\s>]+\.([A-Za-z0-9_]+)\.inst_"
)
_RE_CONST_THUNK_VAL = re.compile(
    r"getfield_gc_r\(ConstPtr\([^)]+\),\s*descr=<FieldP\s+[^\s>]*Thunk\.inst_val\b"
)
_RE_ENV_PREV = re.compile(r"getfield_gc_r\(.*Env\.inst_prev\b")
_RE_LIMIT_MASK = re.compile(r"int_and\([^,]+,\s*16383\)")
_RE_LAM_NODE_READ = re.compile(r"VClosure\.inst_lam_node\b")


def analyze_jit_trace_log(log_txt: str) -> JitTraceHealth:
    """Analyze `PYPYLOG=jit-log-opt:` blocks for allocation/guard health."""
    health = JitTraceHealth()
    in_block = ""
    block_lines: list[str] = []

    def _finish_block(kind: str, lines: list[str]) -> None:
        if kind == "loop":
            health.loops += 1
            # For peeled loops (2 labels), focus loop-body metrics on the inner
            # steady-state loop after the last `label(`; entry-bridge loops have
            # 0 or 1 labels and are analyzed in full.
            label_idxs = [
                idx
                for idx, s in enumerate(lines)
                if s.startswith("label(")
            ]
            body_lines = lines[label_idxs[-1] :] if len(label_idxs) >= 2 else lines
        else:
            health.bridges += 1
            body_lines = lines

        alloc_vars: dict[str, str] = {}
        env_chain = 0
        prev_was_lam = False
        for s in body_lines:
            am = _RE_ALLOC_OP.match(s)
            if am:
                alloc_vars[am.group(1)] = "(unknown)"
                env_chain = 0
                prev_was_lam = False
                continue
            sm = _RE_SETFIELD_OBJ.match(s)
            if sm:
                vname, clsname = sm.group(1), sm.group(2)
                if vname in alloc_vars and (
                    alloc_vars[vname] == "(unknown)"
                    or alloc_vars[vname]
                    in ("VCtor", "VClosure", "BaseThunk", "Thunk", "Cont")
                ):
                    alloc_vars[vname] = clsname
            if _RE_CONST_THUNK_VAL.search(s):
                health.const_thunk_val_reads += 1
            if _RE_ENV_PREV.search(s):
                health.env_prev_derefs += 1
                env_chain += 1
                health.max_env_chain = max(health.max_env_chain, env_chain)
            elif not s.startswith("guard_nonnull("):
                env_chain = 0
            if _RE_LIMIT_MASK.search(s):
                health.limit_check_guards += 1
            if prev_was_lam and s.startswith("guard_value("):
                health.lam_node_guards += 1
            prev_was_lam = bool(_RE_LAM_NODE_READ.search(s))

        n_allocs = len(alloc_vars)
        if kind == "loop":
            health.loop_body_allocs += n_allocs
            health.max_loop_body_allocs = max(health.max_loop_body_allocs, n_allocs)
            for clsname in alloc_vars.values():
                health.loop_alloc_types[clsname] += 1
        else:
            health.bridge_allocs += n_allocs

    for line in log_txt.splitlines():
        if "{jit-log-opt-loop" in line:
            in_block = "loop"
            block_lines = []
            continue
        if "{jit-log-opt-bridge" in line:
            in_block = "bridge"
            block_lines = []
            continue
        if "jit-log-opt-loop}" in line and in_block == "loop":
            _finish_block("loop", block_lines)
            in_block = ""
            continue
        if "jit-log-opt-bridge}" in line and in_block == "bridge":
            _finish_block("bridge", block_lines)
            in_block = ""
            continue
        if not in_block:
            continue
        s = line.strip()
        if not s or s.startswith(("[", "#", "debug_merge_point(")):
            continue
        block_lines.append(_RE_TRACE_OFF.sub("", s))

    return health
