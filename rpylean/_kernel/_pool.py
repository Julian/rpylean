"""
Warm-checker pool (`_Spare`, `acquire`, `release`, `reset_spare`) for
`KernelChecker`.
"""

from rpython.rlib.objectmodel import specialize

from rpylean.objects import SAFETY_SAFE


class _Spare(object):
    """The pooled `KernelChecker` of the last declaration checked."""

    _attrs_ = ['checker']

    def __init__(self):
        self.checker = None


_SPARE = _Spare()


def _levels_subset(prev, cur):
    """Whether every universe parameter Name in ``prev`` is present in ``cur``."""
    if prev is cur:
        return True
    if prev is None:
        return False
    n = len(prev)
    if n == 0:
        return True
    if cur is None:
        return False
    m = len(cur)
    if n > m:
        return False
    if n == 1:
        p0 = prev[0]
        if m == 1:
            return cur[0] is p0
        i = 0
        while i < m:
            if cur[i] is p0:
                return True
            i += 1
        return False
    i = 0
    while i < n:
        p = prev[i]
        found = False
        j = 0
        while j < m:
            if cur[j] is p:
                found = True
                break
            j += 1
        if not found:
            return False
        i += 1
    return True


def _init_warm_cohort(checker, allow_warm):
    decl = checker.decl
    if (allow_warm
            and decl is not None
            and decl.index >= 0
            and decl.group < 0
            and decl.safety == SAFETY_SAFE
            and not checker.def_eq_hooked):
        checker._warm_max_index = decl.index
        checker._warm_levels = decl.levels
        checker._warm_safe_cohort = True
        checker._can_perm = True
    else:
        checker._warm_max_index = (
            decl.index if (decl is not None and decl.index >= 0) else -1
        )
        checker._warm_levels = None
        checker._warm_safe_cohort = False
        checker._can_perm = False
    checker._saw_nonperm = False


@specialize.arg(0)
def acquire(checker_cls, env, decl=None, allow_warm=False, record_nodes=True):
    """Acquire a pooled `KernelChecker` for ``env`` / ``decl``.

    When ``allow_warm`` is true and the spare checker belongs to the same
    `Environment`, is below its warm-cache caps, and declarations arrive in
    monotonic index order with ``group < 0``, it is reused without resetting.
    Safe consecutive declarations with compatible `decl.levels` share
    `check_gen` so verified subterms skip redundant re-checking; incompatible
    cohorts bump `check_gen` while preserving `_CHECKED_PERM` entries for
    closed, zero-level-param, safe subterms.

    ``record_nodes`` controls whether original AST nodes and binder metadata
    are recorded on `ExprArena` (forced on whenever ``env.tracer.writes`` is
    true); decoupled from ``allow_warm`` so cold `FlatDAG` checks (FFI,
    ``--max-memory``, ``--trace-stats``) avoid eager AST materialization and
    re-check with ``record_nodes=True`` only on error.
    """
    checker = _SPARE.checker
    if checker is None:
        return checker_cls(env, decl, allow_warm, record_nodes)
    _SPARE.checker = None
    checker._rebind_session(env, decl, allow_warm)
    want_record = record_nodes or checker.tracer.writes
    if (allow_warm
            and decl is not None
            and decl.index >= checker._warm_max_index
            and decl.group < 0
            and checker._last_env is env
            and not checker._is_clean
            and (checker.arena.record_nodes or not want_record)
            and checker.is_warm_ready()):
        safe_cur = (decl.safety == SAFETY_SAFE and not checker.def_eq_hooked)
        if (safe_cur
                and checker._warm_safe_cohort
                and _levels_subset(checker._warm_levels, decl.levels)):
            checker._warm_levels = decl.levels
        else:
            checker.check_gen += 1
            checker._warm_safe_cohort = safe_cur
            checker._warm_levels = decl.levels if safe_cur else None
        checker._warm_max_index = decl.index
        checker._can_perm = safe_cur
        checker._saw_nonperm = False
        checker._open_memo.clear()
        checker._decl_start_recs = checker.arena.nrecs
        checker.arena.record_nodes = want_record
        checker.recheck_on_error = True
        return checker
    if not checker._is_clean:
        checker.reset()
    checker._decl_start_recs = 0
    checker._last_env = env
    checker._is_clean = False
    checker.arena.record_nodes = want_record
    checker.recheck_on_error = not want_record
    _init_warm_cohort(checker, allow_warm)
    return checker


def release(checker, failed=False, keep_warm=False):
    """Hand back a checker whose declaration has been checked."""
    checker._census()
    checker._unbind_session()
    if _SPARE.checker is None:
        if failed or not keep_warm or not checker.is_warm_ready():
            checker.reset()
            checker._last_env = None
        _SPARE.checker = checker
    else:
        checker.free()


def reset_spare():
    """Reset the cached spare checker, if any."""
    checker = _SPARE.checker
    if checker is not None:
        checker.reset()
        checker._last_env = None
