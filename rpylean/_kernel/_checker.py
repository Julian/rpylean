"""
`KernelChecker`: unified pooled declaration checker, session/warm-pool
lifecycle, reference/limit enforcement, and `Expr`/`ExprId` boundaries.
"""

from time import clock

from rpython.rlib.debug import make_sure_not_resized
from rpython.rlib.objectmodel import dont_inline, import_from_mixin

from rpylean._env._analyses import (
    _PROP_MASK_DONE,
    _PROP_MASK_PLANS,
    init_prop_mask,
)
from rpylean._env._inductive import STAGE_IND_ONLY, STAGE_PRE_BLOCK
from rpylean._env._lookup import find_decl
from rpylean._rlib import rgcstats
from rpylean._scalar._vm import eval_closed_scalar
from rpylean.exceptions import (
    IncorrectLevelCount,
    LooseBoundVariable,
    MemoryExceeded,
    NotAProp,
    NotASort,
    NotYetDeclared,
    TypeMismatch,
    UndeclaredLevelParam,
    UnsafeReference,
    WallTimeExceeded,
)
from rpylean.objects import (
    BOOL_FALSE,
    BOOL_TRUE,
    LEVEL_ZERO,
    NAT,
    NAT_ZERO,
    PROP,
    SAFETY_SAFE,
    STRING,
    App,
    BVar,
    Const,
    Constructor,
    DAG_BVAR,
    DAG_FORALL,
    DAG_LAM,
    DAG_LBR_SHIFT,
    DAG_TAG_MASK,
    Definition,
    FVar,
    ForAll,
    Inductive,
    Lambda,
    Name,
    Quotient,
    Recursor,
    _NAT_SUCC_NAME,
    _QUOT_LIFT_NAME,
    _QUOT_MK_NAME,
    _next_cache_gen,
    is_nat_binop,
)

from rpylean._kernel._ll import (
    IntMap,
    IntSet,
    KIND_FORALL,
    PairMap,
    _AND_NAME,
    _BOOL_AND_NAME,
    _BOOL_NOT_NAME,
    _BOOL_OR_NAME,
    _COND_NAME,
    _DITE_NAME,
    _ITE_NAME,
    _LF_BOOL_ARG0,
    _LF_CLASSIFIED,
    _LF_CTOR,
    _LF_DELTA,
    _LF_HINT_OVF,
    _LF_HINT_SHIFT,
    _LF_ITE,
    _LF_NAT_BINOP,
    _LF_NAT_SUCC,
    _LF_NAT_ZERO,
    _LF_QUOT_LIFT,
    _LF_QUOT_MK,
    _LF_RECURSOR,
    _LF_SHORT_BOOL,
    _MEMO_LIMIT,
    _OPEN_RECORDS,
    _OR_NAME,
    _WARM_MAX_EQV,
    _WARM_MAX_FAILED,
    _WARM_MAX_LEAVES,
    _WARM_MAX_NEQ,
    _WARM_MAX_RECS,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
)
from rpylean._kernel._arena import ExprArena
from rpylean._kernel._decl import check_declaration
from rpylean._kernel._defeq import _DefEqMixin, _install_def_eq_slow
from rpylean._kernel._infer import _InferMixin
from rpylean._kernel._infer_pat import (
    _InferPatMixin,
    _install_infer_lambda_expected,
)
from rpylean._kernel._proj import _ProjMixin
from rpylean._kernel._whnf import (
    _WhnfMixin,
    _install_nat_reducers,
    _install_unfold_fast,
)


class KernelChecker(object):
    """
    Unified pooled Lean kernel type checker over `ExprArena` (`ExprId` ints),
    with explicit `*_expr` boundary wrappers for persistent `Expr` objects.

    Every step mirrors Lean's kernel: `whnf_core` is beta / zeta /
    projection / iota / quot only, `whnf` adds native Nat arithmetic
    and one delta layer per iteration, `def_eq` runs the same sequence
    of checks in the same order, and `infer` opens each binder with one
    canonical free variable per binder record.

    Per-declaration session fields (`env`, `decl`, `declarations`, `tracer`,
    limits, `stage_block`, `allowed_levels`) are rebound on `acquire` and
    cleared on `release`, avoiding per-declaration wrapper allocation while
    reusing the underlying unmanaged `ExprArena` and hash tables.
    """

    _attrs_ = [
        # Per-declaration session fields (rebound on acquire, cleared on release)
        'env', 'decl', 'declarations', 'tracer',
        'max_wall_time', 'max_memory', 'has_limits', 'def_eq_hooked',
        'start_time', 'start_peak',
        '_whnf_tick', '_keep_warm', '_released',
        'stage_block', 'allowed_levels',
        # Scratchpad arena, raw tables, and warm-cache state
        'arena', '_rule_memo', '_fvars', '_top_fvars',
        '_open_memo', '_decl_start_recs',
        '_eqv_count', '_neq', '_failed',
        '_ld_h1', '_ld_h2', '_proj_rem', '_rem_plen',
        '_nat_binop_depth', '_freed',
        'check_gen', '_last_env', '_is_clean', 'recheck_on_error',
        '_warm_max_index', '_warm_levels', '_warm_safe_cohort',
        '_can_perm', '_saw_nonperm',
        '_proj_field_cache', '_proj_fidxs', '_proj_fidx_top', '_proj_popped',
        '_proj_raw_id',
        'h_prop', 'h_true', 'h_false', 'h_nat', 'h_nat_zero', 'h_string',
    ]
    _immutable_fields_ = [
        'arena', '_open_memo', '_rule_memo', '_proj_field_cache',
        '_fvars', '_top_fvars', '_neq', '_failed',
    ]

    _LAZY_DELTA_MAX_ITER = 100000

    # Mask for the wall-time sampling: `clock()` is read every 1024th
    # tick so the per-tick cost stays a counter bump and a mask test.
    _WALL_TIME_SAMPLE_MASK = 1023

    import_from_mixin(_WhnfMixin)
    import_from_mixin(_ProjMixin)
    import_from_mixin(_InferMixin)
    import_from_mixin(_InferPatMixin)
    import_from_mixin(_DefEqMixin)

    def __init__(self, env, decl=None, allow_warm=False):
        self.arena = ExprArena(cow_mode=env.cow_mode)
        #: (heavy open record, context chain and mode) -> its type there
        self._open_memo = PairMap(1 << 8)
        self._open_memo.limit = _MEMO_LIMIT
        self._decl_start_recs = 0
        #: (rec const leaf index, ctor leaf index) -> rule rhs handle
        self._rule_memo = IntMap(1 << 8, keep_cap=1 << 12)
        #: (const leaf index, depth, fidx chain) -> imported raw field handle
        self._proj_field_cache = IntMap(1 << 8, keep_cap=1 << 12)
        #: Re-entrant stack of pending projection field indices for `try_proj`.
        fidxs = [0] * 32
        make_sure_not_resized(fidxs)
        self._proj_fidxs = fidxs
        self._proj_fidx_top = 0
        self._proj_popped = 0
        self._proj_raw_id = -1
        #: (binder record, domain) -> the free-variable leaf opening it
        self._fvars = IntMap(1 << 8, keep_cap=1 << 13)
        #: (top-level telescope idx + 1, domain) -> canonical FVar leaf
        self._top_fvars = IntMap(1 << 8, keep_cap=1 << 12)
        #: number of union-find merges recorded in `arena.memos[M_EQV]`/`leaf_eqv`
        self._eqv_count = 0
        #: pairs proven NOT def-eq (packed symmetric keys, 8 B/slot, capped at 32 MiB)
        self._neq = IntSet(1 << 10, limit=1 << 22)
        #: pairs whose same-head argument comparison failed (symmetric, 8 B/slot)
        self._failed = IntSet(1 << 8, limit=1 << 22)
        #: Out-slots for `_try_lazy_delta` and `_proj_lazy_eq` (zero-tuple return)
        self._ld_h1 = 0
        self._ld_h2 = 0
        self._proj_rem = 0
        self._rem_plen = 0
        self._nat_binop_depth = 0
        self._freed = False
        #: Generation tag for `check=True` memos so warm cross-declaration
        #: caches re-verify reference ordering, safety, and universe params
        #: on every declaration while reusing pure whnf/infer/def_eq memos.
        self.check_gen = 1
        self._last_env = env
        self._is_clean = False
        self._rebind_session(env, decl, allow_warm)
        self.arena.record_nodes = (not allow_warm) or self.tracer.writes
        self.recheck_on_error = not self.arena.record_nodes
        _init_warm_cohort(self, allow_warm)
        self._forget()

    def _rebind_session(self, env, decl, allow_warm):
        self.env = env
        self.decl = decl
        self.declarations = env.declarations
        self.tracer = env.tracer
        self.max_wall_time = env.max_wall_time
        self.max_memory = env.max_memory
        self.has_limits = env.max_wall_time > 0.0 or env.max_memory > 0
        self.def_eq_hooked = self.has_limits or self.tracer.recording
        self.start_time = clock() if env.max_wall_time > 0.0 else 0.0
        self.start_peak = rgcstats.peak_memory() if env.max_memory > 0 else 0
        self._whnf_tick = 0
        self._nat_binop_depth = 0
        self._keep_warm = allow_warm
        self._released = False
        self.stage_block = None
        self.allowed_levels = decl.levels if decl is not None else None

    def _unbind_session(self):
        self.env = None
        self.decl = None
        self.declarations = None
        self.tracer = None
        self.allowed_levels = None
        self.stage_block = None

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.release(exc_type is not None)

    def release(self, failed=False):
        """Release this checker session back to the spare pool (or free it)."""
        if self._released:
            return
        self._released = True
        release(self, failed, self._keep_warm and not failed)

    # ---- per-declaration limits and reference rules ----------------------

    def check_level(self, level):
        """Verify every universe parameter in ``level`` is declared on the
        declaration currently under check."""
        if not level.has_param:
            return
        allowed = self.allowed_levels
        if allowed is None:
            return
        bad = level.check_params(allowed)
        if bad is not None:
            raise UndeclaredLevelParam(bad)

    def tick_wall_time(self):
        """
        Count a reduction step; every 1024th one, check whether
        `max_wall_time` or `max_memory` has been exceeded.
        """
        self._whnf_tick += 1
        if (self._whnf_tick & self._WALL_TIME_SAMPLE_MASK) != 0:
            return
        max_wall_time = self.max_wall_time
        max_memory = self.max_memory
        if max_wall_time <= 0.0 and max_memory <= 0:
            return
        if max_wall_time > 0.0:
            elapsed = clock() - self.start_time
            if elapsed > max_wall_time:
                name = self.decl.name if self.decl is not None else Name.ANONYMOUS
                raise WallTimeExceeded(name, elapsed, max_wall_time)
        if max_memory > 0:
            # Two triggers: live heap above the cap (even a major
            # collection can't shrink below this), or this decl pushing
            # the process-wide footprint high-water mark up by more
            # than the cap (`TOTAL_MEMORY` oscillates with the major
            # collection cycle, so it alone misses footprint spikes —
            # the thing that actually drives the machine into swap).
            live = rgcstats.live_memory()
            if live > max_memory:
                name = self.decl.name if self.decl is not None else Name.ANONYMOUS
                raise MemoryExceeded(name, live, max_memory)
            growth = rgcstats.peak_memory() - self.start_peak
            if growth > max_memory:
                name = self.decl.name if self.decl is not None else Name.ANONYMOUS
                raise MemoryExceeded(name, growth, max_memory)

    @dont_inline
    def _raise_level_count(self, const, target):
        raise IncorrectLevelCount(
            const.name, len(target.levels), len(const.levels),
        )

    @dont_inline
    def _raise_not_yet_declared(self, const):
        raise NotYetDeclared(self.declarations, const)

    @dont_inline
    def _raise_unsafe_reference(self, const, target):
        raise UnsafeReference(self.declarations, const, target.safety)

    @dont_inline
    def _check_grouped_reference(self, const, current, target):
        block = self.stage_block
        if target.group == current.group:
            if block is not None:
                if block.stage == STAGE_PRE_BLOCK:
                    raise NotYetDeclared(self.declarations, const)
                if block.stage == STAGE_IND_ONLY:
                    if not isinstance(target.kind, Inductive):
                        raise NotYetDeclared(self.declarations, const)
                    if not block.is_declared_name(target.name):
                        raise NotYetDeclared(self.declarations, const)
            return
        if block is not None and block.block_min_index >= 0:
            if target.index >= block.block_min_index:
                raise NotYetDeclared(self.declarations, const)
        elif current.index >= 0 and target.index >= current.index:
            raise NotYetDeclared(self.declarations, const)

    def check_reference(self, const, target):
        """
        ``const``, occurring in the declaration under check, names the
        declaration ``target``: verify the declaration may use it.

        It must supply the exact number of universe levels ``target``
        declares; it may not use anything declared after it, nor itself,
        except within its own block (and only what is already in scope at
        the current stage of checking an inductive block); and it may not
        use anything less safe than it is.
        """
        if len(const.levels) != len(target.levels):
            self._raise_level_count(const, target)
        current = self.decl
        if current is None:
            return
        if current.group >= 0:
            self._check_grouped_reference(const, current, target)
        elif current.index >= 0 and target.index >= current.index:
            self._raise_not_yet_declared(const)
        if target.safety > current.safety:
            self._raise_unsafe_reference(const, target)

    # ---- warm-pool and raw-memory lifecycle ------------------------------

    def is_warm_ready(self):
        """Whether this checker is small enough to stay warm for another
        declaration without growing unboundedly."""
        arena = self.arena
        return (
            arena.nrecs < _WARM_MAX_RECS
            and arena.nleaves < _WARM_MAX_LEAVES
            and self._eqv_count < _WARM_MAX_EQV
            and self._neq.size < _WARM_MAX_NEQ
            and self._failed.size < _WARM_MAX_FAILED
            and self.check_gen < 0x70000000
        )

    def _forget(self):
        """Start over on everything the garbage collector looks after."""
        arena = self.arena
        self.h_prop = arena.leaf_for(PROP)
        self.h_true = arena.leaf_for(BOOL_TRUE)
        self.h_false = arena.leaf_for(BOOL_FALSE)
        self.h_nat = arena.leaf_for(NAT)
        self.h_nat_zero = arena.leaf_for(NAT_ZERO)
        self.h_string = arena.leaf_for(STRING)

    def _census(self):
        arena = self.arena
        tracer = self.tracer
        if tracer is not None and tracer.recording:
            tracer.census(
                arena.nrecs, arena.nleaves, arena._inst_memo.count(),
                arena._shift_memo.count(), arena._bind_memo.count(),
                self._eqv_count, self._neq.size, self._failed.size,
            )

    def reset(self):
        """Empty the checker for another declaration, keeping its memory."""
        self.arena.reset()
        self.arena.record_nodes = True
        self._rule_memo.clear()
        self._proj_field_cache.clear()
        self._proj_fidx_top = 0
        self._nat_binop_depth = 0
        self._fvars.clear()
        self._top_fvars.clear()
        self._eqv_count = 0
        self._neq.clear()
        self._failed.clear()
        self._open_memo.clear()
        self._decl_start_recs = 0
        self.check_gen = 1
        self._is_clean = True
        self.recheck_on_error = False
        self._warm_max_index = -1
        self._warm_levels = None
        self._warm_safe_cohort = False
        self._can_perm = False
        self._saw_nonperm = False
        self._forget()

    def free(self):
        """Release all unmanaged raw memory owned by this checker."""
        if self._freed:
            return
        self._freed = True
        self._unbind_session()
        self._last_env = None
        self.arena.free()
        self._rule_memo.free()
        self._proj_field_cache.free()
        self._fvars.free()
        self._top_fvars.free()
        self._neq.free()
        self._failed.free()
        self._open_memo.free()

    # ---- leaf classification and Prop argument masks ---------------------

    def _leaf_decl(self, head, const):
        j = leaf_index(head)
        decl = self.arena.leaf_decl[j]
        if decl is not None:
            return decl
        decl = find_decl(self.declarations, const.name)
        if decl is not None:
            self.arena.leaf_decl[j] = decl
        return decl

    def _leaf_flags(self, h):
        if not is_leaf(h):
            return _LF_CLASSIFIED
        j = leaf_index(h)
        f = _s32(self.arena.leaf_head_kind[j])
        if f != 0:
            return f
        return self._classify_const_leaf(h, j)

    def _prop_mask_for(self, head):
        """Bitmask of argument positions (0..61) of ``head`` whose domain
        lives in ``Prop`` (and can therefore be skipped by proof irrelevance
        during same-head application comparison once all earlier arguments
        agree). Only active while checking a declaration (when both sides of
        every `def_eq` are guaranteed well-typed) and when trace writing is
        off."""
        if not is_leaf(head) or self.decl is None:
            return 0
        tracer = self.tracer
        if tracer.recording and tracer.writes:
            return 0
        j = leaf_index(head)
        m = self.arena.leaf_prop_mask[j]
        if m != 0:
            return m
        return self._compute_prop_mask(head, j)

    @dont_inline
    def _compute_prop_mask(self, head, j):
        arena = self.arena
        # Store the done sentinel before walking `ty` so any re-entrant call
        # for the same head sees mask 0 and terminates soundly.
        arena.leaf_prop_mask[j] = _PROP_MASK_DONE
        e = arena.leaves[j]
        decl = None
        if isinstance(e, Const):
            decl = self._leaf_decl(head, e)
            if decl is None or len(e.levels) != len(decl.levels):
                return _PROP_MASK_DONE
            dm = decl._prop_mask
            if dm == 0:
                dm = init_prop_mask(decl, self.declarations, self.env.dag)
            if dm > 0:
                arena.leaf_prop_mask[j] = dm
                return dm
            if dm <= -2:
                res = _PROP_MASK_PLANS.get((-dm) - 2).eval(
                    decl.levels, e.levels,
                )
                arena.leaf_prop_mask[j] = res
                return res
        elif isinstance(e, FVar):
            if _s32(arena.leaf_infer[j]) == 0:
                return _PROP_MASK_DONE
        else:
            return _PROP_MASK_DONE
        ty = self.infer(head, False)
        mask = 0
        fvars = []
        k = 0
        while k < 62:
            if arena.kind(ty) != KIND_FORALL:
                nf = len(fvars)
                if nf > 0:
                    if arena.loose_bvar_range(ty) > 0:
                        ty = arena.instantiate_multi_rev(ty, fvars, nf, 0)
                    fvars = []
                ty = self.whnf(ty)
                if arena.kind(ty) != KIND_FORALL:
                    break
            dom = arena.field_a(ty)
            nf = len(fvars)
            if nf > 0 and arena.loose_bvar_range(dom) > 0:
                dom = arena.instantiate_multi_rev(dom, fvars, nf, 0)
            if arena.sort_leaf(dom) is None:
                s = self.infer(dom, False)
                if s != self.h_prop and arena.sort_leaf(s) is None:
                    s = self.whnf(s)
                if s == self.h_prop:
                    mask |= (1 << k)
            body = arena.field_b(ty)
            if arena.loose_bvar_range(body) == 0:
                if len(fvars) > 0:
                    self._close_fvars(fvars)
                    fvars = []
            else:
                fvars.append(self._open_fvar(ty, dom))
            ty = body
            k += 1
        if len(fvars) > 0:
            self._close_fvars(fvars)
        res = _PROP_MASK_DONE | mask
        arena.leaf_prop_mask[j] = res
        if decl is not None and len(decl.levels) == 0:
            decl._prop_mask = res
        return res

    @dont_inline
    def _classify_const_leaf(self, h, j):
        const = self.arena.leaves[j]
        assert isinstance(const, Const)
        name = const.name
        flags = 0
        if name.syntactic_eq(_NAT_SUCC_NAME):
            flags |= _LF_NAT_SUCC
        elif name.syntactic_eq(NAT_ZERO.name):
            flags |= _LF_NAT_ZERO
        elif is_nat_binop(name):
            flags |= _LF_NAT_BINOP
        elif name.syntactic_eq(_ITE_NAME) or name.syntactic_eq(_DITE_NAME):
            flags |= (_LF_ITE | _LF_BOOL_ARG0)
        elif (name.syntactic_eq(_BOOL_AND_NAME)
              or name.syntactic_eq(_BOOL_OR_NAME)
              or name.syntactic_eq(_AND_NAME)
              or name.syntactic_eq(_OR_NAME)):
            flags |= (_LF_SHORT_BOOL | _LF_BOOL_ARG0)
        elif name.syntactic_eq(_BOOL_NOT_NAME) or name.syntactic_eq(_COND_NAME):
            flags |= _LF_BOOL_ARG0
        decl = self._leaf_decl(h, const)
        if decl is not None:
            flags |= _LF_CLASSIFIED
            dk = decl.kind
            if isinstance(dk, Recursor):
                flags |= _LF_RECURSOR
            elif isinstance(dk, Constructor):
                flags |= _LF_CTOR
            elif isinstance(dk, Quotient):
                if dk.kind == Quotient.KIND_LIFT and name.syntactic_eq(_QUOT_LIFT_NAME):
                    flags |= _LF_QUOT_LIFT
                elif dk.kind == Quotient.KIND_CTOR and name.syntactic_eq(_QUOT_MK_NAME):
                    flags |= _LF_QUOT_MK
            elif isinstance(dk, Definition):
                if (dk.has_delta_reduce_target()
                        and len(const.levels) == len(decl.levels)):
                    flags |= _LF_DELTA
                    henc = dk.hint + 2
                    if henc < 0 or henc >= _LF_HINT_OVF:
                        henc = _LF_HINT_OVF
                    flags |= (henc << _LF_HINT_SHIFT)
            self.arena.leaf_head_kind[j] = _u32(flags)
        return flags

    @dont_inline
    def _delta_hint_slow(self, head):
        decl = self.arena.leaf_decl[leaf_index(head)]
        assert decl is not None
        dk = decl.kind
        assert isinstance(dk, Definition)
        return dk.hint

    # ---- Expr-level boundary wrappers ------------------------------------

    def export_expr(self, eid):
        """Reconstruct a persistent `Expr` from an arena `ExprId`."""
        return self.arena.export_expr(eid)

    def whnf_expr(self, expr):
        """The weak head normal form of ``expr``."""
        eid = self.arena.import_expr(expr)
        result = self.whnf(eid)
        if result == eid:
            return expr
        return self.export_expr(result)

    def infer_expr(self, expr):
        """The type of ``expr``, checking it along the way."""
        return self.export_expr(
            self.infer(self.arena.import_expr(expr), True),
        )

    def infer_sort_expr(self, expr):
        """Infer the type of ``expr`` and WHNF it inside the arena without an
        intermediate export/import round-trip, returning its `Sort` or ``None``."""
        arena = self.arena
        t = self.infer(arena.import_expr(expr), True)
        s = arena.sort_leaf(t)
        if s is not None:
            return s
        return arena.sort_leaf(self.whnf(t))

    def ensure_sort_expr(self, expr):
        """Verify ``expr`` has a `Sort` type, returning ``None`` on success
        or a `NotASort` error without an intermediate export/import round-trip."""
        arena = self.arena
        t = self.infer(arena.import_expr(expr), True)
        if arena.sort_leaf(t) is not None or arena.sort_leaf(self.whnf(t)) is not None:
            return None
        return NotASort(
            self.declarations, expr, inferred_type=self.export_expr(t), name=None,
        )

    def ensure_sort_dag(self, dag, type_id):
        """Verify `FlatDAG` node ``type_id`` has a `Sort` type."""
        arena = self.arena
        t = self.infer(arena.import_dag(dag, type_id), True)
        if arena.sort_leaf(t) is not None or arena.sort_leaf(self.whnf(t)) is not None:
            return None
        return NotASort(
            self.declarations,
            dag.materialize(type_id),
            inferred_type=self.export_expr(t),
            name=None,
        )

    def def_eq_expr(self, expr1, expr2):
        """Whether ``expr1`` and ``expr2`` are definitionally equal."""
        arena = self.arena
        return self.def_eq(
            arena.import_expr(expr1), arena.import_expr(expr2),
        )

    def eval_scalar_expr(self, expr):
        """Evaluate a closed expression to a `LitNat` or `Bool` constant
        via `ScalarVM`, or return ``None`` if evaluation bails or yields
        a non-scalar."""
        eid = self.arena.import_expr(expr)
        res = eval_closed_scalar(self, eid)
        if res == 0:
            return None
        return self.export_expr(res)

    # ---- declaration & value checking ------------------------------------

    def check_declaration(self, decl):
        """Type-check ``decl``; returns a `CheckError` or ``None``."""
        return check_declaration(decl, self)

    def _check_value_joint_ast(self, type, value, prop):
        """Jointly check a leading `ForAll` / `Lambda` telescope directly
        on the raw AST: imports binder domains, codomain, and proof body with
        canonical `_top_fvar` handles substituted inline (eliminating both
        throwaway `BVar`-bearing records and `instantiate_multi_rev`).

        Returns True when accepted, False to fall back to the general path for
        diagnostics (top-level NotASort / NotAProp / TypeMismatch)."""
        arena = self.arena
        levels = []
        fvars = arena._fvar_buf
        nf = 0
        tcur = type
        vcur = value
        try:
            while isinstance(tcur, ForAll) and isinstance(vcur, Lambda):
                t_dom_ast = tcur.type
                v_dom_ast = vcur.type
                if t_dom_ast is v_dom_ast:
                    if nf == 0 or t_dom_ast.loose_bvar_range() == 0:
                        dom = arena.import_expr(t_dom_ast)
                    elif isinstance(t_dom_ast, BVar):
                        bid = t_dom_ast.id
                        dom = (
                            _s32(fvars[nf - 1 - bid])
                            if bid < nf
                            else arena.bvar(bid - nf)
                        )
                    else:
                        dom = arena.import_expr_fvars_buf(
                            t_dom_ast, nf, _next_cache_gen(),
                        )
                        if arena._fvar_base_gen != 0:
                            arena.clear_fvar_gens()
                else:
                    if nf == 0:
                        dom = arena.import_expr(t_dom_ast)
                        vdom = arena.import_expr(v_dom_ast)
                    else:
                        fg = _next_cache_gen()
                        dom = arena.import_expr_fvars_buf(t_dom_ast, nf, fg)
                        vdom = arena.import_expr_fvars_buf(v_dom_ast, nf, fg)
                        if arena._fvar_base_gen != 0:
                            arena.clear_fvar_gens()
                    if vdom != dom:
                        break
                levels.append(self._ensure_sort(dom, True))
                tnxt = tcur.body
                vnxt = vcur.body
                if (tnxt.loose_bvar_range() == 0
                        and vnxt.loose_bvar_range() == 0):
                    nf = 0
                else:
                    if nf >= arena._fvar_buf_cap:
                        fvars = arena._grow_fvar_buf(nf + 1)
                    fvars[nf] = _u32(self._top_fvar(nf, vcur, dom))
                    nf += 1
                tcur = tnxt
                vcur = vnxt
            if len(levels) == 0:
                return False
            fgen = 0
            if nf > 0 and (
                    tcur.loose_bvar_range() > 0 or vcur.loose_bvar_range() > 0):
                fgen = _next_cache_gen()
            if nf > 0 and tcur.loose_bvar_range() > 0:
                tcur_h = arena.import_expr_fvars_buf(tcur, nf, fgen)
                if arena._cow_mode:
                    if arena._fvar_base_gen != 0 or arena._fvar_gens_len > 0:
                        arena.clear_fvar_gens()
                    fgen = _next_cache_gen()
            else:
                tcur_h = arena.import_expr(tcur)
            t_ty = self.infer(tcur_h, True)
            t_sort = arena.sort_leaf(self.whnf(t_ty))
            if t_sort is None:
                return False
            level = t_sort.level
            i = len(levels) - 1
            while i >= 0:
                level = levels[i].imax(level)
                i -= 1
            if prop and not level.eq(LEVEL_ZERO):
                return False
            if nf > 0 and vcur.loose_bvar_range() > 0:
                vcur_h = arena.import_expr_fvars_buf(vcur, nf, fgen)
            else:
                vcur_h = arena.import_expr(vcur)
        finally:
            if arena._fvar_base_gen != 0 or arena._fvar_gens_len > 0:
                arena.clear_fvar_gens()
        val_ty = self.infer_expected(vcur_h, tcur_h)
        return self.def_eq(tcur_h, val_ty)

    def check_value(self, type, value, prop):
        """
        Check a definition-like declaration: ``type`` must be a sort (a
        proposition when ``prop``, for a theorem) and ``value`` must
        have that type. Returns ``None`` when accepted, a `CheckError`
        when rejected.
        """
        arena = self.arena
        if value.loose_bvar_range() > 0:
            raise LooseBoundVariable(value.loose_bvar_range() - 1)
        if (not self.def_eq_hooked
                and isinstance(type, ForAll)
                and isinstance(value, Lambda)
                and type.loose_bvar_range() == 0
                and not type.has_fvar()
                and not value.has_fvar()
                and arena.nrecs - self._decl_start_recs < _OPEN_RECORDS):
            if self._check_value_joint_ast(type, value, prop):
                return None
        ty = arena.import_expr(type)
        val = arena.import_expr(value)
        ty_ty = self.infer(ty, True)
        ty_ty_whnf = self.whnf(ty_ty)
        sort = arena.sort_leaf(ty_ty_whnf)
        if sort is None:
            return NotASort(
                self.declarations, type,
                inferred_type=self.export_expr(ty_ty), name=None,
            )
        if prop and not sort.level.eq(LEVEL_ZERO):
            return NotAProp(
                self.declarations, type, inferred_sort=sort, name=None,
            )
        val_ty = self.infer_expected(val, ty)
        if self.tracer.recording:
            self.tracer.phase("infer value")
        ok = self.def_eq(ty, val_ty)
        if self.tracer.recording:
            self.tracer.phase("def_eq type")
        if not ok:
            return TypeMismatch(
                self.declarations, value, type,
                inferred_type=self.export_expr(val_ty),
            )
        return None

    def _check_value_joint_dag(self, dag, type_id, value_id, prop):
        """Fast path for `check_value_dag` when ``type_id`` is a `DAG_FORALL`
        and ``value_id`` is a `DAG_LAM`: peel matching outer binders directly
        from `FlatDAG`, importing shared domains (`t_dom_id == v_dom_id`) once."""
        arena = self.arena
        nodes = dag.nodes
        levels = []
        fvars = arena._fvar_buf
        nf = 0
        tcur_id = type_id
        vcur_id = value_id
        try:
            while ((_s32(nodes[tcur_id * 3]) & DAG_TAG_MASK) == DAG_FORALL
                    and (_s32(nodes[vcur_id * 3]) & DAG_TAG_MASK) == DAG_LAM):
                t_dom_id = _s32(nodes[tcur_id * 3 + 1])
                v_dom_id = _s32(nodes[vcur_id * 3 + 1])
                if t_dom_id == v_dom_id:
                    td_hdr = _s32(nodes[t_dom_id * 3])
                    if nf == 0 or (td_hdr >> DAG_LBR_SHIFT) == 0:
                        dom = arena.import_dag(dag, t_dom_id)
                    elif (td_hdr & DAG_TAG_MASK) == DAG_BVAR:
                        bid = _s32(nodes[t_dom_id * 3 + 1])
                        dom = (
                            _s32(fvars[nf - 1 - bid])
                            if bid < nf
                            else arena.bvar(bid - nf)
                        )
                    else:
                        dom = arena.import_dag_fvars_buf(
                            dag, t_dom_id, nf, _next_cache_gen(),
                        )
                        if arena._fvar_base_gen != 0:
                            arena.clear_fvar_gens()
                else:
                    if nf == 0:
                        dom = arena.import_dag(dag, t_dom_id)
                        vdom = arena.import_dag(dag, v_dom_id)
                    else:
                        fg = _next_cache_gen()
                        dom = arena.import_dag_fvars_buf(dag, t_dom_id, nf, fg)
                        vdom = arena.import_dag_fvars_buf(dag, v_dom_id, nf, fg)
                        if arena._fvar_base_gen != 0:
                            arena.clear_fvar_gens()
                    if vdom != dom:
                        break
                levels.append(self._ensure_sort(dom, True))
                tnxt_id = _s32(nodes[tcur_id * 3 + 2])
                vnxt_id = _s32(nodes[vcur_id * 3 + 2])
                if ((_s32(nodes[tnxt_id * 3]) >> DAG_LBR_SHIFT) == 0
                        and (_s32(nodes[vnxt_id * 3]) >> DAG_LBR_SHIFT) == 0):
                    nf = 0
                else:
                    if nf >= arena._fvar_buf_cap:
                        fvars = arena._grow_fvar_buf(nf + 1)
                    fvars[nf] = _u32(self._top_fvar(nf, None, dom))
                    nf += 1
                tcur_id = tnxt_id
                vcur_id = vnxt_id
            if len(levels) == 0:
                return False
            fgen = 0
            t_lbr = _s32(nodes[tcur_id * 3]) >> DAG_LBR_SHIFT
            v_lbr = _s32(nodes[vcur_id * 3]) >> DAG_LBR_SHIFT
            if nf > 0 and (t_lbr > 0 or v_lbr > 0):
                fgen = _next_cache_gen()
            if nf > 0 and t_lbr > 0:
                tcur_h = arena.import_dag_fvars_buf(dag, tcur_id, nf, fgen)
            else:
                tcur_h = arena.import_dag(dag, tcur_id)
            t_ty = self.infer(tcur_h, True)
            t_sort = arena.sort_leaf(self.whnf(t_ty))
            if t_sort is None:
                return False
            level = t_sort.level
            i = len(levels) - 1
            while i >= 0:
                level = levels[i].imax(level)
                i -= 1
            if prop and not level.eq(LEVEL_ZERO):
                return False
            if nf > 0 and v_lbr > 0:
                vcur_h = arena.import_dag_fvars_buf(dag, vcur_id, nf, fgen)
            else:
                vcur_h = arena.import_dag(dag, vcur_id)
        finally:
            if arena._fvar_base_gen != 0 or arena._fvar_gens_len > 0:
                arena.clear_fvar_gens()
        val_ty = self.infer_expected(vcur_h, tcur_h)
        return self.def_eq(tcur_h, val_ty)

    def check_value_dag(self, dag, type_id, value_id, prop):
        """Check a theorem/opaque whose type and proof live in `FlatDAG`."""
        arena = self.arena
        if arena.record_nodes:
            return self.check_value(
                dag.materialize(type_id), dag.materialize(value_id), prop,
            )
        lbr = dag.loose_bvar_range(value_id)
        if lbr > 0:
            raise LooseBoundVariable(lbr - 1)
        if (not self.def_eq_hooked
                and dag.tag(type_id) == DAG_FORALL
                and dag.tag(value_id) == DAG_LAM
                and dag.loose_bvar_range(type_id) == 0
                and arena.nrecs - self._decl_start_recs < _OPEN_RECORDS):
            if self._check_value_joint_dag(dag, type_id, value_id, prop):
                return None
        ty = arena.import_dag(dag, type_id)
        val = arena.import_dag(dag, value_id)
        ty_ty = self.infer(ty, True)
        ty_ty_whnf = self.whnf(ty_ty)
        sort = arena.sort_leaf(ty_ty_whnf)
        if sort is None:
            return NotASort(
                self.declarations, dag.materialize(type_id),
                inferred_type=self.export_expr(ty_ty), name=None,
            )
        if prop and not sort.level.eq(LEVEL_ZERO):
            return NotAProp(
                self.declarations, dag.materialize(type_id),
                inferred_sort=sort, name=None,
            )
        val_ty = self.infer_expected(val, ty)
        if self.tracer.recording:
            self.tracer.phase("infer value")
        ok = self.def_eq(ty, val_ty)
        if self.tracer.recording:
            self.tracer.phase("def_eq type")
        if not ok:
            return TypeMismatch(
                self.declarations, dag.materialize(value_id),
                dag.materialize(type_id),
                inferred_type=self.export_expr(val_ty),
            )
        return None


_install_infer_lambda_expected(KernelChecker)
_install_def_eq_slow(KernelChecker)
_install_nat_reducers(KernelChecker)
_install_unfold_fast(KernelChecker)


class _Spare(object):
    """The pooled `KernelChecker` of the last declaration checked."""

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


def acquire(env, decl=None, allow_warm=False):
    """Acquire a pooled `KernelChecker` for ``env`` / ``decl``.

    When ``allow_warm`` is true and the spare checker belongs to the same
    `Environment`, is below its warm-cache caps, and declarations arrive in
    monotonic index order with ``group < 0``, it is reused without resetting.
    Safe consecutive declarations with compatible `decl.levels` share
    `check_gen` so verified subterms skip redundant re-checking; incompatible
    cohorts bump `check_gen` while preserving `_CHECKED_PERM` entries for
    closed, zero-level-param, safe subterms.
    """
    checker = _SPARE.checker
    if checker is None:
        return KernelChecker(env, decl, allow_warm)
    _SPARE.checker = None
    checker._rebind_session(env, decl, allow_warm)
    want_cow = env.cow_mode
    if checker.arena._cow_mode != want_cow:
        checker.arena.set_cow_mode(want_cow)
        checker.reset()
    if (allow_warm
            and decl is not None
            and decl.index >= checker._warm_max_index
            and decl.group < 0
            and checker._last_env is env
            and not checker._is_clean
            and (checker.arena.record_nodes or not checker.tracer.writes)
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
        checker.arena.record_nodes = checker.tracer.writes
        checker.recheck_on_error = True
        return checker
    if not checker._is_clean:
        checker.reset()
    checker._decl_start_recs = 0
    checker._last_env = env
    checker._is_clean = False
    checker.arena.record_nodes = (not allow_warm) or checker.tracer.writes
    checker.recheck_on_error = not checker.arena.record_nodes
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
