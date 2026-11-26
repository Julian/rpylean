"""
`Machine`: declaration checker assembly, warm-pool lifecycle, and value checking.
"""

from rpython.rlib.objectmodel import dont_inline, import_from_mixin
from rpython.rlib.rstack import stack_almost_full

from rpylean._analyses import (
    _PROP_MASK_DONE,
    _PROP_MASK_PLANS,
    init_prop_mask,
)
from rpylean._lookup import find_decl
from rpylean.exceptions import (
    LooseBoundVariable,
    DeepRecursion,
    NotAProp,
    NotASort,
    TypeMismatch,
)
from rpylean.objects import (
    NAT,
    NAT_ZERO,
    PROP,
    SAFETY_SAFE,
    STRING,
    App,
    BVar,
    Const,
    Constructor,
    Definition,
    FVar,
    ForAll,
    LEVEL_ZERO,
    Lambda,
    Quotient,
    Recursor,
    _BOOL_FALSE,
    _BOOL_TRUE,
    _NAT_SUCC_NAME,
    _next_cache_gen,
    is_nat_binop,
)

from rpylean._machine._defeq import _DefEqMixin, _install_def_eq_slow
from rpylean._machine._infer import _InferMixin
from rpylean._machine._infer_pat import (
    _InferPatMixin,
    _install_infer_lambda_expected,
)
from rpylean._machine._ll import (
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
from rpylean._machine._proj import _ProjMixin
from rpylean._machine._store import TermStore
from rpylean._machine._whnf import (
    _WhnfMixin,
    _install_nat_reducers,
    _install_unfold_fast,
)


class Machine(object):
    """
    A declaration checker over handles.

    Every step mirrors Lean's kernel: `whnf_core` is beta / zeta /
    projection / iota / quot only, `whnf` adds native Nat arithmetic
    and one delta layer per iteration, `def_eq` runs the same sequence
    of checks in the same order, and `infer` opens each binder with one
    canonical free variable per binder record.
    """

    _attrs_ = [
        'tc', 'store', '_rule_memo', '_fvars', '_top_fvars',
        '_open_memo', '_decl_start_recs',
        '_eqv_count', '_neq', '_failed',
        '_ld_h1', '_ld_h2', '_proj_rem',
        '_def_eq_hooked', '_stack_tick',
        'check_gen', '_last_env', '_is_clean', 'recheck_on_error',
        '_warm_max_index', '_warm_levels', '_warm_safe_cohort',
        '_can_perm', '_saw_nonperm',
        '_proj_field_cache', '_proj_fidxs', '_proj_fidx_top', '_proj_popped',
        'h_prop', 'h_true', 'h_false', 'h_nat', 'h_nat_zero', 'h_string',
    ]

    _LAZY_DELTA_MAX_ITER = 100000

    import_from_mixin(_WhnfMixin)
    import_from_mixin(_ProjMixin)
    import_from_mixin(_InferMixin)
    import_from_mixin(_InferPatMixin)
    import_from_mixin(_DefEqMixin)

    def __init__(self, tc):
        self.tc = tc
        self.store = TermStore(tc)
        #: (heavy open record, context chain and mode) -> its type there
        self._open_memo = PairMap(1 << 8)
        self._open_memo.limit = _MEMO_LIMIT
        self._decl_start_recs = 0
        #: (rec const leaf index, ctor leaf index) -> rule rhs handle
        self._rule_memo = IntMap(1 << 8, keep_cap=1 << 12)
        #: (const leaf index, depth, fidx chain) -> imported raw field handle
        self._proj_field_cache = IntMap(1 << 8, keep_cap=1 << 12)
        #: Re-entrant stack of pending projection field indices for `try_proj`.
        self._proj_fidxs = [0] * 32
        self._proj_fidx_top = 0
        self._proj_popped = 0
        #: (binder record, domain) -> the free-variable leaf opening it
        self._fvars = IntMap(1 << 8, keep_cap=1 << 13)
        #: (top-level telescope idx + 1, domain) -> canonical FVar leaf
        self._top_fvars = IntMap(1 << 8, keep_cap=1 << 12)
        #: number of union-find merges recorded in `store.memos[M_EQV]`/`leaf_eqv`
        self._eqv_count = 0
        #: pairs proven NOT def-eq (packed symmetric keys, 8 B/slot, capped at 32 MiB)
        self._neq = IntSet(1 << 10, limit=1 << 22)
        #: pairs whose same-head argument comparison failed (symmetric, 8 B/slot)
        self._failed = IntSet(1 << 8, limit=1 << 22)
        #: Out-slots for `_try_lazy_delta` and `_proj_lazy_eq` (zero-tuple return)
        self._ld_h1 = 0
        self._ld_h2 = 0
        self._proj_rem = 0
        self._def_eq_hooked = tc.def_eq_hooked
        self._stack_tick = 0
        #: Generation tag for `check=True` memos so warm cross-declaration
        #: caches re-verify reference ordering, safety, and universe params
        #: on every declaration while reusing pure whnf/infer/def_eq memos.
        self.check_gen = 1
        self._last_env = tc.env
        self._is_clean = True
        self.recheck_on_error = False
        self._warm_max_index = -1
        self._warm_levels = None
        self._warm_safe_cohort = False
        self._can_perm = False
        self._saw_nonperm = False
        self._forget()

    @dont_inline
    def _check_stack_slow(self, label):
        if stack_almost_full():
            raise DeepRecursion(label)

    def is_warm_ready(self):
        """Whether this machine is small enough to stay warm for another
        declaration without growing unboundedly."""
        store = self.store
        return (
            store.nrecs < _WARM_MAX_RECS
            and store.nleaves < _WARM_MAX_LEAVES
            and self._eqv_count < _WARM_MAX_EQV
            and self._neq.size < _WARM_MAX_NEQ
            and self._failed.size < _WARM_MAX_FAILED
            and self.check_gen < 0x70000000
        )

    def _forget(self):
        """Start over on everything the garbage collector looks after."""
        store = self.store
        self.h_prop = store.leaf_for(PROP)
        self.h_true = store.leaf_for(_BOOL_TRUE)
        self.h_false = store.leaf_for(_BOOL_FALSE)
        self.h_nat = store.leaf_for(NAT)
        self.h_nat_zero = store.leaf_for(NAT_ZERO)
        self.h_string = store.leaf_for(STRING)

    def _census(self):
        store = self.store
        tracer = self.tc.tracer
        if tracer.recording:
            tracer.census(
                store.nrecs, store.nleaves, store._inst_memo.count(),
                store._shift_memo.count(), store._bind_memo.count(),
                self._eqv_count, self._neq.size, self._failed.size,
            )

    def reset(self):
        """Empty the machine for another declaration, keeping its memory."""
        self.store.reset()
        self.store.record_nodes = True
        self._rule_memo.clear()
        self._proj_field_cache.clear()
        self._proj_fidx_top = 0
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
        self.store.free()
        self._rule_memo.free()
        self._proj_field_cache.free()
        self._fvars.free()
        self._top_fvars.free()
        self._neq.free()
        self._failed.free()
        self._open_memo.free()

    def _leaf_decl(self, head, const):
        j = leaf_index(head)
        decl = self.store.leaf_decl[j]
        if decl is not None:
            return decl
        decl = find_decl(self.tc.declarations, const.name)
        if decl is not None:
            self.store.leaf_decl[j] = decl
        return decl

    def _leaf_flags(self, h):
        if not is_leaf(h):
            return _LF_CLASSIFIED
        j = leaf_index(h)
        f = _s32(self.store.leaf_head_kind[j])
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
        if not is_leaf(head) or self.tc.decl is None:
            return 0
        tracer = self.tc.tracer
        if tracer.recording and tracer.writes:
            return 0
        j = leaf_index(head)
        m = self.store.leaf_prop_mask[j]
        if m != 0:
            return m
        return self._compute_prop_mask(head, j)

    @dont_inline
    def _compute_prop_mask(self, head, j):
        store = self.store
        # Store the done sentinel before walking `ty` so any re-entrant call
        # for the same head sees mask 0 and terminates soundly.
        store.leaf_prop_mask[j] = _PROP_MASK_DONE
        e = store.leaves[j]
        decl = None
        if isinstance(e, Const):
            decl = self._leaf_decl(head, e)
            if decl is None or len(e.levels) != len(decl.levels):
                return _PROP_MASK_DONE
            dm = decl._prop_mask
            if dm == 0:
                dm = init_prop_mask(decl, self.tc.declarations)
            if dm > 0:
                store.leaf_prop_mask[j] = dm
                return dm
            if dm <= -2:
                res = _PROP_MASK_PLANS.get((-dm) - 2).eval(
                    decl.levels, e.levels,
                )
                store.leaf_prop_mask[j] = res
                return res
        elif isinstance(e, FVar):
            if _s32(store.leaf_infer[j]) == 0:
                return _PROP_MASK_DONE
        else:
            return _PROP_MASK_DONE
        ty = self.infer(head, False)
        mask = 0
        fvars = []
        k = 0
        while k < 62:
            if store.kind(ty) != KIND_FORALL:
                nf = len(fvars)
                if nf > 0:
                    if store.loose_bvar_range(ty) > 0:
                        ty = store.instantiate_multi_rev(ty, fvars, nf, 0)
                    fvars = []
                ty = self.whnf(ty)
                if store.kind(ty) != KIND_FORALL:
                    break
            dom = store.field_a(ty)
            nf = len(fvars)
            if nf > 0 and store.loose_bvar_range(dom) > 0:
                dom = store.instantiate_multi_rev(dom, fvars, nf, 0)
            if store.sort_leaf(dom) is None:
                s = self.infer(dom, False)
                if s != self.h_prop and store.sort_leaf(s) is None:
                    s = self.whnf(s)
                if s == self.h_prop:
                    mask |= (1 << k)
            body = store.field_b(ty)
            if store.loose_bvar_range(body) == 0:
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
        store.leaf_prop_mask[j] = res
        if decl is not None and len(decl.levels) == 0:
            decl._prop_mask = res
        return res

    @dont_inline
    def _classify_const_leaf(self, h, j):
        const = self.store.leaves[j]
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
                if dk.kind == Quotient.KIND_LIFT and name.syntactic_eq(App._QUOT_LIFT):
                    flags |= _LF_QUOT_LIFT
                elif dk.kind == Quotient.KIND_CTOR and name.syntactic_eq(App._QUOT_MK):
                    flags |= _LF_QUOT_MK
            elif isinstance(dk, Definition):
                if (dk.get_delta_reduce_target() is not None
                        and len(const.levels) == len(decl.levels)):
                    flags |= _LF_DELTA
                    henc = dk.hint + 2
                    if henc < 0 or henc >= _LF_HINT_OVF:
                        henc = _LF_HINT_OVF
                    flags |= (henc << _LF_HINT_SHIFT)
            self.store.leaf_head_kind[j] = _u32(flags)
        return flags

    @dont_inline
    def _delta_hint_slow(self, head):
        decl = self.store.leaf_decl[leaf_index(head)]
        assert decl is not None
        dk = decl.kind
        assert isinstance(dk, Definition)
        return dk.hint

    def export(self, h):
        return self.store.export_term(h)

    # ---- checking --------------------------------------------------------

    def _check_value_joint_ast(self, type, value, prop):
        """Jointly check a leading `ForAll` / `Lambda` telescope directly
        on the raw AST: imports binder domains, codomain, and proof body with
        canonical `_top_fvar` handles substituted inline (eliminating both
        throwaway `BVar`-bearing records and `instantiate_multi_rev`).

        Returns True when accepted, False to fall back to the general path for
        diagnostics (top-level NotASort / NotAProp / TypeMismatch)."""
        store = self.store
        levels = []
        fvars = []
        tcur = type
        vcur = value
        try:
            while isinstance(tcur, ForAll) and isinstance(vcur, Lambda):
                t_dom_ast = tcur.type
                v_dom_ast = vcur.type
                nf = len(fvars)
                if t_dom_ast is v_dom_ast:
                    if nf == 0 or t_dom_ast.loose_bvar_range() == 0:
                        dom = store.import_term(t_dom_ast)
                    elif t_dom_ast.__class__ is BVar:
                        assert isinstance(t_dom_ast, BVar)
                        bid = t_dom_ast.id
                        dom = (
                            fvars[nf - 1 - bid]
                            if bid < nf
                            else store.bvar(bid - nf)
                        )
                    else:
                        dom = store.import_term_fvars(
                            t_dom_ast, fvars, nf, _next_cache_gen(),
                        )
                        if store._fvar_base_gen != 0:
                            store.clear_fvar_gens()
                else:
                    if nf == 0:
                        dom = store.import_term(t_dom_ast)
                        vdom = store.import_term(v_dom_ast)
                    else:
                        fg = _next_cache_gen()
                        dom = store.import_term_fvars(t_dom_ast, fvars, nf, fg)
                        vdom = store.import_term_fvars(v_dom_ast, fvars, nf, fg)
                        if store._fvar_base_gen != 0:
                            store.clear_fvar_gens()
                    if vdom != dom:
                        break
                levels.append(self._ensure_sort(dom, True))
                tnxt = tcur.body
                vnxt = vcur.body
                if (tnxt.loose_bvar_range() == 0
                        and vnxt.loose_bvar_range() == 0):
                    if nf > 0:
                        fvars = []
                else:
                    fvars.append(self._top_fvar(nf, vcur, dom))
                tcur = tnxt
                vcur = vnxt
            if len(levels) == 0:
                return False
            nf = len(fvars)
            fgen = 0
            if nf > 0 and (
                    tcur.loose_bvar_range() > 0 or vcur.loose_bvar_range() > 0):
                fgen = _next_cache_gen()
            if nf > 0 and tcur.loose_bvar_range() > 0:
                tcur_h = store.import_term_fvars(tcur, fvars, nf, fgen)
                if store._cow_mode:
                    if store._fvar_base_gen != 0 or store._fvar_gens_len > 0:
                        store.clear_fvar_gens()
                    fgen = _next_cache_gen()
            else:
                tcur_h = store.import_term(tcur)
            t_ty = self.infer(tcur_h, True)
            t_sort = store.sort_leaf(self.whnf(t_ty))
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
                vcur_h = store.import_term_fvars(vcur, fvars, nf, fgen)
            else:
                vcur_h = store.import_term(vcur)
        finally:
            if store._fvar_base_gen != 0 or store._fvar_gens_len > 0:
                store.clear_fvar_gens()
        val_ty = self.infer_expected(vcur_h, tcur_h)
        return self.def_eq(tcur_h, val_ty)

    def check_value(self, type, value, prop):
        """
        Check a definition-like declaration: ``type`` must be a sort (a
        proposition when ``prop``, for a theorem) and ``value`` must
        have that type. Returns ``None`` when accepted, a `CheckError`
        when rejected.
        """
        store = self.store
        tc = self.tc
        if value.loose_bvar_range() > 0:
            raise LooseBoundVariable(value.loose_bvar_range() - 1)
        if (not self._def_eq_hooked
                and isinstance(type, ForAll)
                and isinstance(value, Lambda)
                and type.loose_bvar_range() == 0
                and not type.has_fvar()
                and not value.has_fvar()
                and store.nrecs - self._decl_start_recs < _OPEN_RECORDS):
            if self._check_value_joint_ast(type, value, prop):
                return None
        ty = store.import_term(type)
        val = store.import_term(value)
        ty_ty = self.infer(ty, True)
        ty_ty_whnf = self.whnf(ty_ty)
        sort = store.sort_leaf(ty_ty_whnf)
        if sort is None:
            return NotASort(
                tc.declarations, type, inferred_type=self.export(ty_ty), name=None,
            )
        if prop and not sort.level.eq(LEVEL_ZERO):
            return NotAProp(
                tc.declarations, type, inferred_sort=sort, name=None,
            )
        val_ty = self.infer_expected(val, ty)
        if tc.tracer.recording:
            tc.tracer.phase("infer value")
        ok = self.def_eq(ty, val_ty)
        if tc.tracer.recording:
            tc.tracer.phase("def_eq type")
        if not ok:
            return TypeMismatch(
                tc.declarations, value, type, inferred_type=self.export(val_ty),
            )
        return None


_install_infer_lambda_expected(Machine)
_install_def_eq_slow(Machine)
_install_nat_reducers(Machine)
_install_unfold_fast(Machine)


class _Spare(object):
    """The machine of the last declaration checked, emptied."""

    def __init__(self):
        self.machine = None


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


def _init_warm_cohort(machine, tc, allow_warm):
    decl = tc.decl
    if (allow_warm
            and decl is not None
            and decl.index >= 0
            and decl.group < 0
            and decl.safety == SAFETY_SAFE
            and not tc.def_eq_hooked):
        machine._warm_max_index = decl.index
        machine._warm_levels = decl.levels
        machine._warm_safe_cohort = True
        machine._can_perm = True
    else:
        machine._warm_max_index = (
            decl.index if (decl is not None and decl.index >= 0) else -1
        )
        machine._warm_levels = None
        machine._warm_safe_cohort = False
        machine._can_perm = False
    machine._saw_nonperm = False


def acquire(tc, allow_warm=False):
    """A machine for ``tc``'s declaration: the spare one, if there is one.

    When ``allow_warm`` is true and the spare machine belongs to the same
    `Environment`, is below its warm-cache caps, and declarations arrive in
    monotonic index order with ``group < 0``, it is reused without resetting.
    Safe consecutive declarations with compatible `decl.levels` share
    `check_gen` so verified subterms skip redundant re-checking; incompatible
    cohorts bump `check_gen` while preserving `_CHECKED_PERM` entries for
    closed, zero-level-param, safe subterms.
    """
    machine = _SPARE.machine
    if machine is None:
        machine = Machine(tc)
        machine._last_env = tc.env
        machine._is_clean = False
        machine.store.record_nodes = (not allow_warm) or tc.tracer.writes
        machine.recheck_on_error = not machine.store.record_nodes
        _init_warm_cohort(machine, tc, allow_warm)
        return machine
    _SPARE.machine = None
    machine.tc = tc
    machine._def_eq_hooked = tc.def_eq_hooked
    want_cow = tc.env.cow_mode
    if machine.store._cow_mode != want_cow:
        if not machine._is_clean:
            machine.reset()
        if want_cow:
            machine.store._enable_cow_mode()
        else:
            machine.store._cow_mode = False
    decl = tc.decl
    if (allow_warm
            and decl is not None
            and decl.index >= machine._warm_max_index
            and decl.group < 0
            and machine._last_env is tc.env
            and not machine._is_clean
            and (machine.store.record_nodes or not tc.tracer.writes)
            and machine.is_warm_ready()):
        safe_cur = (decl.safety == SAFETY_SAFE and not tc.def_eq_hooked)
        if (safe_cur
                and machine._warm_safe_cohort
                and _levels_subset(machine._warm_levels, decl.levels)):
            machine._warm_levels = decl.levels
        else:
            machine.check_gen += 1
            machine._warm_safe_cohort = safe_cur
            machine._warm_levels = decl.levels if safe_cur else None
        machine._warm_max_index = decl.index
        machine._can_perm = safe_cur
        machine._saw_nonperm = False
        machine._open_memo.clear()
        machine._decl_start_recs = machine.store.nrecs
        machine.store.record_nodes = tc.tracer.writes
        machine.recheck_on_error = True
        return machine
    if not machine._is_clean or machine._last_env is not tc.env:
        machine.reset()
    machine._decl_start_recs = 0
    machine._last_env = tc.env
    machine._is_clean = False
    machine.store.record_nodes = (not allow_warm) or tc.tracer.writes
    machine.recheck_on_error = not machine.store.record_nodes
    _init_warm_cohort(machine, tc, allow_warm)
    return machine


def release(machine, failed=False, keep_warm=False):
    """Hand back a machine whose declaration has been checked."""
    machine._census()
    machine.tc = None
    if _SPARE.machine is None:
        if failed or not keep_warm or not machine.is_warm_ready():
            machine.reset()
            machine._last_env = None
        _SPARE.machine = machine
    else:
        machine.free()


def reset_spare():
    """Reset the cached spare machine, if any."""
    machine = _SPARE.machine
    if machine is not None:
        machine.reset()
        machine._last_env = None
