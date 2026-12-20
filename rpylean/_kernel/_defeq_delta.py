"""
Lazy-delta, projection, Nat-binop, and closed-scalar reduction heuristics
mixin (`_DefEqDeltaMixin`) for `KernelChecker`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline

from rpylean._env._analyses import init_ctor_body
from rpylean._kernel._ll import (
    _LF_BYTEARRAY_OP,
    _LF_CLASSIFIED,
    _LF_CTOR_BODY,
    _LF_CTOR_BODY_KNOWN,
    _LF_DELTA,
    _LF_HINT_OVF,
    _LF_HINT_SHIFT,
    _LF_NAT_BINOP,
    _LF_NAT_SUCC,
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_PROJ,
    M_WHNF,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
)
from rpylean._scalar._vm import eval_closed_scalar
from rpylean.objects import (
    HINT_ABBREV,
    Const,
    Definition,
    FVar,
    Sort,
    nat_op_bigint,
    nat_op_id,
)

_LD_TRUE = 1
_LD_UNDEF = 0
_NAT_BINOP_DEPTH_LIMIT = 8


class _DefEqDeltaMixin(object):
    """Lazy-delta, projection, Nat-binop, and closed-scalar def-eq heuristics."""

    def _head_label(self, h):
        """A short label for a comparison histogram: the head constant's
        name, or the kind of the head."""
        arena = self.arena
        head = arena.head(h)
        const = arena.const_leaf(head)
        if const is not None:
            return const.name.str()
        kind = arena.kind(head)
        if kind == 0:
            e = arena.leaf(head)
            if isinstance(e, FVar):
                return "<fvar>"
            if isinstance(e, Sort):
                return "<sort>"
            return "<lit>"
        if kind == KIND_LAMBDA:
            return "<lambda>"
        if kind == KIND_FORALL:
            return "<pi>"
        if kind == KIND_PROJ:
            return "<proj " + arena.name_of(head).str() + ">"
        return "<let>"

    def _is_scalar_target(self, h):
        if h == self.h_true or h == self.h_false or h == self.h_nat_zero:
            return True
        return self.arena.litnat_leaf(h) is not None

    def _is_closed_compound(self, h):
        if is_leaf(h):
            return False
        return (
            not self.arena.has_fvar(h)
            and self.arena.loose_bvar_range(h) == 0
        )

    @always_inline
    def _eval_closed_scalar_cached(self, h):
        arena = self.arena
        ev = arena.memo(h, M_WHNF)
        if ev == 0:
            if arena.kind(h) == KIND_APPS:
                ev = self.try_reduce_nat_cheap(h)
            if ev == 0:
                ev = eval_closed_scalar(self, h)
            if ev != 0:
                arena.set_memo(h, M_WHNF, ev)
        return ev

    @dont_inline
    def _is_ctor_body_leaf(self, head, flags):
        """Whether ``head`` (already known `_LF_DELTA`) is a `Definition`
        with a `_CtorBody` (so unfolding it in full inside `_proj_lazy_eq`
        would materialize unused sibling/proof fields instead of letting
        `try_proj` extract only the projected field lazily). Caches the
        answer in `leaf_head_kind` bits 11..12 (`_LF_CTOR_BODY_KNOWN` /
        `_LF_CTOR_BODY`) so subsequent checks are a single bit test."""
        j = leaf_index(head)
        e = self.arena.leaves[j]
        is_cb = False
        if isinstance(e, Const):
            decl = self._leaf_decl(head, e)
            if decl is not None:
                kind = decl.kind
                if isinstance(kind, Definition):
                    dc = kind._cache
                    cb = dc.ctor_body if dc is not None else None
                    if cb is None:
                        cb = init_ctor_body(kind, self.env.store)
                    is_cb = cb.m >= 0
        self.arena.leaf_head_kind[j] = _u32(
            flags | _LF_CTOR_BODY_KNOWN | (_LF_CTOR_BODY if is_cb else 0),
        )
        return is_cb

    @dont_inline
    def _proj_lazy_eq_same_const(self, h1, h2, head1, depth):
        arena = self.arena
        n1 = arena.app_arity(h1)
        if n1 != arena.app_arity(h2):
            return False
        if not self._same_arity_args_eq(head1, head1, h1, h2, n1, True, depth):
            return False
        self._union(h1, h2)
        return True

    def _proj_lazy_eq(self, h1, h2, depth):
        """Bounded cheap definitional equality check for two projected
        structures (no full projection reduction, no unbounded recursion).
        Uses the shared step budget ``self._proj_rem`` across all recursive
        calls so wide Mathlib typeclass diamonds never branch exponentially."""
        arena = self.arena
        while True:
            if h1 == h2 or (self._eqv_count > 0 and self._find(h1) == self._find(h2)):
                return True
            h1 = self.whnf_core(h1, True)
            h2 = self.whnf_core(h2, True)
            if h1 == h2 or (self._eqv_count > 0 and self._find(h1) == self._find(h2)):
                return True
            head1 = arena.head(h1)
            head2 = arena.head(h2)
            if (depth > 0 and self._same_const(head1, head2)
                    and self._proj_lazy_eq_same_const(h1, h2, head1, depth)):
                return True
            if self._proj_rem <= 0:
                return False
            f1 = self._leaf_flags(head1)
            f2 = self._leaf_flags(head2)

            d1 = (f1 & _LF_DELTA) != 0
            d2 = (f2 & _LF_DELTA) != 0
            if d1:
                if (f1 & _LF_CTOR_BODY_KNOWN) != 0:
                    if (f1 & _LF_CTOR_BODY) != 0:
                        d1 = False
                elif self._is_ctor_body_leaf(head1, f1):
                    d1 = False
            if d2:
                if (f2 & _LF_CTOR_BODY_KNOWN) != 0:
                    if (f2 & _LF_CTOR_BODY) != 0:
                        d2 = False
                elif self._is_ctor_body_leaf(head2, f2):
                    d2 = False
            if not d1 and not d2:
                return False
            self._proj_rem -= 1
            if not d1:
                new2 = self.try_unfold_head(h2)
                if new2 == 0:
                    return False
                h2 = new2
            elif not d2:
                new1 = self.try_unfold_head(h1)
                if new1 == 0:
                    return False
                h1 = new1
            else:
                e1 = f1 >> _LF_HINT_SHIFT
                e2 = f2 >> _LF_HINT_SHIFT
                hint1 = (e1 - 2) if e1 < _LF_HINT_OVF else self._delta_hint_slow(head1)
                hint2 = (e2 - 2) if e2 < _LF_HINT_OVF else self._delta_hint_slow(head2)
                if (hint1 == HINT_ABBREV and hint2 != HINT_ABBREV) or hint1 > hint2:
                    new1 = self.try_unfold_head(h1)
                    if new1 == 0:
                        return False
                    h1 = new1
                elif (hint2 == HINT_ABBREV and hint1 != HINT_ABBREV) or hint2 > hint1:
                    new2 = self.try_unfold_head(h2)
                    if new2 == 0:
                        return False
                    h2 = new2
                else:
                    new1 = self.try_unfold_head(h1)
                    new2 = self.try_unfold_head(h2)
                    if new1 == 0 and new2 == 0:
                        return False
                    if new1 != 0:
                        h1 = new1
                    if new2 != 0:
                        h2 = new2

    def _def_eq_proj_lazy(self, h1, h2):
        """Compare two bare or applied projections of the same structure
        and field using a bounded cheap check on their underlying structures
        before forcing full projection reduction."""
        arena = self.arena
        k1 = arena.kind(h1)
        k2 = arena.kind(h2)
        if k1 == KIND_PROJ and k2 == KIND_PROJ:
            if arena.field_b(h1) == arena.field_b(h2):
                if self._failed_before(h1, h2):
                    return False
                saved_rem = self._proj_rem
                self._proj_rem = 8
                ok = self._proj_lazy_eq(
                    arena.field_a(h1), arena.field_a(h2), 3,
                )
                self._proj_rem = saved_rem
                if ok:
                    return True
                self._cache_failure(h1, h2)
            return False
        if (k1 == KIND_APP or k1 == KIND_APPS) and (k2 == KIND_APP or k2 == KIND_APPS):
            head1 = arena.head(h1)
            head2 = arena.head(h2)
            if (arena.kind(head1) == KIND_PROJ
                    and arena.kind(head2) == KIND_PROJ
                    and arena.field_b(head1) == arena.field_b(head2)):
                if self._failed_before(h1, h2) or self._failed_before(head1, head2):
                    return False
                m1 = arena._spine_top
                arena.unapp_push(h1)
                saved_rem = self._proj_rem
                try:
                    n1 = arena._spine_top - m1
                    m2 = arena._spine_top
                    arena.unapp_push(h2)
                    n2 = arena._spine_top - m2
                    if n1 != n2:
                        return False
                    self._proj_rem = 8
                    if not self._proj_lazy_eq(
                        arena.field_a(head1), arena.field_a(head2), 3,
                    ):
                        self._cache_failure(head1, head2)
                        return False
                    self._union(head1, head2)
                    j = n1 - 1
                    while j >= 0:
                        a1 = arena.spine_arg(m1 + j)
                        a2 = arena.spine_arg(m2 + j)
                        if a1 != a2 and not self._proj_lazy_eq(a1, a2, 2):
                            self._cache_failure(h1, h2)
                            return False
                        j -= 1
                    return True
                finally:
                    self._proj_rem = saved_rem
                    arena.unapp_pop(m1)
        return False

    @always_inline
    def _unfold_or_nat(self, h):
        """Try native Nat/ByteArray reduction before delta-unfolding."""
        arena = self.arena
        hk = arena.kind(h)
        if hk == KIND_APPS and (
                self._leaf_flags(arena.field_a(h)) & _LF_NAT_BINOP) != 0:
            reduced = self.try_reduce_nat(h)
            if reduced != 0:
                if reduced < 0:
                    return 0
                if not self.tracer.recording:
                    arena.set_memo(h, M_WHNF, reduced)
                return reduced
        if (hk == KIND_APP or hk == KIND_APPS) and (
                self._leaf_flags(arena.field_a(h)) & _LF_BYTEARRAY_OP) != 0:
            reduced = self.try_reduce_byte_array(h)
            if reduced != 0:
                if not self.tracer.recording:
                    arena.set_memo(h, M_WHNF, reduced)
                return reduced
        return self.try_unfold_head(h)

    @dont_inline
    def _cheap_nat_val(self, h, budget):
        """Reduce ``h`` to a `rbigint` Nat value within a small step budget
        (unfolding thin typeclass wrappers like `HAdd.hAdd`/`OfNat.ofNat`
        without invoking recursor reduction), or return `None`."""
        arena = self.arena
        while True:
            v = self._nat_value_cheap(h)
            if v is not None:
                return v
            if budget <= 0:
                return None
            if is_leaf(h):
                if self.tracer.recording or (self._leaf_flags(h) & _LF_DELTA) == 0:
                    return None
                u = self.try_unfold_head(h)
                if u == 0:
                    return None
                h = u
                budget -= 1
                continue
            kind = arena.kind(h)
            if kind == KIND_APP or kind == KIND_APPS:
                if kind == KIND_APPS and arena.info(h) == 2:
                    head = arena.field_a(h)
                    if (self._leaf_flags(head) & _LF_NAT_BINOP) != 0:
                        if budget < 2:
                            return None
                        off = arena.field_b(h)
                        v1 = self._cheap_nat_val(_s32(arena.app_args[off + 1]), budget - 2)
                        if v1 is None:
                            return None
                        v2 = self._cheap_nat_val(_s32(arena.app_args[off]), budget - 2)
                        if v2 is None:
                            return None
                        const = arena.leaves[leaf_index(head)]
                        assert isinstance(const, Const)
                        return nat_op_bigint(nat_op_id(const.name), v1, v2)
                if self.tracer.recording:
                    return None
                u = self.try_unfold_head(h)
                if u == 0:
                    head = arena.head(h)
                    if not is_leaf(head):
                        u = self._whnf_core_step(h, True)
                if u == 0:
                    return None
                h = u
                budget -= 1
                continue
            if kind == KIND_PROJ and not self.tracer.recording:
                u = self.try_proj(h, True)
                if u == 0:
                    return None
                h = u
                budget -= 1
                continue
            return None

    @dont_inline
    def _nat_binop_args_unequal(self, a1, a2, b1, b2):
        """Fast refutation of same-head closed Nat binop arguments when either
        pair reduces cheaply to distinct Nat literals (e.g. `(slowA + 1) + (1 + 0)`
        vs `slowA + (2 + 0)`), avoiding symbolic peeling of `slowA`."""
        if b1 != b2:
            v1 = self._cheap_nat_val(b1, 8)
            if v1 is not None:
                v2 = self._cheap_nat_val(b2, 8)
                if v2 is not None and not v1.eq(v2):
                    return True
        if a1 != a2:
            v1 = self._cheap_nat_val(a1, 8)
            if v1 is not None:
                v2 = self._cheap_nat_val(a2, 8)
                if v2 is not None and not v1.eq(v2):
                    return True
        return False

    @dont_inline
    def _same_nat_binop_eq(self, h1, h2):
        """Compare arguments of two closed same-head Nat binop applications,
        refuting cheaply unequal arguments before recursing and bounding
        nested symbolic peeling depth so `slowA + 1 =?= slowA` falls back to
        native/scalar evaluation instead of peeling one `+ 1` per frame."""
        if self._nat_binop_depth >= _NAT_BINOP_DEPTH_LIMIT:
            return False
        arena = self.arena
        if (arena.kind(h1) != KIND_APPS or arena.kind(h2) != KIND_APPS
                or arena.info(h1) != 2 or arena.info(h2) != 2):
            return False
        if not is_leaf(arena.field_a(h1)) or not is_leaf(arena.field_a(h2)):
            return False
        if self._failed_before(h1, h2):
            return False
        off1 = arena.field_b(h1)
        off2 = arena.field_b(h2)
        a1 = _s32(arena.app_args[off1 + 1])
        a2 = _s32(arena.app_args[off2 + 1])
        b1 = _s32(arena.app_args[off1])
        b2 = _s32(arena.app_args[off2])
        if self._nat_binop_args_unequal(a1, a2, b1, b2):
            self._cache_failure(h1, h2)
            return False
        self._nat_binop_depth += 1
        try:
            ok = (
                (a1 == a2 or self.def_eq(a1, a2))
                and (b1 == b2 or self.def_eq(b1, b2))
            )
        finally:
            self._nat_binop_depth -= 1
        if ok:
            return True
        self._cache_failure(h1, h2)
        return False

    @dont_inline
    def _try_lazy_delta_peel_nat(self, h1, h2):
        """Peel matching `LitNat` / `Nat.succ` layers inside `_try_lazy_delta`.
        Returns 1 if equal (`_LD_TRUE`), 2 if peeled (updating `_ld_h1`/`_ld_h2`),
        or 0 if unchanged."""
        arena = self.arena
        has_limits = self.has_limits
        peeled = False
        while True:
            lit1 = arena.litnat_leaf(h1)
            lit2 = arena.litnat_leaf(h2)
            if lit1 is not None and lit2 is not None:
                if lit1.val.eq(lit2.val):
                    return 1
                break
            pred1 = self._nat_succ_pred(h1)
            if pred1 == 0:
                break
            pred2 = self._nat_succ_pred(h2)
            if pred2 == 0:
                break
            if has_limits:
                self.tick_wall_time()
            h1 = pred1
            h2 = pred2
            peeled = True
        if not peeled:
            return 0
        h1 = self.whnf_core(h1, True)
        h2 = self.whnf_core(h2, True)
        if h1 == h2:
            return 1
        self._ld_h1 = h1
        self._ld_h2 = h2
        return 2

    @dont_inline
    def _try_lazy_delta_same_const(self, h1, h2, head1, f1):
        """Compare arguments of two applications sharing the same non-abbrev
        delta head inside `_try_lazy_delta`, returning True when equal."""
        arena = self.arena
        if ((f1 & _LF_NAT_BINOP) != 0
                and not self.tracer.recording
                and not arena.has_fvar(h1)
                and not arena.has_fvar(h2)):
            return self._same_nat_binop_eq(h1, h2)
        n1 = arena.app_arity(h1)
        if n1 != arena.app_arity(h2) or self._failed_before(h1, h2):
            return False
        if not self._same_arity_args_eq(head1, head1, h1, h2, n1, False, 0):
            self._cache_failure(h1, h2)
            return False
        return True

    @dont_inline
    def _try_lazy_delta_step_both(self, new1, new2):
        c1 = self.whnf_core(new1, True)
        c2 = self.whnf_core(new2, True)
        if c1 == c2 or self._def_eq_proj_lazy(c1, c2):
            return True
        h1 = self.whnf_core(c1)
        h2 = self.whnf_core(c2)
        self._ld_h1 = h1
        self._ld_h2 = h2
        return False

    @dont_inline
    def _try_lazy_delta_step_proj(self, new_h, other_h, is_rhs):
        c = self.whnf_core(new_h, True)
        if is_rhs:
            if self._def_eq_proj_lazy(other_h, c):
                return 0
        elif self._def_eq_proj_lazy(c, other_h):
            return 0
        return self.whnf_core(c)

    def _try_lazy_delta(self, h1, h2):
        arena = self.arena
        has_limits = self.has_limits
        for _ in range(self._LAZY_DELTA_MAX_ITER):
            if has_limits:
                self.tick_wall_time()
            if h1 == h2:
                return _LD_TRUE
            head1 = arena.head(h1)
            head2 = arena.head(h2)
            f1 = self._leaf_flags(head1)
            f2 = self._leaf_flags(head2)
            if (((f1 & _LF_NAT_SUCC) != 0 or (is_leaf(h1) and f1 == _LF_CLASSIFIED))
                    and ((f2 & _LF_NAT_SUCC) != 0 or (is_leaf(h2) and f2 == _LF_CLASSIFIED))):
                pr = self._try_lazy_delta_peel_nat(h1, h2)
                if pr == 1:
                    return _LD_TRUE
                if pr == 2:
                    h1 = self._ld_h1
                    h2 = self._ld_h2
                    head1 = arena.head(h1)
                    head2 = arena.head(h2)
                    f1 = self._leaf_flags(head1)
                    f2 = self._leaf_flags(head2)

            if (((f1 | f2) & _LF_NAT_BINOP) != 0
                    and not arena.has_fvar(h1) and not arena.has_fvar(h2)):
                if (f1 & _LF_NAT_BINOP) != 0 and arena.kind(h1) == KIND_APPS:
                    reduced = self.try_reduce_nat_cheap(h1)
                    if reduced != 0:
                        h1 = reduced
                        continue
                if (f2 & _LF_NAT_BINOP) != 0 and arena.kind(h2) == KIND_APPS:
                    reduced = self.try_reduce_nat_cheap(h2)
                    if reduced != 0:
                        h2 = reduced
                        continue

            if ((f1 | f2) & _LF_BYTEARRAY_OP) != 0:
                if (f1 & _LF_BYTEARRAY_OP) != 0:
                    reduced = self.try_reduce_byte_array(h1, True)
                    if reduced != 0:
                        h1 = reduced
                        continue
                if (f2 & _LF_BYTEARRAY_OP) != 0:
                    reduced = self.try_reduce_byte_array(h2, True)
                    if reduced != 0:
                        h2 = reduced
                        continue

            d1 = (f1 & _LF_DELTA) != 0
            d2 = (f2 & _LF_DELTA) != 0
            if not d1 and not d2:
                if ((f1 | f2) & _LF_BYTEARRAY_OP) != 0:
                    if (f1 & _LF_BYTEARRAY_OP) != 0:
                        reduced = self.try_reduce_byte_array(h1)
                        if reduced != 0:
                            h1 = reduced
                            continue
                    if (f2 & _LF_BYTEARRAY_OP) != 0:
                        reduced = self.try_reduce_byte_array(h2)
                        if reduced != 0:
                            h2 = reduced
                            continue
                self._ld_h1 = h1
                self._ld_h2 = h2
                return _LD_UNDEF

            side = 0
            new1 = 0
            new2 = 0
            check_proj = False
            if not d1:
                side = 2
                check_proj = True
            elif not d2:
                side = 1
                check_proj = True
            else:
                e1 = f1 >> _LF_HINT_SHIFT
                e2 = f2 >> _LF_HINT_SHIFT
                hint1 = (e1 - 2) if e1 < _LF_HINT_OVF else self._delta_hint_slow(head1)
                hint2 = (e2 - 2) if e2 < _LF_HINT_OVF else self._delta_hint_slow(head2)
                if hint1 == HINT_ABBREV and hint2 != HINT_ABBREV:
                    side = 1
                elif hint2 == HINT_ABBREV and hint1 != HINT_ABBREV:
                    side = 2
                else:
                    if (hint1 != HINT_ABBREV
                            and self._same_const(head1, head2)
                            and self._try_lazy_delta_same_const(h1, h2, head1, f1)):
                        return _LD_TRUE

                    # Unfold a regular non-Nat-binop definition before forcing native
                    # Nat reduction on the other side's potentially expensive args
                    # (e.g. `[slowA, 1].sum = slowA + (1 + 0)`).
                    nat1 = (f1 & _LF_NAT_BINOP) != 0
                    nat2 = (f2 & _LF_NAT_BINOP) != 0
                    if self._nat_binop_depth < _NAT_BINOP_DEPTH_LIMIT:
                        if nat2 and not nat1 and not arena.has_fvar(h2):
                            new1 = self._unfold_or_nat(h1)
                        elif nat1 and not nat2 and not arena.has_fvar(h1):
                            new2 = self._unfold_or_nat(h2)
                    if new1 == 0 and new2 == 0:
                        if hint1 > hint2:
                            side = 1
                        elif hint1 < hint2:
                            side = 2
                        else:
                            side = 3

            if side != 0:
                if side != 2:
                    new1 = self._unfold_or_nat(h1)
                if side >= 2:
                    new2 = self._unfold_or_nat(h2)
                if new1 == 0 and new2 == 0:
                    # If the preferred side refused to unfold (e.g. a capped
                    # `Nat.pow`/`Nat.shiftLeft`), still try the other delta side.
                    if side == 1 and d2:
                        new2 = self._unfold_or_nat(h2)
                    elif side == 2 and d1:
                        new1 = self._unfold_or_nat(h1)
                if new1 == 0 and new2 == 0:
                    self._ld_h1 = h1
                    self._ld_h2 = h2
                    return _LD_UNDEF
            if new1 != 0 and new2 != 0:
                if self._try_lazy_delta_step_both(new1, new2):
                    return _LD_TRUE
                h1 = self._ld_h1
                h2 = self._ld_h2
            elif new1 != 0:
                if check_proj and arena.kind(head2) == KIND_PROJ:
                    h1 = self._try_lazy_delta_step_proj(new1, h2, False)
                    if h1 == 0:
                        return _LD_TRUE
                else:
                    h1 = self.whnf_core(new1)
            else:
                if check_proj and arena.kind(head1) == KIND_PROJ:
                    h2 = self._try_lazy_delta_step_proj(new2, h1, True)
                    if h2 == 0:
                        return _LD_TRUE
                else:
                    h2 = self.whnf_core(new2)
        self._ld_h1 = h1
        self._ld_h2 = h2
        return _LD_UNDEF
