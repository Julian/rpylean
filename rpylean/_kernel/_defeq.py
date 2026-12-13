"""
Definitional equality, union-find, lazy delta/projection, eta, and unit
equality mixin and factory for `KernelChecker`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline, try_inline

from rpylean._env._analyses import init_ctor_body
from rpylean._env._lookup import constructor_decls
from rpylean._scalar._vm import eval_closed_scalar
from rpylean.objects import (
    HINT_ABBREV,
    Const,
    Constructor,
    Definition,
    FVar,
    Inductive,
    LitNat,
    LitStr,
    Sort,
    nat_op_bigint,
    nat_op_id,
)

from rpylean._kernel._ll import (
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_PROJ,
    M_WHNF,
    _LF_BOOL_ARG0,
    _LF_CLASSIFIED,
    _LF_CTOR,
    _LF_CTOR_BODY,
    _LF_CTOR_BODY_KNOWN,
    _LF_DELTA,
    _LF_HINT_OVF,
    _LF_HINT_SHIFT,
    _LF_ITE,
    _LF_NAT_BINOP,
    _LF_NAT_SUCC,
    _LF_SHORT_BOOL,
    _grow_u32,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
)


_OFFSET_UNDEF = 0
_OFFSET_TRUE = 1
_OFFSET_FALSE = 2
_LD_TRUE = 1
_LD_UNDEF = 0
_NAT_BINOP_DEPTH_LIMIT = 8


class _DefEqMixin(object):
    """Union-find, definitional equality, lazy delta/proj, eta, and unit."""

    # ---- definitional equality --------------------------------------------

    def _find(self, h):
        if self._eqv_count == 0:
            return h
        arena = self.arena
        parent = arena.eqv_get(h)
        if parent == 0:
            return h
        root = parent
        while True:
            p = arena.eqv_get(root)
            if p == 0:
                break
            root = p
        if parent != root:
            cur = h
            while cur != root:
                nxt = arena.eqv_get(cur)
                arena.eqv_set(cur, root)
                cur = nxt
        return root

    def _union(self, h1, h2):
        r1 = self._find(h1)
        r2 = self._find(h2)
        if r1 != r2:
            self.arena.eqv_set(r1, r2)
            self._eqv_count += 1

    @staticmethod
    @always_inline
    def _pair_key(h1, h2):
        if (h1 | h2) >= (1 << 31):
            return 0
        return (h1 << 31) | h2

    @staticmethod
    @always_inline
    def _sym_pair_key(h1, h2):
        if (h1 | h2) >= (1 << 31):
            return 0
        return ((h1 << 31) | h2) if h1 < h2 else ((h2 << 31) | h1)

    @try_inline
    def def_eq(self, h1, h2):
        """Whether ``h1`` and ``h2`` are definitionally equal."""
        if h1 == h2 and not self.def_eq_hooked:
            return True
        return self._def_eq_slow(h1, h2)

    def _traced_result(self, result):
        tracer = self.tracer
        if tracer.writes:
            return tracer.result(result)
        return tracer.counted_result(result)

    def _spine_cheap_eq(self, h1, h2):
        arena = self.arena
        k1 = arena.kind(h1)
        if k1 == KIND_APP:
            a1 = arena.field_b(h1)
            a2 = arena.field_b(h2)
            if a1 != a2 and self._find(a1) != self._find(a2):
                return False
            f1 = arena.field_a(h1)
            f2 = arena.field_a(h2)
            return f1 == f2 or self._find(f1) == self._find(f2)
        n1 = arena.info(h1)
        if arena.info(h2) != n1:
            return False
        off1 = arena.field_b(h1)
        off2 = arena.field_b(h2)
        app_args = arena.app_args
        i = 0
        while i < n1:
            a1 = _s32(app_args[off1 + i])
            a2 = _s32(app_args[off2 + i])
            if a1 != a2 and self._find(a1) != self._find(a2):
                return False
            i += 1
        f1 = arena.field_a(h1)
        f2 = arena.field_a(h2)
        return f1 == f2 or self._find(f1) == self._find(f2)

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

    def _def_eq_uncached(self, h1, h2):
        tracer = self.tracer
        # Closed-term call-by-need fast path: when comparing a closed
        # compound term against a Bool or Nat scalar (e.g. `decide +kernel`
        # or `beta-ladder`), evaluate it in the meta-traced abstract machine
        # before eager substitution touches it.
        if not tracer.recording:
            if (self._is_scalar_target(h2) and self._is_closed_compound(h1)
                    and self._nat_succ_pred(h1) == 0):
                ev = self._eval_closed_scalar_cached(h1)
                if ev != 0:
                    if ev == h2:
                        return True
                    h1 = ev
            elif (self._is_scalar_target(h1) and self._is_closed_compound(h2)
                    and self._nat_succ_pred(h2) == 0):
                ev = self._eval_closed_scalar_cached(h2)
                if ev != 0:
                    if ev == h1:
                        return True
                    h2 = ev
        h1 = self.whnf_core(h1, True)
        h2 = self.whnf_core(h2, True)
        if h1 == h2:
            return True

        # Proof irrelevance, before any unfolding.
        t1 = self.infer(h1, False)
        s1 = self.infer(t1, False)
        if s1 != self.h_prop:
            s1 = self.whnf(s1)
        if s1 == self.h_prop:
            t2 = self.infer(h2, False)
            s2 = self.infer(t2, False)
            if s2 != self.h_prop:
                s2 = self.whnf(s2)
            if s2 == self.h_prop:
                if self.def_eq(t1, t2):
                    if tracer.recording:
                        tracer.pi_hit()
                    return True

        offset = self._def_eq_offset(h1, h2)
        if offset == _OFFSET_TRUE:
            return True
        if offset == _OFFSET_FALSE:
            return False

        if h2 == self.h_true:
            h1 = self.whnf(h1)
            if h1 == self.h_true:
                return True
        elif h1 == self.h_true:
            h2 = self.whnf(h2)
            if h2 == self.h_true:
                return True

        status = self._try_lazy_delta(h1, h2)
        if status == _LD_TRUE:
            return True
        h1 = self._ld_h1
        h2 = self._ld_h2
        if h1 == h2:
            return True
        # Before evaluating projected structures in full, try matching two
        # projections (bare or applied) of the same struct/field lazily.
        if self._def_eq_proj_lazy(h1, h2):
            return True
        # Now with projections evaluated in full: if that changes either
        # side, start the comparison over on the new forms.
        n1 = self.whnf_core(h1)
        n2 = self.whnf_core(h2)
        if n1 != h1 or n2 != h2:
            return self.def_eq(n1, n2)
        return self._def_eq_core(h1, h2)

    @dont_inline
    def _is_ctor_body_leaf(self, head, flags):
        """Whether ``head`` (already known `_LF_DELTA`) is a `Definition`
        with a `_CtorBody` (so unfolding it in full inside `_proj_lazy_eq`
        would materialize unused sibling/proof fields instead of letting
        `try_proj` extract only the projected field lazily). Caches the
        answer in `leaf_head_kind` bits 14..15 so subsequent checks are a
        single bit test."""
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
        m1 = arena._spine_top
        arena.unapp_push(h1)
        try:
            n1 = arena._spine_top - m1
            m2 = arena._spine_top
            arena.unapp_push(h2)
            n2 = arena._spine_top - m2
            if n1 != n2:
                return False
            pmask = -1
            j = n1 - 1
            k = 0
            while j >= 0:
                a1 = arena.spine_arg(m1 + j)
                a2 = arena.spine_arg(m2 + j)
                if a1 != a2:
                    if pmask == -1:
                        pmask = self._prop_mask_for(head1)
                    if k < 62 and (pmask & (1 << k)) != 0:
                        j -= 1
                        k += 1
                        continue
                    if not self._proj_lazy_eq(a1, a2, depth - 1):
                        return False
                j -= 1
                k += 1
            self._union(h1, h2)
            return True
        finally:
            arena.unapp_pop(m1)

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
            if depth > 0 and self._same_const(head1, head2):
                if self._proj_lazy_eq_same_const(h1, h2, head1, depth):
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
                        if a1 != a2:
                            if not self._proj_lazy_eq(a1, a2, 2):
                                self._cache_failure(h1, h2)
                                return False
                        j -= 1
                    return True
                finally:
                    self._proj_rem = saved_rem
                    arena.unapp_pop(m1)
        return False

    def _def_eq_offset(self, h1, h2):
        arena = self.arena
        has_limits = self.has_limits
        while True:
            lit1 = arena.litnat_leaf(h1)
            lit2 = arena.litnat_leaf(h2)
            if lit1 is not None and lit2 is not None:
                if lit1.val.eq(lit2.val):
                    return _OFFSET_TRUE
                return _OFFSET_FALSE
            z1 = self._is_nat_zero(h1)
            z2 = self._is_nat_zero(h2)
            if z1 and z2:
                return _OFFSET_TRUE
            pred1 = self._nat_succ_pred(h1)
            if pred1 == 0:
                if z1 and self._nat_succ_pred(h2) != 0:
                    return _OFFSET_FALSE
                return _OFFSET_UNDEF
            pred2 = self._nat_succ_pred(h2)
            if pred2 == 0:
                if z2:
                    return _OFFSET_FALSE
                return _OFFSET_UNDEF
            if has_limits:
                self.tick_wall_time()
            h1 = pred1
            h2 = pred2

    @always_inline
    def _unfold_or_nat(self, h):
        """Try native Nat arithmetic before delta-unfolding a closed Nat op."""
        arena = self.arena
        if arena.kind(h) == KIND_APPS and not arena.has_fvar(h):
            reduced = self.try_reduce_nat(h)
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
    def _is_closed_ite(self, h):
        """Whether ``h`` is a fully-applied `ite`/`dite` whose `Decidable`
        instance argument is closed (no free variables), so unfolding it
        can take a branch without reducing an open condition."""
        arena = self.arena
        if arena.kind(h) != KIND_APPS:
            return False
        mark = arena._spine_top
        arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            if n < 5:
                return False
            inst_idx = n - 3
            assert inst_idx >= 0
            return not arena.has_fvar(arena.spine_arg(mark + inst_idx))
        finally:
            arena.unapp_pop(mark)

    @dont_inline
    def _bool_arg0_reducible(self, h):
        """Whether the first argument of a 2-arg boolean op ``op a b``
        is a concrete Bool constructor or a reducible boolean combinator."""
        arena = self.arena
        arg0 = _s32(arena.app_args[arena.field_b(h) + 1])
        if arg0 == self.h_true or arg0 == self.h_false:
            return True
        return (self._leaf_flags(arena.head(arg0)) & _LF_BOOL_ARG0) != 0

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
        # Short-circuit `Bool.and`/`Bool.or` when the first argument
        # is already a concrete Bool or boolean combinator, instead of
        # comparing potentially expensive discarded second arguments.
        if ((f1 & _LF_SHORT_BOOL) != 0
                and arena.kind(h1) == KIND_APPS
                and arena.kind(h2) == KIND_APPS
                and arena.info(h1) == 2
                and arena.info(h2) == 2
                and (self._bool_arg0_reducible(h1)
                     or self._bool_arg0_reducible(h2))):
            return False
        if ((f1 & _LF_NAT_BINOP) != 0
                and not self.tracer.recording
                and not arena.has_fvar(h1)
                and not arena.has_fvar(h2)):
            return self._same_nat_binop_eq(h1, h2)
        m1 = arena._spine_top
        arena.unapp_push(h1)
        try:
            n1 = arena._spine_top - m1
            m2 = arena._spine_top
            arena.unapp_push(h2)
            n2 = arena._spine_top - m2
            if n1 != n2 or self._failed_before(h1, h2):
                return False
            pmask = -1
            j = n1 - 1
            k = 0
            while j >= 0:
                a1 = arena.spine_arg(m1 + j)
                a2 = arena.spine_arg(m2 + j)
                if a1 != a2:
                    if pmask == -1:
                        pmask = self._prop_mask_for(head1)
                    if k < 62 and (pmask & (1 << k)) != 0:
                        j -= 1
                        k += 1
                        continue
                    if not self.def_eq(a1, a2):
                        self._cache_failure(h1, h2)
                        return False
                elif self.def_eq_hooked:
                    if not self.def_eq(a1, a2):
                        self._cache_failure(h1, h2)
                        return False
                j -= 1
                k += 1
            return True
        finally:
            arena.unapp_pop(m1)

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

            if ((f1 | f2) & _LF_NAT_BINOP) != 0:
                if not arena.has_fvar(h1) and not arena.has_fvar(h2):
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

            d1 = (f1 & _LF_DELTA) != 0
            d2 = (f2 & _LF_DELTA) != 0
            if not d1 and not d2:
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
                    # Unfold a closed-condition `ite`/`dite` before an unrelated
                    # regular definition so taking a branch (e.g.
                    # `if true = true then big else other = big`) resolves without
                    # evaluating the taken branch.
                    ite1 = (f1 & _LF_ITE) != 0 and self._is_closed_ite(h1)
                    ite2 = (f2 & _LF_ITE) != 0 and self._is_closed_ite(h2)
                    if ite1 and not ite2:
                        new1 = self.try_unfold_head(h1)
                    elif ite2 and not ite1:
                        new2 = self.try_unfold_head(h2)
                    if new1 == 0 and new2 == 0:
                        if hint1 != HINT_ABBREV and self._same_const(head1, head2):
                            if self._try_lazy_delta_same_const(h1, h2, head1, f1):
                                return _LD_TRUE

                        # Unfold a regular non-Nat-binop definition before forcing native
                        # Nat reduction on the other side's potentially expensive args
                        # (e.g. `[slowA, 1].sum = slowA + (1 + 0)`).
                        nat1 = (f1 & _LF_NAT_BINOP) != 0
                        nat2 = (f2 & _LF_NAT_BINOP) != 0
                        if self._nat_binop_depth < _NAT_BINOP_DEPTH_LIMIT:
                            if nat2 and not nat1:
                                new1 = self.try_unfold_head(h1)
                            elif nat1 and not nat2:
                                new2 = self.try_unfold_head(h2)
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

    @always_inline
    def _same_const(self, head1, head2):
        """Whether two constant heads name the same declaration at
        universes that are equal, if not identical, level expressions."""
        if head1 == head2:
            return True
        c1 = self.arena.const_leaf(head1)
        c2 = self.arena.const_leaf(head2)
        if c1 is None or c2 is None:
            return False
        return c1.name.syntactic_eq(c2.name) and c1.def_eq(c2)

    def _failed_before(self, h1, h2):
        if self._failed.size == 0:
            return False
        key = self._sym_pair_key(h1, h2)
        return key != 0 and self._failed.contains(key)

    def _cache_failure(self, h1, h2):
        key = self._sym_pair_key(h1, h2)
        if key != 0:
            self._failed.add(key)

    def _def_eq_core(self, h1, h2):
        arena = self.arena
        kind1 = arena.kind(h1)
        kind2 = arena.kind(h2)
        if kind1 == 0 and kind2 == 0:
            e1 = arena.leaf(h1)
            e2 = arena.leaf(h2)
            cls1 = e1.__class__
            if cls1 is e2.__class__:
                if cls1 is LitNat or cls1 is LitStr:
                    # Distinct canonical literal leaves are unequal.
                    return False
                if cls1 is Sort:
                    assert isinstance(e1, Sort)
                    assert isinstance(e2, Sort)
                    return e1.level.eq(e2.level)
                if cls1 is Const:
                    assert isinstance(e1, Const)
                    assert isinstance(e2, Const)
                    if e1.name.syntactic_eq(e2.name) and e1.def_eq(e2):
                        return True
                # Free variables are canonical by identity: unequal.
        elif (kind1 == KIND_APP or kind1 == KIND_APPS) and (kind2 == KIND_APP or kind2 == KIND_APPS):
            if self._def_eq_app(h1, h2, kind1, kind2):
                return True
        elif kind1 == kind2:
            if kind1 == KIND_LAMBDA or kind1 == KIND_FORALL:
                return self._def_eq_binders(h1, h2)
            elif kind1 == KIND_PROJ:
                if (arena.field_b(h1) == arena.field_b(h2)
                        and self.def_eq(arena.field_a(h1), arena.field_a(h2))):
                    return True

        eta2 = self.try_eta_expand(h1, h2)
        if eta2 != 0:
            return self.def_eq(h1, eta2)
        eta1 = self.try_eta_expand(h2, h1)
        if eta1 != 0:
            return self.def_eq(eta1, h2)

        if self.try_struct_eta(h1, h2):
            return True
        if self.try_struct_eta(h2, h1):
            return True

        if self.def_eq_unit(h1, h2):
            return True

        lit1 = arena.litnat_leaf(h1)
        if lit1 is not None:
            return self.def_eq(
                arena.import_expr(lit1.one_step_constructor()), h2,
            )
        lit2 = arena.litnat_leaf(h2)
        if lit2 is not None:
            return self.def_eq(
                h1, arena.import_expr(lit2.one_step_constructor()),
            )
        if is_leaf(h1):
            s1 = arena.leaf(h1)
            if isinstance(s1, LitStr):
                return self.def_eq(
                    arena.import_expr(s1.build_str_expr()), h2,
                )
        if is_leaf(h2):
            s2 = arena.leaf(h2)
            if isinstance(s2, LitStr):
                return self.def_eq(
                    h1, arena.import_expr(s2.build_str_expr()),
                )
        return False

    def _def_eq_app(self, h1, h2, kind1, kind2):
        arena = self.arena
        if kind1 == KIND_APP and kind2 == KIND_APP:
            fn1 = arena.field_a(h1)
            fn2 = arena.field_a(h2)
            if not self.def_eq(fn1, fn2):
                return False
            a1 = arena.field_b(h1)
            a2 = arena.field_b(h2)
            if a1 != a2:
                pmask = self._prop_mask_for(fn1)
                if pmask == 0 and is_leaf(fn2):
                    pmask = self._prop_mask_for(fn2)
                if (pmask & 1) != 0:
                    return True
                return self.def_eq(a1, a2)
            if self.def_eq_hooked:
                return self.def_eq(a1, a2)
            return True
        n1 = 1 if kind1 == KIND_APP else arena.info(h1)
        n2 = 1 if kind2 == KIND_APP else arena.info(h2)
        if n1 == n2:
            head1 = arena.field_a(h1)
            head2 = arena.field_a(h2)
            if not self.def_eq(head1, head2):
                return False
            off1 = arena.field_b(h1)
            off2 = arena.field_b(h2)
            pmask = -1
            j = n1 - 1
            k = 0
            while j >= 0:
                a1 = _s32(arena.app_args[off1 + j])
                a2 = _s32(arena.app_args[off2 + j])
                if a1 != a2:
                    if pmask == -1:
                        pmask = self._prop_mask_for(head1)
                        if pmask == 0 and is_leaf(head2):
                            pmask = self._prop_mask_for(head2)
                    if k < 62 and (pmask & (1 << k)) != 0:
                        j -= 1
                        k += 1
                        continue
                    if not self.def_eq(a1, a2):
                        return False
                elif self.def_eq_hooked:
                    if not self.def_eq(a1, a2):
                        return False
                j -= 1
                k += 1
            return True
        m = n1 if n1 < n2 else n2
        if n1 > m:
            p1 = arena.cons_apps_buf(
                arena.field_a(h1), arena.app_args, arena.field_b(h1) + m, n1 - m,
            )
            p2 = arena.field_a(h2)
        else:
            p1 = arena.field_a(h1)
            p2 = arena.cons_apps_buf(
                arena.field_a(h2), arena.app_args, arena.field_b(h2) + m, n2 - m,
            )
        if not self.def_eq(p1, p2):
            return False
        j = m - 1
        while j >= 0:
            a1 = arena.field_b(h1) if kind1 == KIND_APP else _s32(arena.app_args[arena.field_b(h1) + j])
            a2 = arena.field_b(h2) if kind2 == KIND_APP else _s32(arena.app_args[arena.field_b(h2) + j])
            if a1 != a2 or self.def_eq_hooked:
                if not self.def_eq(a1, a2):
                    return False
            j -= 1
        return True

    def _def_eq_binders(self, h1, h2):
        arena = self.arena
        kind = arena.kind(h1)
        b1 = arena.field_b(h1)
        b2 = arena.field_b(h2)
        if arena.kind(b1) != kind or arena.kind(b2) != kind:
            if not self.def_eq(arena.field_a(h1), arena.field_a(h2)):
                return False
            if b1 == b2 and not self.def_eq_hooked:
                return True
            if arena.loose_bvar_range(b1) == 0 and arena.loose_bvar_range(b2) == 0:
                return self.def_eq(b1, b2)
            fvar = self._open_fvar(h1, arena.field_a(h1))
            res = self.def_eq(
                arena.instantiate(b1, fvar, 0),
                arena.instantiate(b2, fvar, 0),
            )
            self._close_fvar(fvar)
            return res
        fvars = []
        while arena.kind(h1) == kind and arena.kind(h2) == kind:
            if h1 == h2 and not self.def_eq_hooked:
                if len(fvars) > 0:
                    self._close_fvars(fvars)
                return True
            d1 = arena.field_a(h1)
            d2 = arena.field_a(h2)
            same_d = (d1 == d2)
            nf = len(fvars)
            if nf > 0:
                if arena.loose_bvar_range(d1) > 0:
                    if is_leaf(d1):
                        bid = (_s32(arena.leaf_meta[leaf_index(d1)]) >> 1) - 1
                        d1 = fvars[nf - 1 - bid] if bid < nf else arena.bvar(bid - nf)
                    else:
                        d1 = arena.instantiate_multi_rev(d1, fvars, nf, 0)
                if same_d:
                    d2 = d1
                elif arena.loose_bvar_range(d2) > 0:
                    if is_leaf(d2):
                        bid = (_s32(arena.leaf_meta[leaf_index(d2)]) >> 1) - 1
                        d2 = fvars[nf - 1 - bid] if bid < nf else arena.bvar(bid - nf)
                    else:
                        d2 = arena.instantiate_multi_rev(d2, fvars, nf, 0)
            if not same_d or self.def_eq_hooked:
                if not self.def_eq(d1, d2):
                    if nf > 0:
                        self._close_fvars(fvars)
                    return False
            nxt1 = arena.field_b(h1)
            nxt2 = arena.field_b(h2)
            if nxt1 == nxt2 and not self.def_eq_hooked:
                if nf > 0:
                    self._close_fvars(fvars)
                return True
            if (arena.loose_bvar_range(nxt1) == 0
                    and arena.loose_bvar_range(nxt2) == 0):
                if nf > 0:
                    self._close_fvars(fvars)
                    fvars = []
            else:
                fvars.append(self._open_fvar(h1, d1))
            h1 = nxt1
            h2 = nxt2
        if h1 == h2 and not self.def_eq_hooked:
            if len(fvars) > 0:
                self._close_fvars(fvars)
            return True
        nf = len(fvars)
        if nf > 0:
            if arena.loose_bvar_range(h1) > 0:
                h1 = arena.instantiate_multi_rev(h1, fvars, nf, 0)
            if arena.loose_bvar_range(h2) > 0:
                h2 = arena.instantiate_multi_rev(h2, fvars, nf, 0)
            res = self.def_eq(h1, h2)
            self._close_fvars(fvars)
            return res
        return self.def_eq(h1, h2)

    def try_eta_expand(self, h1, h2):
        """``fun x => h2 x`` when ``h1`` is a lambda and ``h2`` is not
        but has a function type; 0 otherwise."""
        arena = self.arena
        if arena.kind(h1) != KIND_LAMBDA or arena.kind(h2) == KIND_LAMBDA:
            return 0
        t2 = self.whnf(self.infer(h2, False))
        if arena.kind(t2) != KIND_FORALL:
            return 0
        body = arena.cons_app(arena.shift(h2, 1, 0), arena.bvar(0))
        return arena.cons(KIND_LAMBDA, arena.field_a(t2), body, arena.info(t2))

    def try_struct_eta(self, ctor_side, other_side):
        """``S.mk (S.p₁ x) … (S.pₙ x) ≟ x``."""
        arena = self.arena
        head = arena.head(ctor_side)
        if (self._leaf_flags(head) & _LF_CTOR) == 0:
            return False
        ctor_decl = arena.leaf_decl[leaf_index(head)]
        assert ctor_decl is not None
        ctor_kind = ctor_decl.kind
        assert isinstance(ctor_kind, Constructor)
        num_params = ctor_kind.num_params
        num_fields = ctor_kind.num_fields
        mark = arena._spine_top
        arena.unapp_push(ctor_side)
        try:
            n = arena._spine_top - mark
            if n != num_params + num_fields:
                return False
            ctor_ty = self.whnf(self.infer(ctor_side, False))
            ty_head = arena.head(ctor_ty)
            result_const = arena.const_leaf(ty_head)
            if result_const is None:
                return False
            struct_name = result_const.name
            ind_decl = self._leaf_decl(ty_head, result_const)
            if ind_decl is None or not isinstance(ind_decl.kind, Inductive):
                return False
            ind = ind_decl.kind
            assert isinstance(ind, Inductive)
            if not ind.is_non_recursive_structure():
                return False
            if not self.def_eq(ctor_ty, self.infer(other_side, False)):
                return False
            i = 0
            while i < num_fields:
                proj = arena.proj(struct_name, i, other_side)
                if not self.def_eq(proj, arena.spine_arg(mark + n - 1 - (num_params + i))):
                    return False
                i += 1
            return True
        finally:
            arena.unapp_pop(mark)

    def def_eq_unit(self, h1, h2):
        arena = self.arena
        t1 = self.whnf(self.infer(h1, False))
        t1_head = arena.head(t1)
        const = arena.const_leaf(t1_head)
        if const is None:
            return False
        decl = self._leaf_decl(t1_head, const)
        if decl is None:
            return False
        ind = decl.kind
        if not isinstance(ind, Inductive):
            return False
        if not ind.is_non_recursive_structure():
            return False
        if ind.num_indices != 0:
            return False
        first_ctor = constructor_decls(ind, self.declarations)[0].kind
        assert isinstance(first_ctor, Constructor)
        if first_ctor.num_fields != 0:
            return False
        return self.def_eq(t1, self.infer(h2, False))


def _install_def_eq_slow(checker_cls):
    """Import-time factory installing `_def_eq_slow` (`hooked=False`) and
    `_def_eq_hooked_slow` (`hooked=True`) onto `KernelChecker`."""
    def _make(hooked):
        @dont_inline
        def _fn(self, h1, h2):
            if not hooked:
                if self.def_eq_hooked:
                    return self._def_eq_hooked_slow(h1, h2)
                tracing = False
                tracer = None
            else:
                if self.has_limits:
                    self.tick_wall_time()
                tracer = self.tracer
                tracing = tracer.recording
                if tracing:
                    if tracer.writes:
                        tracer.enter(
                            self.export_expr(h1), self.export_expr(h2),
                            self.declarations,
                        )
                    else:
                        tracer.counted_enter()
                if h1 == h2:
                    if tracing:
                        tracer.identity_hit()
                        return self._traced_result(True)
                    return True
            if self._eqv_count > 0 and self._find(h1) == self._find(h2):
                if hooked and tracing:
                    assert tracer is not None
                    tracer.eqv_hit()
                    return self._traced_result(True)
                return True
            key = self._sym_pair_key(h1, h2)
            if self._neq.size > 0 and key != 0 and self._neq.contains(key):
                if hooked and tracing:
                    return self._traced_result(False)
                return False
            arena = self.arena
            if self._eqv_count > 0:
                k1 = arena.kind(h1)
                if (k1 == KIND_APP or k1 == KIND_APPS) and arena.kind(h2) == k1:
                    if self._spine_cheap_eq(h1, h2):
                        self._union(h1, h2)
                        if hooked and tracing:
                            assert tracer is not None
                            tracer.eqv_hit()
                            return self._traced_result(True)
                        return True
            result = self._def_eq_uncached(h1, h2)
            if result:
                self._union(h1, h2)
            elif key != 0:
                self._neq.add(key)
            if hooked and tracing:
                return self._traced_result(result)
            return result
        _fn.__name__ = "_def_eq_hooked_slow" if hooked else "_def_eq_slow"
        return _fn

    checker_cls._def_eq_slow = _make(False)
    checker_cls._def_eq_hooked_slow = _make(True)
