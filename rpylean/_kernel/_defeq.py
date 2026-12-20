"""
Core definitional equality, union-find, eta, and unit equality mixin and
factory for `KernelChecker`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline, specialize, try_inline

from rpylean._env._analyses import major_induct_decl
from rpylean._env._lookup import _decl_visible, find_decl
from rpylean._kernel._defeq_delta import _LD_TRUE
from rpylean._kernel._ll import (
    _LF_CTOR,
    _LF_RECURSOR,
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_PROJ,
    _inst_fvars_rev,
    _s32,
    is_leaf,
    leaf_index,
)
from rpylean._objects._exprs import _LitExpr
from rpylean._rlib.rrawmap import (
    pack_pair_31 as _pack_pair_31,
    pack_sym_pair_31 as _pack_sym_pair_31,
)
from rpylean.objects import (
    Const,
    Constructor,
    FlatDAG,
    Inductive,
    Recursor,
    Sort,
)


class _DefEqMixin(object):
    """Union-find, core definitional equality, eta, and unit equality."""

    # ---- definitional equality --------------------------------------------

    @try_inline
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
        return _pack_pair_31(h1, h2)

    @staticmethod
    @always_inline
    def _sym_pair_key(h1, h2):
        return _pack_sym_pair_31(h1, h2)

    @try_inline
    def def_eq(self, h1, h2):
        """Whether ``h1`` and ``h2`` are definitionally equal."""
        if h1 == h2 and not self.def_eq_hooked:
            return True
        return self._def_eq_slow(h1, h2)

    @dont_inline
    def _trace_def_eq_enter(self, h1, h2):
        tracer = self.tracer
        if tracer.writes_dag:
            dag = FlatDAG.new_interning(64)
            try:
                dag.enable_binder_names()
                memo = {}
                nid1 = self.arena.export_to_dag(h1, dag, memo, allow_fvar=True)
                nid2 = self.arena.export_to_dag(h2, dag, memo, allow_fvar=True)
                tracer.enter_dag(dag, nid1, nid2, self.declarations)
            finally:
                dag.free()
        else:
            tracer.enter(
                self.export_expr(h1), self.export_expr(h2),
                self.declarations,
            )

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
            if s2 == self.h_prop and self.def_eq(t1, t2):
                if tracer.recording:
                    tracer.pi_hit()
                return True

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
                if isinstance(e1, _LitExpr):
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
            elif (kind1 == KIND_PROJ
                    and arena.field_b(h1) == arena.field_b(h2)
                    and self.def_eq(arena.field_a(h1), arena.field_a(h2))):
                return True

        if kind1 == KIND_LAMBDA and kind2 != KIND_LAMBDA:
            eta2 = self._eta_expand_term(h2)
            if eta2 != 0:
                return self.def_eq(h1, eta2)
        elif kind2 == KIND_LAMBDA and kind1 != KIND_LAMBDA:
            eta1 = self._eta_expand_term(h1)
            if eta1 != 0:
                return self.def_eq(eta1, h2)
        elif kind1 != KIND_LAMBDA and kind2 != KIND_LAMBDA:
            peta1 = self.try_partial_rec_eta_expand(h1)
            if peta1 != 0:
                return self.def_eq(peta1, h2)
            peta2 = self.try_partial_rec_eta_expand(h2)
            if peta2 != 0:
                return self.def_eq(h1, peta2)

        if self.try_struct_eta(h1, h2):
            return True
        if self.try_struct_eta(h2, h1):
            return True

        if self.def_eq_unit(h1, h2):
            return True

        lit1 = arena.litnat_leaf(h1)
        if lit1 is not None:
            return self.def_eq(self._expand_litnat_one_step(lit1), h2)
        lit2 = arena.litnat_leaf(h2)
        if lit2 is not None:
            return self.def_eq(h1, self._expand_litnat_one_step(lit2))
        return False

    @specialize.arg(6)
    def _same_arity_args_eq(self, head1, head2, h1, h2, n, is_lazy, depth):
        arena = self.arena
        if n == 0:
            return True
        if n == 1:
            a1 = arena.field_b(h1)
            a2 = arena.field_b(h2)
            if a1 != a2:
                pmask = self._prop_mask_for(head1)
                if not is_lazy and pmask == 0 and head2 != head1 and is_leaf(head2):
                    pmask = self._prop_mask_for(head2)
                if (pmask & 1) != 0:
                    return True
                return (
                    self._proj_lazy_eq(a1, a2, depth - 1)
                    if is_lazy else self.def_eq(a1, a2)
                )
            if not is_lazy and self.def_eq_hooked:
                return self.def_eq(a1, a2)
            return True
        off1 = arena.field_b(h1)
        off2 = arena.field_b(h2)
        pmask = -1
        j = n - 1
        k = 0
        while j >= 0:
            a1 = _s32(arena.app_args[off1 + j])
            a2 = _s32(arena.app_args[off2 + j])
            if a1 != a2:
                if pmask == -1:
                    pmask = self._prop_mask_for(head1)
                    if not is_lazy and pmask == 0 and head2 != head1 and is_leaf(head2):
                        pmask = self._prop_mask_for(head2)
                if k < 62 and (pmask & (1 << k)) != 0:
                    j -= 1
                    k += 1
                    continue
                ok = (
                    self._proj_lazy_eq(a1, a2, depth - 1)
                    if is_lazy else self.def_eq(a1, a2)
                )
                if not ok:
                    return False
            elif not is_lazy and self.def_eq_hooked:
                if not self.def_eq(a1, a2):
                    return False
            j -= 1
            k += 1
        return True

    def _def_eq_app(self, h1, h2, kind1, kind2):
        arena = self.arena
        n1 = 1 if kind1 == KIND_APP else arena.info(h1)
        n2 = 1 if kind2 == KIND_APP else arena.info(h2)
        if n1 != n2:
            return False
        head1 = arena.field_a(h1)
        head2 = arena.field_a(h2)
        if not self.def_eq(head1, head2):
            return False
        return self._same_arity_args_eq(head1, head2, h1, h2, n1, False, 0)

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
                d1 = _inst_fvars_rev(arena, d1, fvars, nf)
                d2 = d1 if same_d else _inst_fvars_rev(arena, d2, fvars, nf)
            if (not same_d or self.def_eq_hooked) and not self.def_eq(d1, d2):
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
            h1 = _inst_fvars_rev(arena, h1, fvars, nf)
            h2 = _inst_fvars_rev(arena, h2, fvars, nf)
            res = self.def_eq(h1, h2)
            self._close_fvars(fvars)
            return res
        return self.def_eq(h1, h2)

    def _eta_expand_term(self, h):
        """``fun x => h x`` when ``h`` has a function type; 0 otherwise."""
        arena = self.arena
        t = self.whnf(self.infer(h, False))
        if arena.kind(t) != KIND_FORALL:
            return 0
        body = arena.cons_app(arena.shift(h, 1, 0), arena.bvar(0))
        return arena.cons(KIND_LAMBDA, arena.field_a(t), body, arena.info(t))

    def try_partial_rec_eta_expand(self, h):
        """``fun x => h x`` when ``h`` is a recursor of a structure with eta
        or with rule K that is missing its major premise (Lean PR #15374);
        0 otherwise."""
        arena = self.arena
        head = arena.head(h)
        if (self._leaf_flags(head) & _LF_RECURSOR) == 0:
            return 0
        decl = arena.leaf_decl[leaf_index(head)]
        if decl is None:
            return 0
        rec = decl.kind
        assert isinstance(rec, Recursor)
        major_pos = (
            rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices
        )
        if not rec.rules or major_pos == 0 or arena.app_arity(h) != major_pos:
            return 0
        if rec.k != 0:
            return self._eta_expand_term(h)
        ind_decl = major_induct_decl(rec, decl, self.declarations, self.env.dag)
        if ind_decl is None:
            return 0
        ind = ind_decl.kind
        if (not isinstance(ind, Inductive)
                or not ind.has_eta
                or not ind.has_projections
                or ind.num_indices != 0
                or len(ind.ctor_names) != 1):
            return 0
        return self._eta_expand_term(h)

    def _struct_eta_ok(self, ind_decl, ctor_decl):
        """Whether ``ind_decl`` / ``ctor_decl`` is a valid, visible single-ctor
        non-indexed `hasEta` structure supporting projection-based eta."""
        if ind_decl is None:
            return False
        ind = ind_decl.kind
        if (not isinstance(ind, Inductive)
                or not ind.has_eta
                or not ind.has_projections
                or ind.num_indices != 0
                or len(ind.ctor_names) != 1):
            return False
        if (not _decl_visible(self.decl, ind_decl)
                or not _decl_visible(self.decl, ctor_decl)):
            return False
        return not (
            self.stage_block is not None and self.decl is not None
            and self.decl.group >= 0 and ind_decl.group == self.decl.group
        )

    @dont_inline
    def _try_partial_struct_eta(
        self, ctor_side, other_side, ctor_decl, ctor_kind, mark, n,
    ):
        """Structure eta for a partially applied constructor ``C a₁ … aₖ``
        (``k < num_params + num_fields``, Lean PR #15373): introduce the
        missing binders from ``ctor_side``'s type, check matching binder
        domains and return types, and compare fields directly via projections
        on ``other_side`` applied to the introduced binders—avoiding a
        recursive ``_def_eq_app`` loop back to ``C ≟ other_side``."""
        ind_decl = find_decl(self.declarations, ctor_kind.induct)
        if not self._struct_eta_ok(ind_decl, ctor_decl):
            return False
        assert ind_decl is not None
        arena = self.arena
        num_params = ctor_kind.num_params
        num_fields = ctor_kind.num_fields
        missing = (num_params + num_fields) - n
        t_ctor = self.infer(ctor_side, False)
        t_other = self.infer(other_side, False)
        fvars = []
        try:
            m = 0
            while m < missing:
                t_ctor = self.whnf(t_ctor)
                if arena.kind(t_ctor) != KIND_FORALL:
                    return False
                t_other = self.whnf(t_other)
                if arena.kind(t_other) != KIND_FORALL:
                    return False
                dom_ctor = arena.field_a(t_ctor)
                dom_other = arena.field_a(t_other)
                if not self.def_eq(dom_ctor, dom_other):
                    return False
                fv = self._open_fvar(t_ctor, dom_ctor)
                fvars.append(fv)
                bc = arena.field_b(t_ctor)
                t_ctor = (
                    arena.instantiate(bc, fv, 0)
                    if arena.loose_bvar_range(bc) > 0 else bc
                )
                bo = arena.field_b(t_other)
                t_other = (
                    arena.instantiate(bo, fv, 0)
                    if arena.loose_bvar_range(bo) > 0 else bo
                )
                m += 1
            t_ctor = self.whnf(t_ctor)
            ty_head = arena.head(t_ctor)
            result_const = arena.const_leaf(ty_head)
            if (result_const is None
                    or not result_const.name.syntactic_eq(ind_decl.name)):
                return False
            if not self.def_eq(t_ctor, t_other):
                return False
            n_fvars = len(fvars)
            if n_fvars == 1:
                full_other = arena.cons_app(other_side, fvars[0])
            else:
                fmark = arena._spine_top
                arena.ensure_spine_room(n_fvars)
                try:
                    k = n_fvars - 1
                    while k >= 0:
                        arena.spine_push(fvars[k])
                        k -= 1
                    full_other = arena.apply_buf_rev(
                        other_side, fmark, n_fvars - 1,
                    )
                finally:
                    arena.unapp_pop(fmark)
            struct_name = result_const.name
            i = 0
            while i < num_fields:
                pos = num_params + i
                if pos < n:
                    field_h = arena.spine_arg(mark + n - 1 - pos)
                else:
                    field_h = fvars[pos - n]
                proj = arena.proj(struct_name, i, full_other)
                if not self.def_eq(proj, field_h):
                    return False
                i += 1
            return True
        finally:
            if len(fvars) > 0:
                self._close_fvars(fvars)

    def try_struct_eta(self, ctor_side, other_side):
        """``S.mk (S.p₁ x) … (S.pₙ x) ≟ x``, including partially applied
        constructors of `hasEta` structures."""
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
            total = num_params + num_fields
            if n < total:
                return self._try_partial_struct_eta(
                    ctor_side, other_side, ctor_decl, ctor_kind, mark, n,
                )
            if n != total:
                return False
            ctor_ty = self.whnf(self.infer(ctor_side, False))
            ty_head = arena.head(ctor_ty)
            result_const = arena.const_leaf(ty_head)
            if result_const is None:
                return False
            struct_name = result_const.name
            ind_decl = self._leaf_decl(ty_head, result_const)
            if not self._struct_eta_ok(ind_decl, ctor_decl):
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

    @dont_inline
    def _peel_ctor_params(self, head_const, ctor_decl, mark, np):
        """Instantiate the leading ``np`` parameter binders of ``ctor_decl``
        from ``arena._spine_buf[mark : mark + np]``, or return 0 on failure."""
        dag = self.env.dag
        if dag is None or ctor_decl.type_id < 0:
            return 0
        arena = self.arena
        ctor_type = arena.import_const_dag(
            head_const, ctor_decl, dag, ctor_decl.type_id,
        )
        plen = 0
        i = np - 1
        while i >= 0:
            if arena.kind(ctor_type) != KIND_FORALL:
                if plen > 0:
                    ctor_type = arena.inst_buf_d0(
                        ctor_type, mark + i + 1, plen,
                    )
                    plen = 0
                ctor_type = self.whnf(ctor_type)
                if arena.kind(ctor_type) != KIND_FORALL:
                    return 0
            ctor_type = arena.field_b(ctor_type)
            if arena.loose_bvar_range(ctor_type) == 0:
                plen = 0
            else:
                plen += 1
            i -= 1
        if plen > 0:
            ctor_type = arena.inst_buf_d0(ctor_type, mark, plen)
        return ctor_type

    @dont_inline
    def _check_unit_like_whnf(self, ty):
        arena = self.arena
        if arena.kind(ty) == KIND_FORALL:
            body = arena.field_b(ty)
            if arena.loose_bvar_range(body) == 0:
                return self._is_unit_like(body)
            fv = self._open_fvar(ty, arena.field_a(ty))
            try:
                return self._is_unit_like(arena.instantiate(body, fv, 0))
            finally:
                self._close_fvar(fv)
        t_head = arena.head(ty)
        const = arena.const_leaf(t_head)
        if const is None:
            return False
        decl = self._leaf_decl(t_head, const)
        if decl is None:
            return False
        ind = decl.kind
        if not isinstance(ind, Inductive) or not ind.has_eta or len(ind.ctor_names) != 1:
            return False
        ctor_decl = ind._proj_ctor
        if ctor_decl is None:
            ctor_decl = find_decl(self.declarations, ind.ctor_names[0])
        if (ctor_decl is None
                or len(const.levels) != len(ctor_decl.levels)
                or not self._struct_eta_ok(decl, ctor_decl)):
            return False
        ctor_kind = ctor_decl.kind
        assert isinstance(ctor_kind, Constructor)
        np = ctor_kind.num_params
        nf = ctor_kind.num_fields
        if nf == 0:
            return arena.app_arity(ty) == np
        mark = arena._spine_top
        arena.unapp_push(ty)
        try:
            if arena._spine_top - mark != np:
                return False
            ctor_type = self._peel_ctor_params(const, ctor_decl, mark, np)
        finally:
            arena.unapp_pop(mark)
        if ctor_type == 0:
            return False
        fvars = []
        try:
            fi = 0
            while fi < nf:
                if arena.kind(ctor_type) != KIND_FORALL:
                    ctor_type = self.whnf(ctor_type)
                    if arena.kind(ctor_type) != KIND_FORALL:
                        return False
                dom = arena.field_a(ctor_type)
                if not self._is_unit_like(dom):
                    return False
                body = arena.field_b(ctor_type)
                if fi + 1 < nf:
                    if arena.loose_bvar_range(body) > 0:
                        fv = self._open_fvar(ctor_type, dom)
                        fvars.append(fv)
                        ctor_type = arena.instantiate(body, fv, 0)
                    else:
                        ctor_type = body
                fi += 1
            return True
        finally:
            if len(fvars) > 0:
                self._close_fvars(fvars)

    def _is_unit_like(self, ty_h):
        """Whether ``ty_h`` is a unit-like type (a `Prop`, a function type into
        a unit-like type, or a `hasEta` structure whose fields are all unit-like
        types or proofs; Lean PR #15372 / #16896), with positive, negative, and
        in-progress cycle-guard memoization."""
        cached = self._unit_like_cache.get(ty_h, 0)
        if cached != 0:
            return cached == 1
        s = self.infer(ty_h, False)
        if s != self.h_prop:
            s = self.whnf(s)
        if s == self.h_prop:
            self._unit_like_cache.set(ty_h, 1)
            return True
        ty = self.whnf(ty_h)
        if ty != ty_h:
            cached = self._unit_like_cache.get(ty, 0)
            if cached != 0:
                if cached != 3:
                    self._unit_like_cache.set(ty_h, cached)
                return cached == 1
        self._unit_like_cache.set(ty, 3)
        try:
            res = self._check_unit_like_whnf(ty)
        except:
            self._unit_like_cache.set(ty, 0)
            raise
        val = 1 if res else 2
        self._unit_like_cache.set(ty, val)
        if ty != ty_h:
            self._unit_like_cache.set(ty_h, val)
        return res

    def def_eq_unit(self, h1, h2):
        t1 = self.infer(h1, False)
        if not self._is_unit_like(t1):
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
                        self._trace_def_eq_enter(h1, h2)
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
                if ((k1 == KIND_APP or k1 == KIND_APPS)
                        and arena.kind(h2) == k1
                        and self._spine_cheap_eq(h1, h2)):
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
