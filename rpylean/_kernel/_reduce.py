"""
Fused casesOn, iota/recursor, K-like & structure eta-expansion, quotient
reduction, and native Nat arithmetic mixin + factory for `KernelChecker`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rbigint import rbigint

from rpylean._env._analyses import (
    major_induct_name_dag,
    simple_minor,
)
from rpylean._env._lookup import constructor_decls, find_decl, get_decl
from rpylean._rlib.rutf8 import decode_codepoints
from rpylean._scalar._vm import eval_closed_scalar
from rpylean._objects._dag import (
    DAG_LAM,
    DAG_TAG_MASK,
)
from rpylean._objects._exprs import (
    _BIG_ONE,
    _BIG_ZERO,
    _NAT_REC_NAME,
    _NAT_SUCC_NAME,
    _mk_litnat,
)
from rpylean.objects import (
    LEVEL_ZERO,
    NAT_ZERO,
    Const,
    Constructor,
    Definition,
    Inductive,
    LitNat,
    Name,
    Recursor,
    nat_binop_value,
)

from rpylean._kernel._ll import (
    KIND_APP,
    KIND_APPS,
    KIND_LAMBDA,
    M_WHNF,
    _LF_CTOR,
    _LF_DELTA,
    _LF_NAT_BINOP,
    _LF_NAT_SUCC,
    _LF_NAT_ZERO,
    _LF_QUOT_MK,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
)


_CHAR_NAME = Name.simple("Char")
_LIST_CONS_NAME = Name.from_str("List.cons")
_LIST_NIL_NAME = Name.from_str("List.nil")
_CHAR_OF_NAT_NAME = Name.from_str("Char.ofNat")
_STRING_OF_LIST_NAME = Name.from_str("String.ofList")


@dont_inline
def _expand_litnat_one_step(arena, lit):
    """Expand a `LitNat` by one constructor step (`Nat.zero` or
    `Nat.succ (LitNat (n - 1))`) directly into ``arena`` handles."""
    if lit.val.eq(_BIG_ZERO):
        return arena.const0_for(NAT_ZERO.name)
    return arena.cons_app(
        arena.const0_for(_NAT_SUCC_NAME),
        arena.lit_for(_mk_litnat(lit.val.sub(_BIG_ONE))),
    )


@dont_inline
def _expand_litstr_loop(arena, codepoints, cons_head, char_of_nat_h, char_h,
                        expr_h, smark):
    i = len(codepoints) - 1
    while i >= 0:
        char_expr_h = arena.cons_app(
            char_of_nat_h, arena.lit_for(_mk_litnat(rbigint.fromint(codepoints[i]))),
        )
        buf = arena._spine_buf
        buf[smark] = _u32(expr_h)
        buf[smark + 1] = _u32(char_expr_h)
        buf[smark + 2] = _u32(char_h)
        expr_h = arena.cons_apps_buf(cons_head, buf, smark, 3)
        i -= 1
    return expr_h


@dont_inline
def _expand_litstr(arena, lit):
    """Expand a `LitStr` to `String.ofList (List.cons (Char.ofNat c) ... List.nil)`
    directly into ``arena`` handles without building AST `App` trees."""
    char_h = arena.const0_for(_CHAR_NAME)
    expr_h = arena.cons_app(
        arena._const_leaf1(_LIST_NIL_NAME, LEVEL_ZERO), char_h,
    )
    codepoints = decode_codepoints(lit.val)
    if len(codepoints) > 0:
        cons_head = arena._const_leaf1(_LIST_CONS_NAME, LEVEL_ZERO)
        char_of_nat_h = arena.const0_for(_CHAR_OF_NAT_NAME)
        smark = arena._spine_top
        arena.ensure_spine_room(3)
        arena._spine_top = smark + 3
        try:
            expr_h = _expand_litstr_loop(
                arena, codepoints, cons_head, char_of_nat_h, char_h,
                expr_h, smark,
            )
        finally:
            arena.unapp_pop(smark)
    return arena.cons_app(arena.const0_for(_STRING_OF_LIST_NAME), expr_h)


class _ReduceMixin(object):
    """Cases, iota/recursor, K-like/structure eta, quotient, and Nat reduction."""

    @dont_inline
    def _expand_litnat_one_step(self, lit):
        if lit.val.eq(_BIG_ZERO):
            return self.h_nat_zero
        return _expand_litnat_one_step(self.arena, lit)

    @dont_inline
    def _expand_litstr(self, lit):
        return _expand_litstr(self.arena, lit)

    def _apply_minor_extra(self, minor, mark, extra):
        arena = self.arena
        if extra == 0:
            return minor
        if arena.kind(minor) == KIND_LAMBDA:
            return self._apply_stripped_body(minor, 0, mark, extra)
        return arena.apply_buf_rev(minor, mark, extra - 1)

    def _apply_minor_one(self, minor, arg, mark, extra):
        arena = self.arena
        if arena.kind(minor) == KIND_LAMBDA:
            if extra == 0:
                if self.tracer.recording:
                    self.tracer.beta()
                return arena.instantiate(arena.field_b(minor), arg, 0)
            rmark = arena._spine_top
            try:
                i = 0
                while i < extra:
                    arena.spine_push(arena.spine_arg(mark + i))
                    i += 1
                arena.spine_push(arg)
                return self._apply_stripped_body(minor, 0, rmark, arena._spine_top - rmark)
            finally:
                arena.unapp_pop(rmark)
        res = arena.cons_app(minor, arg)
        return arena.apply_buf_rev(res, mark, extra - 1)

    @dont_inline
    def _try_cases_unfold(self, h, head, const, j):
        """Fused delta+iota+beta for `*.casesOn`, non-recursive `*.recOn`, and
        single-scrutinee `*.match_1` wrappers: when the major premise reduces
        to a matching constructor, jump directly to its minor premise applied
        to the constructor's fields without allocating the intermediate `*.rec`
        spine or unused minor wrapper lambdas."""
        arena = self.arena
        tracer = self.tracer
        decl = arena.leaf_decl[j]
        if decl is None:
            decl = self._leaf_decl(head, const)
            if decl is None:
                return 0
        dkind = decl.kind
        assert isinstance(dkind, Definition)
        dc = dkind._cache
        assert dc is not None
        cases = dc.cases_body
        assert cases is not None and cases.m >= 0
        rec_decl = cases.rec_decl
        assert rec_decl is not None
        rec = rec_decl.kind
        assert isinstance(rec, Recursor)
        minor_bvars = cases.minor_bvars
        assert minor_bvars is not None
        mark = arena._spine_top
        arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            if n < cases.m:
                return 0
            extra = n - cases.m
            major = self.whnf(arena.spine_arg(mark + extra + cases.major_bvar))
            lit = arena.litnat_leaf(major)
            if lit is not None:
                if rec_decl.name.syntactic_eq(_NAT_REC_NAME):
                    is_zero = lit.val.eq(_BIG_ZERO)
                    rule = rec.rule_for_ctor(
                        NAT_ZERO.name if is_zero else _NAT_SUCC_NAME,
                    )
                    if rule is None or rule._simple_minor < 0:
                        return 0
                    mb = minor_bvars[rule._simple_minor]
                    if mb < 0:
                        return 0
                    if tracer.recording:
                        tracer.delta(const.name)
                        tracer.iota(rec_decl.name)
                    minor = arena.spine_arg(mark + extra + mb)
                    if is_zero:
                        return self._apply_minor_extra(minor, mark, extra)
                    pred = arena.leaf_for(
                        _mk_litnat(lit.val.sub(_BIG_ONE)),
                    )
                    return self._apply_minor_one(minor, pred, mark, extra)
                major = self._expand_litnat_one_step(lit)
            elif rec.k == 0:
                expanded = self._to_cnstr_when_structure(rec_decl, rec, major)
                if expanded != 0:
                    major = expanded
            cmark = arena._spine_top
            ctor_head = arena.unapp_push(major)
            try:
                n_ctor = arena._spine_top - cmark
                if (self._leaf_flags(ctor_head) & _LF_CTOR) == 0:
                    return 0
                cj = leaf_index(ctor_head)
                ctor = arena.leaves[cj]
                assert isinstance(ctor, Const)
                rule = rec.rule_for_ctor(ctor.name)
                if rule is None:
                    return 0
                sminor = rule._simple_minor
                if sminor < 0:
                    return 0
                mb = minor_bvars[sminor]
                if mb < 0:
                    return 0
                ctor_decl = arena.leaf_decl[cj]
                assert ctor_decl is not None
                ctor_kind = ctor_decl.kind
                assert isinstance(ctor_kind, Constructor)
                nf = rule.num_fields
                lo = n_ctor - (ctor_kind.num_params + nf)
                hi = n_ctor - 1 - ctor_kind.num_params
                if lo < 0:
                    return 0
                if tracer.recording:
                    tracer.delta(const.name)
                    tracer.iota(rec_decl.name)
                minor = arena.spine_arg(mark + extra + mb)
                if nf == 0:
                    return self._apply_minor_extra(minor, mark, extra)
                if nf == 1:
                    return self._apply_minor_one(
                        minor, arena.spine_arg(cmark + hi), mark, extra,
                    )
                if arena.kind(minor) == KIND_LAMBDA:
                    rmark = arena._spine_top
                    i = 0
                    while i < extra:
                        arena.spine_push(arena.spine_arg(mark + i))
                        i += 1
                    i = lo
                    while i <= hi:
                        arena.spine_push(arena.spine_arg(cmark + i))
                        i += 1
                    return self._apply_stripped_body(
                        minor, 0, rmark, arena._spine_top - rmark,
                    )
                res = minor
                i = hi
                while i >= lo:
                    res = arena.cons_app(res, arena.spine_arg(cmark + i))
                    i -= 1
                return arena.apply_buf_rev(res, mark, extra - 1)
            finally:
                arena.unapp_pop(cmark)
        finally:
            arena.unapp_pop(mark)

    def _whnf_nat_arg(self, arg):
        """Evaluate an argument of a native Nat binary op to WHNF, using the
        meta-traced evaluator for closed non-literal terms."""
        arena = self.arena
        if arena.litnat_leaf(arg) is not None or arg == self.h_nat_zero:
            return arg
        if not self.tracer.recording:
            if is_leaf(arg):
                cached = _s32(arena.leaf_whnf[leaf_index(arg)])
                if cached != 0:
                    return cached
                if (self._leaf_flags(arg) & _LF_DELTA) != 0:
                    ev = eval_closed_scalar(self, arg)
                    if ev != 0:
                        arena.leaf_whnf[leaf_index(arg)] = _u32(ev)
                        return ev
            elif not arena.has_fvar(arg) and arena.loose_bvar_range(arg) == 0:
                cached = arena.memo(arg, M_WHNF)
                if cached != 0:
                    return cached
                if arena.kind(arg) == KIND_APPS:
                    cheap = self.try_reduce_nat_cheap(arg)
                    if cheap != 0:
                        arena.set_memo(arg, M_WHNF, cheap)
                        return cheap
                ev = eval_closed_scalar(self, arg)
                if ev != 0:
                    arena.set_memo(arg, M_WHNF, ev)
                    return ev
        return self.whnf(arg)

    @always_inline
    def _is_nat_zero(self, h):
        if not is_leaf(h):
            return False
        if (self._leaf_flags(h) & _LF_NAT_ZERO) != 0:
            return True
        lit = self.arena.litnat_leaf(h)
        if lit is not None:
            return lit.val.eq(_BIG_ZERO)
        return False

    def _nat_succ_pred(self, h):
        """The predecessor of a syntactic `Nat.succ pred` / non-zero
        literal, or 0."""
        arena = self.arena
        if is_leaf(h):
            lit = arena.litnat_leaf(h)
            if lit is not None:
                if lit.val.eq(_BIG_ZERO):
                    return 0
                return arena.leaf_for(_mk_litnat(lit.val.sub(_BIG_ONE)))
            return 0
        if arena.kind(h) == KIND_APP:
            if (self._leaf_flags(arena.field_a(h)) & _LF_NAT_SUCC) != 0:
                return arena.field_b(h)
        return 0

    def _try_quot_lift_spine(self, mark, n):
        """``Quot.lift α r β f h (Quot.mk r a) extra... ⇒ f a extra...``, or 0."""
        arena = self.arena
        if n < 6:
            return 0
        mk = self.whnf(arena.spine_arg(mark + n - 6))
        mk_mark = arena._spine_top
        mk_head = arena.unapp_push(mk)
        try:
            if ((arena._spine_top - mk_mark) != 3
                    or (self._leaf_flags(mk_head) & _LF_QUOT_MK) == 0):
                return 0
            a = arena.spine_arg(mk_mark)
        finally:
            arena.unapp_pop(mk_mark)
        res = arena.cons_app(arena.spine_arg(mark + n - 4), a)
        return arena.apply_buf_rev(res, mark, n - 7)

    def _try_iota_spine(self, target, const, decl, rec, mark, n_args):
        """One recursor iota step on ``target`` applied to
        `_spine_buf[mark .. mark + n_args)` (outermost-first), or 0."""
        arena = self.arena
        tracer = self.tracer
        skip = rec.num_params + rec.num_indices + rec.num_minors + rec.num_motives
        major_idx = n_args - 1 - skip
        if major_idx < 0:
            return 0

        # `Nat.rec motive zero succ (literal N)` in one step.
        if const.name.syntactic_eq(_NAT_REC_NAME):
            lit = arena.litnat_leaf(arena.spine_arg(mark + major_idx))
            if lit is not None:
                if tracer.recording:
                    tracer.iota(const.name)
                succ_case = arena.spine_arg(mark + major_idx + 1)
                zero_case = arena.spine_arg(mark + major_idx + 2)
                if lit.val.eq(_BIG_ZERO):
                    if major_idx == 0:
                        return zero_case
                    if (arena.kind(zero_case) == KIND_LAMBDA
                            and not (tracer.recording and tracer.writes)):
                        return self._apply_stripped_body(zero_case, 0, mark, major_idx)
                    return arena.apply_buf_rev(zero_case, mark, major_idx - 1)
                pred = arena.leaf_for(
                    _mk_litnat(lit.val.sub(_BIG_ONE)),
                )
                rec_prefix = arena.cons_apps_buf(
                    target, arena._spine_buf, mark + major_idx + 1, n_args - major_idx - 1,
                )
                rec_at_pred = arena.cons_app(rec_prefix, pred)
                if (arena.kind(succ_case) == KIND_LAMBDA
                        and not (tracer.recording and tracer.writes)):
                    rmark = arena._spine_top
                    try:
                        i = 0
                        while i < major_idx:
                            arena.spine_push(arena.spine_arg(mark + i))
                            i += 1
                        arena.spine_push(rec_at_pred)
                        arena.spine_push(pred)
                        return self._apply_stripped_body(
                            succ_case, 0, rmark, arena._spine_top - rmark,
                        )
                    finally:
                        arena.unapp_pop(rmark)
                res = arena.cons_app(
                    arena.cons_app(succ_case, pred), rec_at_pred,
                )
                return arena.apply_buf_rev(res, mark, major_idx - 1)

        major = self.whnf(arena.spine_arg(mark + major_idx))

        if rec.k == 1:
            major = self._to_cnstr_when_k(rec, mark, n_args, major)
            if major == 0:
                return 0

        lit = arena.litnat_leaf(major)
        if lit is not None:
            major = self._expand_litnat_one_step(lit)
        elif rec.k == 0:
            expanded = self._to_cnstr_when_structure(decl, rec, major)
            if expanded != 0:
                major = expanded

        cmark = arena._spine_top
        ctor_head = arena.unapp_push(major)
        try:
            n_ctor = arena._spine_top - cmark
            if (self._leaf_flags(ctor_head) & _LF_CTOR) == 0:
                return 0
            cj = leaf_index(ctor_head)
            ctor = arena.leaves[cj]
            assert isinstance(ctor, Const)
            rule = rec.rule_for_ctor(ctor.name)
            if rule is None:
                return 0
            ctor_decl = arena.leaf_decl[cj]
            assert ctor_decl is not None
            ctor_kind = ctor_decl.kind
            assert isinstance(ctor_kind, Constructor)

            total = rec.num_params + rec.num_motives + rec.num_minors
            assert total >= 0
            nf = rule.num_fields
            lo = n_ctor - (ctor_kind.num_params + nf)
            hi = n_ctor - 1 - ctor_kind.num_params
            sminor = simple_minor(
                rule, decl, rec.num_params, rec.num_motives, rec.num_minors, rec.num_indices,
                self.env.dag,
            )
            if sminor >= 0 and lo >= 0:
                if tracer.recording:
                    tracer.iota(const.name)
                    expected = total + nf
                    j = 0
                    while j < expected:
                        tracer.beta()
                        j += 1
                minor = arena.spine_arg(
                    mark + n_args - 1 - (rec.num_params + rec.num_motives + sminor),
                )
                rec_fields = rule._rec_fields
                if rec_fields is None:
                    if nf == 0:
                        if major_idx == 0:
                            return minor
                        if (arena.kind(minor) == KIND_LAMBDA
                                and not (tracer.recording and tracer.writes)):
                            return self._apply_stripped_body(minor, 0, mark, major_idx)
                        return arena.apply_buf_rev(minor, mark, major_idx - 1)
                    if (arena.kind(minor) == KIND_LAMBDA
                            and not (tracer.recording and tracer.writes)):
                        if nf == 1 and major_idx == 0:
                            if tracer.recording:
                                tracer.beta()
                            return arena.instantiate(
                                arena.field_b(minor), arena.spine_arg(cmark + hi), 0,
                            )
                        rmark = arena._spine_top
                        i = 0
                        while i < major_idx:
                            arena.spine_push(arena.spine_arg(mark + i))
                            i += 1
                        i = lo
                        while i <= hi:
                            arena.spine_push(arena.spine_arg(cmark + i))
                            i += 1
                        return self._apply_stripped_body(
                            minor, 0, rmark, arena._spine_top - rmark,
                        )
                    res = minor
                    i = hi
                    while i >= lo:
                        res = arena.cons_app(res, arena.spine_arg(cmark + i))
                        i -= 1
                    return arena.apply_buf_rev(res, mark, major_idx - 1)
                # Standard non-indexed recursive rule (e.g. List.cons, Nat.succ,
                # Poly.add, Expr.add): build `rec_prefix` from the spine!
                rec_prefix = arena.cons_apps_buf(
                    target, arena._spine_buf, mark + major_idx + 1, n_args - major_idx - 1,
                )
                nr = len(rec_fields)
                if (arena.kind(minor) == KIND_LAMBDA
                        and not (tracer.recording and tracer.writes)):
                    rmark = arena._spine_top
                    i = 0
                    while i < major_idx:
                        arena.spine_push(arena.spine_arg(mark + i))
                        i += 1
                    j = nr - 1
                    while j >= 0:
                        ih = arena.cons_app(
                            rec_prefix, arena.spine_arg(cmark + hi - rec_fields[j]),
                        )
                        arena.spine_push(ih)
                        j -= 1
                    i = lo
                    while i <= hi:
                        arena.spine_push(arena.spine_arg(cmark + i))
                        i += 1
                    return self._apply_stripped_body(
                        minor, 0, rmark, arena._spine_top - rmark,
                    )
                res = minor
                i = hi
                while i >= lo:
                    res = arena.cons_app(res, arena.spine_arg(cmark + i))
                    i -= 1
                j = 0
                while j < nr:
                    ih = arena.cons_app(
                        rec_prefix, arena.spine_arg(cmark + hi - rec_fields[j]),
                    )
                    res = arena.cons_app(res, ih)
                    j += 1
                return arena.apply_buf_rev(res, mark, major_idx - 1)

            packed = self._rule_rhs_stripped(
                target, const, ctor_head, rule, total + nf,
            )
            if tracer.recording:
                tracer.iota(const.name)

            # Push rhs args onto `_spine_buf` outermost-first (extra args,
            # ctor fields, then params/motives/minors) so `_apply_stripped_body`
            # substitutes the stripped lambdas in one zero-allocation pass.
            rmark = arena._spine_top
            i = 0
            while i < major_idx:
                arena.spine_push(arena.spine_arg(mark + i))
                i += 1
            if lo < 0:
                return 0
            i = lo
            while i <= hi:
                arena.spine_push(arena.spine_arg(cmark + i))
                i += 1
            i = n_args - total
            while i < n_args:
                arena.spine_push(arena.spine_arg(mark + i))
                i += 1
            m = arena._spine_top - rmark
            k = packed >> 32
            body_h = packed & 0xFFFFFFFF
            if m >= k:
                return self._apply_stripped_body(body_h, k, rmark, m)
            decl = self._leaf_decl(target, const)
            if decl is None:
                decl = get_decl(self.declarations, const.name)
            dag = self.env.dag
            assert dag is not None and rule.rhs_id >= 0
            rhs = arena.import_const_dag(const, decl, dag, rule.rhs_id)
            return self._apply_stripped_body(rhs, 0, rmark, m)
        finally:
            arena.unapp_pop(cmark)

    def _rule_rhs_stripped(self, target, const, ctor_head, rule, max_strip):
        key = ((leaf_index(target) + 1) << 30) | leaf_index(ctor_head)
        packed = self._rule_memo.get(key, 0)
        if packed != 0:
            return packed
        decl = self._leaf_decl(target, const)
        if decl is None:
            decl = get_decl(self.declarations, const.name)
        k = 0
        dag = self.env.dag
        assert dag is not None and rule.rhs_id >= 0
        nodes = dag.nodes
        cur_id = rule.rhs_id
        while k < max_strip and (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_LAM:
            cur_id = _s32(nodes[cur_id * 3 + 2])
            k += 1
        body_h = self.arena.import_const_dag(const, decl, dag, cur_id)
        packed = (k << 32) | body_h
        self._rule_memo.set(key, packed)
        return packed

    def _to_cnstr_when_k(self, rec, mark, n, major):
        """
        K-like reduction: the major premise of a recursor for a
        single-constructor inductive whose type matches the
        constructor's is replaced by that constructor. 0 when the
        conditions don't hold (no iota).
        """
        arena = self.arena
        tracer = self.tracer
        old_ty = self.whnf(self.infer(major, False))
        old_const = arena.const_leaf(arena.head(old_ty))
        if old_const is None:
            if tracer.recording:
                tracer.klike(tracer.KLIKE_BAIL_HEAD)
            return 0
        if len(rec.all) != 1:
            if tracer.recording:
                tracer.klike(tracer.KLIKE_BAIL_MUTUAL)
            return 0
        if not old_const.name.syntactic_eq(rec.all[0]):
            if tracer.recording:
                tracer.klike(tracer.KLIKE_BAIL_HEAD)
            return 0
        ind_kind = get_decl(self.declarations, rec.all[0]).kind
        assert isinstance(ind_kind, Inductive)
        if len(ind_kind.ctor_names) != 1:
            if tracer.recording:
                tracer.klike(tracer.KLIKE_BAIL_CTORS)
            return 0
        ctor_decl = get_decl(self.declarations, ind_kind.ctor_names[0])
        if len(old_const.levels) != len(ctor_decl.levels):
            if tracer.recording:
                tracer.klike(tracer.KLIKE_BAIL_HEAD)
            return 0
        ctor_kind = ctor_decl.kind
        assert isinstance(ctor_kind, Constructor)
        ctor = arena.leaf_for(ctor_decl.name.const(old_const.levels))
        i = n - 1
        stop = n - 1 - ctor_kind.num_params
        while i > stop and i >= 0:
            ctor = arena.cons_app(ctor, arena.spine_arg(mark + i))
            i -= 1
        new_ty = self.infer(ctor, False)
        if not self.def_eq(old_ty, new_ty):
            if tracer.recording:
                tracer.klike(tracer.KLIKE_BAIL_DEFEQ)
            return 0
        if tracer.recording:
            tracer.klike(tracer.KLIKE_FIRED)
        return ctor

    def _to_cnstr_when_structure(self, rec_decl, rec, major):
        """
        A stuck major of non-recursive-structure type, eta-expanded to
        its constructor applied to its projections so the rule can
        fire; 0 when that doesn't apply.
        """
        arena = self.arena
        induct_name = (
            major_induct_name_dag(rec, self.env.dag, rec_decl.type_id)
            if rec_decl.type_id >= 0 and self.env.dag is not None
            else None
        )
        if induct_name is None:
            return 0
        ind_decl = find_decl(self.declarations, induct_name)
        if ind_decl is None:
            return 0
        ind = ind_decl.kind
        if not isinstance(ind, Inductive):
            return 0
        if not ind.is_non_recursive_structure():
            return 0
        if (self._leaf_flags(arena.head(major)) & _LF_CTOR) != 0:
            return 0
        e_type = self.whnf(self.infer(major, False))
        if len(rec_decl.levels) <= len(ind_decl.levels) and self._is_prop(e_type, False):
            return 0
        type_head, type_args = arena.unapp(e_type)
        type_const = arena.const_leaf(type_head)
        if type_const is None:
            return 0
        if not type_const.name.syntactic_eq(induct_name):
            return 0
        ctor_decl = constructor_decls(ind, self.declarations)[0]
        ctor_kind = ctor_decl.kind
        assert isinstance(ctor_kind, Constructor)
        num_params = ctor_kind.num_params
        n = len(type_args)
        if n != num_params:
            return 0
        result = arena.leaf_for(ctor_decl.name.const(type_const.levels))
        i = n - 1
        stop = n - 1 - num_params
        while i > stop:
            result = arena.cons_app(result, type_args[i])
            i -= 1
        for i in range(ctor_kind.num_fields):
            result = arena.cons_app(
                result, arena.proj(induct_name, i, major),
            )
        return result


def _install_nat_reducers(checker_cls):
    """Import-time factory installing `_nat_value`, `_nat_value_cheap`,
    `try_reduce_nat`, and `try_reduce_nat_cheap` onto `KernelChecker`."""
    def _make_nat_value(eval_succ):
        def _fn(self, h):
            arena = self.arena
            succs = 0
            while True:
                if is_leaf(h):
                    if (self._leaf_flags(h) & _LF_NAT_ZERO) != 0:
                        return _BIG_ZERO if succs == 0 else rbigint.fromint(succs)
                    lit = arena.litnat_leaf(h)
                    if lit is not None:
                        return lit.val if succs == 0 else lit.val.add(rbigint.fromint(succs))
                    return None
                if arena.kind(h) == KIND_APP:
                    if (self._leaf_flags(arena.field_a(h)) & _LF_NAT_SUCC) != 0:
                        succs += 1
                        h = arena.field_b(h)
                        if eval_succ:
                            h = self.whnf(h)
                        continue
                return None
        _fn.__name__ = "_nat_value" if eval_succ else "_nat_value_cheap"
        return _fn

    def _make_try_reduce(eval_args):
        def _fn(self, h):
            arena = self.arena
            if arena.kind(h) != KIND_APPS or arena.info(h) != 2:
                return 0
            head = arena.field_a(h)
            if (self._leaf_flags(head) & _LF_NAT_BINOP) == 0:
                return 0
            const = arena.leaves[leaf_index(head)]
            assert isinstance(const, Const)
            off = arena.field_b(h)
            a1 = _s32(arena.app_args[off + 1])
            a2 = _s32(arena.app_args[off])
            if eval_args:
                v1 = self._nat_value(self._whnf_nat_arg(a1))
            else:
                v1 = self._nat_value_cheap(a1)
            if v1 is None:
                return 0
            if eval_args:
                v2 = self._nat_value(self._whnf_nat_arg(a2))
            else:
                v2 = self._nat_value_cheap(a2)
            if v2 is None:
                return 0
            result = nat_binop_value(const.name, v1, v2)
            if result is None:
                return 0
            if self.tracer.recording:
                self.tracer.nat_reduce(const.name)
            return arena.leaf_for(result)
        _fn.__name__ = "try_reduce_nat" if eval_args else "try_reduce_nat_cheap"
        return _fn

    checker_cls._nat_value = _make_nat_value(True)
    checker_cls._nat_value_cheap = _make_nat_value(False)
    checker_cls.try_reduce_nat = _make_try_reduce(True)
    checker_cls.try_reduce_nat_cheap = _make_try_reduce(False)
