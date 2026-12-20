"""
Fused casesOn, iota/recursor, K-like & structure eta-expansion, quotient
reduction, and native Nat arithmetic mixin + factory for `KernelChecker`.
"""

from rpython.rlib.objectmodel import dont_inline
from rpython.rlib.rbigint import rbigint

from rpylean._env._analyses import (
    major_induct_decl,
    simple_minor,
)
from rpylean._env._lookup import find_decl, get_decl
from rpylean._kernel._ll import (
    _LF_BYTEARRAY_GET,
    _LF_BYTEARRAY_SIZE,
    _LF_CTOR,
    _LF_DELTA,
    _LF_NAT_BINOP,
    _LF_NAT_SUCC,
    _LF_NAT_ZERO,
    _LF_QUOT_MK,
    KIND_APP,
    KIND_APPS,
    KIND_LAMBDA,
    M_WHNF,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
)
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
from rpylean._scalar._vm import eval_closed_scalar
from rpylean.objects import (
    LEVEL_ZERO,
    NAT_ZERO,
    Const,
    Constructor,
    Definition,
    Inductive,
    LitByteArray,
    Name,
    Recursor,
    nat_binop_value,
)

_LIST_CONS_NAME = Name.from_str("List.cons")
_LIST_NIL_NAME = Name.from_str("List.nil")
_ARRAY_MK_NAME = Name.from_str("Array.mk")
_UINT8_NAME = Name.simple("UInt8")
_UINT8_OF_NAT_NAME = Name.from_str("UInt8.ofNat")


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
def _expand_litbytearray_data(arena, lit):
    """Expand field 0 (`ByteArray.data`) of a `LitByteArray` to
    `Array.mk.{0} UInt8 (List.cons.{0} UInt8 (UInt8.ofNat b0) ... List.nil.{0} UInt8)`."""
    uint8_h = arena.const0_for(_UINT8_NAME)
    expr_h = arena.cons_app(
        arena._const_leaf1(_LIST_NIL_NAME, LEVEL_ZERO), uint8_h,
    )
    bs = lit.val
    if len(bs) > 0:
        cons_u8 = arena.cons_app(
            arena._const_leaf1(_LIST_CONS_NAME, LEVEL_ZERO), uint8_h,
        )
        of_nat_h = arena.const0_for(_UINT8_OF_NAT_NAME)
        i = len(bs) - 1
        while i >= 0:
            byte_h = arena.cons_app(
                of_nat_h,
                arena.lit_for(_mk_litnat(rbigint.fromint(ord(bs[i])))),
            )
            expr_h = arena.cons_app(arena.cons_app(cons_u8, byte_h), expr_h)
            i -= 1
    return arena.cons_app(
        arena.cons_app(
            arena._const_leaf1(_ARRAY_MK_NAME, LEVEL_ZERO), uint8_h,
        ),
        expr_h,
    )


class _ReduceMixin(object):
    """Cases, iota/recursor, K-like/structure eta, quotient, and Nat reduction."""

    @dont_inline
    def _expand_litnat_one_step(self, lit):
        if lit.val.eq(_BIG_ZERO):
            return self.h_nat_zero
        return _expand_litnat_one_step(self.arena, lit)

    @dont_inline
    def _expand_litbytearray_data(self, lit):
        return _expand_litbytearray_data(self.arena, lit)

    @dont_inline
    def try_reduce_byte_array(self, h, cheap=False):
        """Native reduction of `ByteArray.size` and `ByteArray.getAsNat!`
        on `LitByteArray` literals (Lean PR #16917), or 0.

        When ``cheap`` is True, inspects literal arguments without calling
        `whnf` (safe ahead of same-head matching in `_try_lazy_delta`)."""
        arena = self.arena
        k = arena.kind(h)
        if k == KIND_APP:
            if (self._leaf_flags(arena.field_a(h)) & _LF_BYTEARRAY_SIZE) == 0:
                return 0
            arg = arena.field_b(h)
            if not cheap:
                arg = self.whnf(arg)
            if not is_leaf(arg):
                return 0
            lit = arena.leaf(arg)
            if not isinstance(lit, LitByteArray):
                return 0
            return arena.lit_for(_mk_litnat(rbigint.fromint(len(lit.val))))
        if k == KIND_APPS and arena.info(h) == 2:
            if (self._leaf_flags(arena.field_a(h)) & _LF_BYTEARRAY_GET) == 0:
                return 0
            off = arena.field_b(h)
            b_arg = _s32(arena.app_args[off + 1])
            if not cheap:
                b_arg = self.whnf(b_arg)
            if not is_leaf(b_arg):
                return 0
            lit = arena.leaf(b_arg)
            if not isinstance(lit, LitByteArray):
                return 0
            idx_h = _s32(arena.app_args[off])
            idx_val = (
                self._nat_value_cheap(idx_h)
                if cheap else self._nat_value(self.whnf(idx_h))
            )
            if idx_val is None:
                return 0
            bs = lit.val
            byte_val = 0
            if idx_val.get_sign() >= 0 and idx_val.int_lt(len(bs)):
                byte_val = ord(bs[idx_val.toint()])
            return arena.lit_for(_mk_litnat(rbigint.fromint(byte_val)))
        return 0

    def _apply_minor_extra(self, minor, mark, extra, allow_beta=True):
        arena = self.arena
        if extra == 0:
            return minor
        if allow_beta and arena.kind(minor) == KIND_LAMBDA:
            return self._apply_stripped_body(minor, 0, mark, extra)
        return arena.apply_buf_rev(minor, mark, extra - 1)

    def _apply_minor_one(self, minor, arg, mark, extra, allow_beta=True):
        arena = self.arena
        if allow_beta and arena.kind(minor) == KIND_LAMBDA:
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

    def _apply_minor_fields(self, minor, cmark, lo, hi, mark, extra, allow_beta=True):
        nf = hi - lo + 1
        if nf == 0:
            return self._apply_minor_extra(minor, mark, extra, allow_beta)
        arena = self.arena
        if nf == 1:
            return self._apply_minor_one(
                minor, arena.spine_arg(cmark + hi), mark, extra, allow_beta,
            )
        if allow_beta and arena.kind(minor) == KIND_LAMBDA:
            rmark = arena._spine_top
            try:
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
            finally:
                arena.unapp_pop(rmark)
        res = minor
        i = hi
        while i >= lo:
            res = arena.cons_app(res, arena.spine_arg(cmark + i))
            i -= 1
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
        if not rec.rules or rec.k != 0:
            return 0
        minor_bvars = cases.minor_bvars
        assert minor_bvars is not None
        mark = arena._spine_top
        arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            if n < cases.m:
                return 0
            extra = n - cases.m
            raw_major = arena.spine_arg(mark + extra + cases.major_bvar)
            major = self._try_eta_major_before_whnf(rec_decl, rec, raw_major)
            if major == 0:
                major = self.whnf(raw_major)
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
                return self._apply_minor_fields(
                    minor, cmark, lo, hi, mark, extra,
                )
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
        if (arena.kind(h) == KIND_APP
                and (self._leaf_flags(arena.field_a(h)) & _LF_NAT_SUCC) != 0):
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
        if not rec.rules:
            return 0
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
                    return self._apply_minor_extra(
                        zero_case, mark, major_idx,
                        not (tracer.recording and tracer.writes),
                    )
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

        raw_major = arena.spine_arg(mark + major_idx)
        if rec.k == 1:
            major = self._to_cnstr_when_k(rec, mark, n_args, raw_major)
            if major == 0:
                return 0
        else:
            major = self._try_eta_major_before_whnf(decl, rec, raw_major)
            if major == 0:
                major = self.whnf(raw_major)
                lit = arena.litnat_leaf(major)
                if lit is not None:
                    major = self._expand_litnat_one_step(lit)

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
                    return self._apply_minor_fields(
                        minor, cmark, lo, hi, mark, major_idx,
                        not (tracer.recording and tracer.writes),
                    )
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

    def _try_eta_major_before_whnf(self, rec_decl, rec, raw_major):
        """For `hasEta` structures, return ``raw_major`` if already a
        constructor app, or its structure eta-expansion without calling
        `whnf(raw_major)` (Lean PR #15371); return 0 otherwise."""
        if len(rec.rules) != 1:
            return 0
        ind_decl = major_induct_decl(rec, rec_decl, self.declarations, self.env.dag)
        if ind_decl is None:
            return 0
        ind = ind_decl.kind
        if not isinstance(ind, Inductive) or not ind.has_eta or not ind.ctor_names:
            return 0
        arena = self.arena
        if (self._leaf_flags(arena.head(raw_major)) & _LF_CTOR) != 0:
            return raw_major
        e_type = self.whnf(self.infer(raw_major, False))
        type_head, type_args = arena.unapp(e_type)
        type_const = arena.const_leaf(type_head)
        if type_const is None or not type_const.name.syntactic_eq(ind_decl.name):
            return 0
        ctor_decl = ind._proj_ctor
        if ctor_decl is None:
            ctor_decl = find_decl(self.declarations, ind.ctor_names[0])
        if ctor_decl is None or len(type_const.levels) != len(ctor_decl.levels):
            return 0
        ctor_kind = ctor_decl.kind
        assert isinstance(ctor_kind, Constructor)
        n = len(type_args)
        if n != ctor_kind.num_params:
            return 0
        result = arena.const_for(ctor_decl.name, type_const.levels)
        i = n - 1
        while i >= 0:
            result = arena.cons_app(result, type_args[i])
            i -= 1
        for i in range(ctor_kind.num_fields):
            result = arena.cons_app(
                result, arena.proj(ind_decl.name, i, raw_major),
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
                if (arena.kind(h) == KIND_APP
                        and (self._leaf_flags(arena.field_a(h)) & _LF_NAT_SUCC) != 0):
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
                # Declined due to an oversized exponent/shift: return -1 on
                # full reduction so callers keep the term stuck instead of
                # falling through to unary `Nat.rec` over 2^64 steps.
                return -1 if eval_args else 0
            if self.tracer.recording:
                self.tracer.nat_reduce(const.name)
            return arena.leaf_for(result)
        _fn.__name__ = "try_reduce_nat" if eval_args else "try_reduce_nat_cheap"
        return _fn

    checker_cls._nat_value = _make_nat_value(True)
    checker_cls._nat_value_cheap = _make_nat_value(False)
    checker_cls.try_reduce_nat = _make_try_reduce(True)
    checker_cls.try_reduce_nat_cheap = _make_try_reduce(False)
