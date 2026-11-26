"""
Weak-head normal form, beta/delta/cases/Nat/iota/quotient reduction mixin
and import-time factories for `Machine`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rbigint import rbigint

from rpylean._analyses import init_cases_body, simple_minor
from rpylean._eval import eval_closed_scalar
from rpylean._lookup import constructor_decls, find_decl, get_decl
from rpylean._tracer import (
    KLIKE_BAIL_CTORS,
    KLIKE_BAIL_DEFEQ,
    KLIKE_BAIL_HEAD,
    KLIKE_BAIL_MUTUAL,
    KLIKE_FIRED,
)
from rpylean.objects import (
    NAT_ZERO,
    App,
    BVar,
    Const,
    Constructor,
    Definition,
    Inductive,
    Lambda,
    Proj,
    Recursor,
    _NAT_REC_NAME,
    _NAT_SUCC_NAME,
    _mk_litnat,
    nat_binop_value,
)

from rpylean._machine._ll import (
    F_A,
    F_B,
    KIND_APP,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    MEMO_SLOTS,
    M_WHNF,
    M_WHNF_CORE,
    M_WHNF_CORE_CHEAP,
    _DB_BVAR_TAG,
    _DB_PROJ_TAG,
    _DB_SEEN_TAG,
    _DB_TAG_SHIFT,
    _KIND_MASK,
    _LF_CASES,
    _LF_CTOR,
    _LF_DELTA,
    _LF_NAT_BINOP,
    _LF_NAT_SUCC,
    _LF_NAT_ZERO,
    _LF_QUOT_LIFT,
    _LF_QUOT_MK,
    _LF_RECURSOR,
    _UNFOLD_MASK,
    _UNFOLD_TAG,
    _i32,
    _s32,
    _si32,
    _u32,
    is_leaf,
    leaf_index,
    rec_index,
)


class _WhnfMixin(object):
    """WHNF, beta/delta/cases/Nat/iota/quot/K reduction for `Machine`."""

    # ---- whnf ------------------------------------------------------------

    @dont_inline
    def _trace_whnf_leaf(self, h):
        tc = self.tc
        if tc.tracer.writes:
            tc.tracer.whnf_step(self.export(h), tc.declarations)
        return h

    def whnf_core(self, h, cheap_proj=False, traced=True):
        """
        Weak head normal form without unfolding definitions: beta, zeta,
        projection of a constructor, iota and quot only. With
        ``cheap_proj`` the struct of a projection is itself only taken
        to whnf_core, never evaluated; the first pass of def_eq uses
        that so two projections are compared before either struct is
        unfolded through its definitions. A tracer that writes sees
        each form the term takes unless ``traced`` is off, as it is for
        the reduction of an application's head on the way to its own.
        """
        if is_leaf(h):
            if traced and self._def_eq_hooked:
                return self._trace_whnf_leaf(h)
            return h
        store = self.store
        slot = M_WHNF_CORE_CHEAP if cheap_proj else M_WHNF_CORE
        memos = store.memos
        mbase = rec_index(h) * MEMO_SLOTS
        cached = _s32(memos[mbase + slot])
        if cached != 0:
            if (cached & _UNFOLD_TAG) != 0:
                return h
            return cached
        # A term already known to be in full WHNF is whnf_core-normal
        # either way, and a full whnf_core result is a cheap one too.
        if _s32(memos[mbase + M_WHNF]) == h:
            return h
        if cheap_proj:
            if _s32(memos[mbase + M_WHNF_CORE]) == h:
                return h
        elif (_s32(memos[mbase + M_WHNF_CORE_CHEAP]) & _UNFOLD_TAG) != 0:
            return h
        return self._whnf_core_miss(h, cheap_proj, traced, slot)

    @dont_inline
    def _whnf_core_miss(self, h, cheap_proj, traced, slot):
        tick = (self._stack_tick + 1) & 31
        self._stack_tick = tick
        if tick == 0:
            self._check_stack_slow("whnf_core")
        store = self.store
        tc = self.tc
        tracer = tc.tracer
        recording = traced and tracer.recording
        writes = recording and tracer.writes
        start = h
        while True:
            if tc.has_limits:
                tc.tick_wall_time()
            if recording:
                if writes:
                    tracer.whnf_step(self.export(h), tc.declarations)
                else:
                    tracer.counted_whnf_step()
            next = self._whnf_core_step(h, cheap_proj)
            if next == 0:
                break
            h = next
            if not writes:
                if is_leaf(h):
                    break
                cached = store.memo(h, slot)
                if cached != 0:
                    if (cached & _UNFOLD_TAG) != 0:
                        break
                    h = cached
                    break
        store.set_memo(start, slot, h)
        return h

    def _beta_spine_buf(self, head, mark, n):
        """Multi-arg beta-reduce a leading `KIND_LAMBDA` telescope ``head``
        applied to `_spine_buf[mark .. mark + n)` (outermost-first) in a single
        substitution pass without allocating argument lists."""
        store = self.store
        k = 0
        body = head
        while k < n and store.kind(body) == KIND_LAMBDA:
            body = store.field_b(body)
            k += 1
        if k == 0:
            return store.apply_buf_rev(body, mark, n - 1)
        if self.tc.tracer.recording:
            j = 0
            while j < k:
                self.tc.tracer.beta()
                j += 1
        if store.loose_bvar_range(body) == 0:
            res = body
        elif is_leaf(body):
            bid = (_s32(store.leaf_meta[leaf_index(body)]) >> 1) - 1
            if bid < k:
                res = store.spine_arg(mark + n - k + bid)
            else:
                res = store.bvar(bid - k)
        elif k == 1:
            res = store.instantiate(body, store.spine_arg(mark + n - 1), 0)
        else:
            res = store.instantiate_multi_buf(body, mark + n - k, k, 0)
        return store.apply_buf_rev(res, mark, n - 1 - k)

    def _whnf_core_step(self, h, cheap_proj):
        """One whnf_core step of ``h``, or 0 when there is none."""
        if is_leaf(h):
            return 0
        store = self.store
        recs = store.recs
        base = rec_index(h) << 2
        kind = _s32(recs[base]) & _KIND_MASK
        if kind == KIND_APP:
            fn = _s32(recs[base + F_A])
            if (fn & 1) == 0:
                fbase = rec_index(fn) << 2
                fk = _s32(recs[fbase]) & _KIND_MASK
                if fk == KIND_LAMBDA:
                    if self.tc.tracer.recording:
                        self.tc.tracer.beta()
                    return store.instantiate(
                        _s32(recs[fbase + F_B]), _s32(recs[base + F_B]), 0,
                    )
                if fk == KIND_APP:
                    head = _s32(recs[fbase + F_A])
                    while (head & 1) == 0:
                        hbase = rec_index(head) << 2
                        if (_s32(recs[hbase]) & _KIND_MASK) != KIND_APP:
                            break
                        head = _s32(recs[hbase + F_A])
                else:
                    head = fn
            else:
                head = fn
            if (head & 1) != 0:
                flags = self._leaf_flags(head)
                if (flags & (_LF_RECURSOR | _LF_QUOT_LIFT)) == 0:
                    return 0
                if (flags & _LF_RECURSOR) != 0:
                    j = leaf_index(head)
                    const = store.leaves[j]
                    assert isinstance(const, Const)
                    decl = store.leaf_decl[j]
                    assert decl is not None
                    dkind = decl.kind
                    assert isinstance(dkind, Recursor)
                    mark = store._spine_top
                    store.unapp_push(h)
                    try:
                        return self._try_iota_spine(
                            h, head, const, decl, dkind, mark, store._spine_top - mark,
                        )
                    finally:
                        store.unapp_pop(mark)
                mark = store._spine_top
                store.unapp_push(h)
                try:
                    return self._try_quot_lift_spine(mark, store._spine_top - mark)
                finally:
                    store.unapp_pop(mark)
            hk = _s32(recs[rec_index(head) << 2]) & _KIND_MASK
            if hk == KIND_LAMBDA:
                mark = store._spine_top
                store.unapp_push(h)
                try:
                    return self._beta_spine_buf(head, mark, store._spine_top - mark)
                finally:
                    store.unapp_pop(mark)
            if hk == KIND_PROJ or hk == KIND_LET:
                if (hk == KIND_PROJ
                        and not cheap_proj
                        and not self.tc.tracer.recording):
                    p_raw = store.field_a(head)
                    p_hd = p_raw if is_leaf(p_raw) else store.head(p_raw)
                    if (self._leaf_flags(p_hd) & _LF_DELTA) != 0:
                        mark = store._spine_top
                        store.unapp_push(h)
                        try:
                            fast = self._try_proj_app_rule(
                                p_raw, store.proj_index(head),
                                mark, store._spine_top - mark,
                            )
                            if fast != 0:
                                return fast
                        finally:
                            store.unapp_pop(mark)
                head_w = self.whnf_core(head, cheap_proj, False)
                if head_w == head:
                    return 0
                mark = store._spine_top
                store.unapp_push(h)
                try:
                    n = store._spine_top - mark
                    if (store.kind(head_w) == KIND_LAMBDA
                            and not (self.tc.tracer.recording
                                     and self.tc.tracer.writes)):
                        return self._beta_spine_buf(head_w, mark, n)
                    return store.apply_buf_rev(head_w, mark, n - 1)
                finally:
                    store.unapp_pop(mark)
            return 0
        if kind == KIND_LET:
            pair = _s32(recs[base + F_B])
            return store.instantiate(store.field_b(pair), store.field_a(pair), 0)
        if kind == KIND_PROJ:
            return self.try_proj(h, cheap_proj)
        return 0

    def whnf(self, h):
        """Weak head normal form, unfolding definitions as needed."""
        store = self.store
        if is_leaf(h):
            cached = _s32(store.leaf_whnf[leaf_index(h)])
        else:
            cached = store.memo(h, M_WHNF)
        if cached != 0:
            return cached
        return self._whnf_miss(h)

    @dont_inline
    def _whnf_miss(self, h):
        store = self.store
        tc = self.tc
        has_limits = tc.has_limits
        start = h
        while True:
            if has_limits:
                tc.tick_wall_time()
            h = self.whnf_core(h)
            if store.kind(h) == KIND_APP:
                reduced = self.try_reduce_nat(h)
                if reduced != 0:
                    h = reduced
                    continue
            unfolded = self.try_unfold_head(h)
            if unfolded == 0:
                break
            h = unfolded
        if is_leaf(start):
            store.leaf_whnf[leaf_index(start)] = _u32(h)
        else:
            store.set_memo(start, M_WHNF, h)
        return h

    def _apply_stripped_body(self, body, k, mark, n):
        """Substitute ``k`` already-stripped leading lambdas (plus any further
        leading `KIND_LAMBDA`s on ``body`` up to ``n``) with `_spine_buf[mark .. mark + n)`
        (outermost-first) and apply any leftover arguments."""
        store = self.store
        while k < n and store.kind(body) == KIND_LAMBDA:
            body = store.field_b(body)
            k += 1
        if k == 0:
            return store.apply_buf_rev(body, mark, n - 1)
        if self.tc.tracer.recording:
            j = 0
            while j < k:
                self.tc.tracer.beta()
                j += 1
        if store.loose_bvar_range(body) == 0:
            res = body
        elif is_leaf(body):
            bid = (_s32(store.leaf_meta[leaf_index(body)]) >> 1) - 1
            if bid < k:
                res = store.spine_arg(mark + n - k + bid)
            else:
                res = store.bvar(bid - k)
        elif k == 1:
            res = store.instantiate(body, store.spine_arg(mark + n - 1), 0)
        else:
            res = store.instantiate_multi_buf(body, mark + n - k, k, 0)
        return store.apply_buf_rev(res, mark, n - 1 - k)

    def try_unfold_head(self, h):
        """``h`` with its head constant unfolded one definition layer and
        the spine re-applied (beta-reducing leading lambdas when not writing
        traces), or 0 when the head isn't unfoldable."""
        store = self.store
        if not is_leaf(h):
            ri = rec_index(h)
            if (_s32(store.recs[ri << 2]) & _KIND_MASK) != KIND_APP:
                return 0
            if not self.tc.tracer.recording:
                cached = _s32(store.memos[ri * MEMO_SLOTS + M_WHNF_CORE_CHEAP])
                if (cached & _UNFOLD_TAG) != 0:
                    return cached & _UNFOLD_MASK
            res = self._try_unfold_app_miss(h)
            if res != 0 and not self.tc.tracer.recording:
                store.memos[ri * MEMO_SLOTS + M_WHNF_CORE_CHEAP] = _u32(
                    res | _UNFOLD_TAG,
                )
            return res
        if (self._leaf_flags(h) & _LF_DELTA) == 0:
            return 0
        const = store.leaves[leaf_index(h)]
        assert isinstance(const, Const)
        return self._delta_value(h, const)

    @dont_inline
    def _try_unfold_app_miss(self, h):
        store = self.store
        head = store.head(h)
        flags = self._leaf_flags(head)
        if (flags & _LF_DELTA) == 0:
            return 0
        j = leaf_index(head)
        const = store.leaves[j]
        assert isinstance(const, Const)
        if self.tc.tracer.recording and self.tc.tracer.writes:
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            if store.field_a(h) == head:
                return store.cons_app(val, store.field_b(h))
            mark = store._spine_top
            store.unapp_push(h)
            try:
                return store.apply_buf_rev(val, mark, store._spine_top - mark - 1)
            finally:
                store.unapp_pop(mark)
        if (flags & _LF_CASES) != 0:
            res = self._try_cases_unfold(h, head, const, j)
            if res != 0:
                return res
        packed = store.leaf_delta_body[j]
        if packed == 0:
            return self._try_unfold_first_use(h, head, const, j)
        if packed == _DB_SEEN_TAG:
            packed = self._delta_body(head, const, j)
        if packed < 0:
            return 0
        tag = packed >> _DB_TAG_SHIFT
        if tag != 0:
            return self._unfold_fast(h, head, const, packed, tag)
        m = packed >> 32
        body_h = packed & 0xFFFFFFFF
        if store.field_a(h) == head:
            if m == 0:
                return store.cons_app(body_h, store.field_b(h))
            if m == 1:
                if self.tc.tracer.recording:
                    self.tc.tracer.beta()
                return store.instantiate(body_h, store.field_b(h), 0)
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            if self.tc.tracer.recording:
                self.tc.tracer.beta()
            return store.instantiate(store.field_b(val), store.field_b(h), 0)
        mark = store._spine_top
        store.unapp_push(h)
        try:
            n = store._spine_top - mark
            if n >= m:
                return self._apply_stripped_body(body_h, m, mark, n)
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            return self._beta_spine_buf(val, mark, n)
        finally:
            store.unapp_pop(mark)

    @always_inline
    def _unfold_fast(self, h, head, const, packed, tag):
        """Direct delta unfold for argument-picker (`λ... => BVar(b)`) and
        structure-projection (`λ... => Proj(S, idx, BVar(b))`) definitions,
        bypassing `import_const_term` and `instantiate`."""
        if tag == 1:
            return self._unfold_fast_bvar(h, head, const, packed)
        return self._unfold_fast_proj(h, head, const, packed)

    def _apply_minor_extra(self, minor, mark, extra):
        store = self.store
        if extra == 0:
            return minor
        if store.kind(minor) == KIND_LAMBDA:
            return self._beta_spine_buf(minor, mark, extra)
        return store.apply_buf_rev(minor, mark, extra - 1)

    def _apply_minor_one(self, minor, arg, mark, extra):
        store = self.store
        if store.kind(minor) == KIND_LAMBDA:
            if extra == 0:
                if self.tc.tracer.recording:
                    self.tc.tracer.beta()
                return store.instantiate(store.field_b(minor), arg, 0)
            rmark = store._spine_top
            try:
                i = 0
                while i < extra:
                    store.spine_push(store.spine_arg(mark + i))
                    i += 1
                store.spine_push(arg)
                return self._beta_spine_buf(minor, rmark, store._spine_top - rmark)
            finally:
                store.unapp_pop(rmark)
        res = store.cons_app(minor, arg)
        return store.apply_buf_rev(res, mark, extra - 1)

    @dont_inline
    def _try_cases_unfold(self, h, head, const, j):
        """Fused delta+iota+beta for `*.casesOn`, non-recursive `*.recOn`, and
        single-scrutinee `*.match_1` wrappers: when the major premise reduces
        to a matching constructor, jump directly to its minor premise applied
        to the constructor's fields without allocating the intermediate `*.rec`
        spine or unused minor wrapper lambdas."""
        store = self.store
        tc = self.tc
        decl = store.leaf_decl[j]
        if decl is None:
            decl = self._leaf_decl(head, const)
            if decl is None:
                return 0
        dkind = decl.kind
        assert isinstance(dkind, Definition)
        cases = dkind._cases_body
        assert cases is not None and cases.m >= 0
        rec_decl = cases.rec_decl
        assert rec_decl is not None
        rec = rec_decl.kind
        assert isinstance(rec, Recursor)
        minor_bvars = cases.minor_bvars
        assert minor_bvars is not None
        mark = store._spine_top
        store.unapp_push(h)
        try:
            n = store._spine_top - mark
            if n < cases.m:
                return 0
            extra = n - cases.m
            major = self.whnf(store.spine_arg(mark + extra + cases.major_bvar))
            lit = store.litnat_leaf(major)
            if lit is not None:
                if rec_decl.name.syntactic_eq(_NAT_REC_NAME):
                    is_zero = lit.val.eq(rbigint.fromint(0))
                    rule = rec.rule_for_ctor(
                        NAT_ZERO.name if is_zero else _NAT_SUCC_NAME,
                    )
                    if rule is None or rule._simple_minor < 0:
                        return 0
                    mb = minor_bvars[rule._simple_minor]
                    if mb < 0:
                        return 0
                    if tc.tracer.recording:
                        tc.tracer.delta(const.name)
                        tc.tracer.iota(rec_decl.name)
                    minor = store.spine_arg(mark + extra + mb)
                    if is_zero:
                        return self._apply_minor_extra(minor, mark, extra)
                    pred = store.leaf_for(
                        _mk_litnat(lit.val.sub(rbigint.fromint(1))),
                    )
                    return self._apply_minor_one(minor, pred, mark, extra)
                major = store.import_term(lit.one_step_constructor())
            elif rec.k == 0:
                expanded = self._to_cnstr_when_structure(rec_decl, rec, major)
                if expanded != 0:
                    major = expanded
            cmark = store._spine_top
            ctor_head = store.unapp_push(major)
            try:
                n_ctor = store._spine_top - cmark
                if (self._leaf_flags(ctor_head) & _LF_CTOR) == 0:
                    return 0
                cj = leaf_index(ctor_head)
                ctor = store.leaves[cj]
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
                ctor_decl = store.leaf_decl[cj]
                assert ctor_decl is not None
                ctor_kind = ctor_decl.kind
                assert isinstance(ctor_kind, Constructor)
                nf = rule.num_fields
                lo = n_ctor - (ctor_kind.num_params + nf)
                hi = n_ctor - 1 - ctor_kind.num_params
                if lo < 0:
                    return 0
                if tc.tracer.recording:
                    tc.tracer.delta(const.name)
                    tc.tracer.iota(rec_decl.name)
                minor = store.spine_arg(mark + extra + mb)
                if nf == 0:
                    return self._apply_minor_extra(minor, mark, extra)
                if nf == 1:
                    return self._apply_minor_one(
                        minor, store.spine_arg(cmark + hi), mark, extra,
                    )
                if store.kind(minor) == KIND_LAMBDA:
                    rmark = store._spine_top
                    i = 0
                    while i < extra:
                        store.spine_push(store.spine_arg(mark + i))
                        i += 1
                    i = lo
                    while i <= hi:
                        store.spine_push(store.spine_arg(cmark + i))
                        i += 1
                    return self._beta_spine_buf(
                        minor, rmark, store._spine_top - rmark,
                    )
                res = minor
                i = hi
                while i >= lo:
                    res = store.cons_app(res, store.spine_arg(cmark + i))
                    i -= 1
                return store.apply_buf_rev(res, mark, extra - 1)
            finally:
                store.unapp_pop(cmark)
        finally:
            store.unapp_pop(mark)

    def _encode_fast_delta(self, m, cur):
        """Pack an argument-picker (`_DB_BVAR_TAG`) or structure-projection
        (`_DB_PROJ_TAG`) lambda body, or return 0 if neither matches."""
        if m <= 0:
            return 0
        if isinstance(cur, BVar):
            bid = cur.id
            if 0 <= bid < m and m < (1 << 28):
                return _DB_BVAR_TAG | (m << 32) | bid
        elif isinstance(cur, Proj) and m < 256:
            inner = cur.struct_expr
            if isinstance(inner, BVar):
                bid = inner.id
                if 0 <= bid < m:
                    store = self.store
                    name_id = store._name_index(cur.struct_name)
                    proj_packed = store._proj_pack(name_id, cur.field_index)
                    if name_id < (1 << 20) and proj_packed < (1 << 24):
                        return (
                            _DB_PROJ_TAG
                            | (m << 52)
                            | (bid << 44)
                            | (name_id << 24)
                            | proj_packed
                        )
        return 0

    @dont_inline
    def _try_unfold_first_use(self, h, head, const, j):
        """First-use delta unfold of ``h = head args``: when ``head`` has
        leading lambdas and a BVar-bearing body, fuse level+argument
        substitution directly on the AST (`import_const_subst_buf`) and mark
        `leaf_delta_body[j] = _DB_SEEN_TAG` so single-use definitions (~40-55%
        of `_delta_body` records) never allocate throwaway BVar records, while
        a second unfold promotes the stripped body into `TermStore`."""
        store = self.store
        if _si32(store.leaf_delta[j]) > 0:
            packed = self._delta_body(head, const, j)
        else:
            decl = self._leaf_decl(head, const)
            if decl is None or not isinstance(decl.kind, Definition):
                store.leaf_delta_body[j] = -1
                return 0
            target = decl.kind.get_delta_reduce_target()
            if target is None:
                store.leaf_delta_body[j] = -1
                return 0
            m = 0
            cur = target
            while isinstance(cur, Lambda):
                cur = cur.body
                m += 1
            fast_packed = self._encode_fast_delta(m, cur)
            if fast_packed != 0:
                if self.tc.tracer.recording:
                    self.tc.tracer.delta(const.name)
                store.leaf_delta_body[j] = fast_packed
                return self._unfold_fast(
                    h, head, const, fast_packed, fast_packed >> _DB_TAG_SHIFT,
                )
            if (m >= 2 and isinstance(cur, App)
                    and (_s32(store.leaf_head_kind[j]) & _LF_CASES) == 0):
                dkind = decl.kind
                assert isinstance(dkind, Definition)
                cases = dkind._cases_body
                if cases is None:
                    cases = init_cases_body(dkind, self.tc.declarations)
                if cases.m >= 0:
                    store.leaf_head_kind[j] = _u32(
                        _s32(store.leaf_head_kind[j]) | _LF_CASES,
                    )
                    res = self._try_cases_unfold(h, head, const, j)
                    if res != 0:
                        return res
            if m > 0 and cur.loose_bvar_range() > 0:
                if store.field_a(h) == head:
                    store.leaf_delta_body[j] = _DB_SEEN_TAG
                    if self.tc.tracer.recording:
                        self.tc.tracer.delta(const.name)
                        self.tc.tracer.beta()
                    assert isinstance(target, Lambda)
                    cur1 = cur if m == 1 else target.body
                    sm = store._spine_top
                    store.spine_push(store.field_b(h))
                    try:
                        return store.import_const_subst_buf(const, decl, cur1, sm, 1)
                    finally:
                        store.unapp_pop(sm)
                mark = store._spine_top
                store.unapp_push(h)
                try:
                    n = store._spine_top - mark
                    store.leaf_delta_body[j] = _DB_SEEN_TAG
                    if n >= m:
                        if self.tc.tracer.recording:
                            self.tc.tracer.delta(const.name)
                            k = 0
                            while k < m:
                                self.tc.tracer.beta()
                                k += 1
                        res = store.import_const_subst_buf(
                            const, decl, cur, mark + n - m, m,
                        )
                        if n > m and store.kind(res) == KIND_LAMBDA:
                            return self._beta_spine_buf(res, mark, n - m)
                        return store.apply_buf_rev(res, mark, n - 1 - m)
                    if self.tc.tracer.recording:
                        self.tc.tracer.delta(const.name)
                        k = 0
                        while k < n:
                            self.tc.tracer.beta()
                            k += 1
                    cur_n = target
                    k = 0
                    while k < n:
                        assert isinstance(cur_n, Lambda)
                        cur_n = cur_n.body
                        k += 1
                    return store.import_const_subst_buf(const, decl, cur_n, mark, n)
                finally:
                    store.unapp_pop(mark)
            if self.tc.tracer.recording:
                self.tc.tracer.delta(const.name)
            body_h = store.import_const_term(const, decl, cur)
            if m == 0:
                store.leaf_delta[j] = _i32(body_h)
            packed = (m << 32) | body_h
            store.leaf_delta_body[j] = packed
        if packed < 0:
            return 0
        tag = packed >> _DB_TAG_SHIFT
        if tag != 0:
            return self._unfold_fast(h, head, const, packed, tag)
        m = packed >> 32
        body_h = packed & 0xFFFFFFFF
        if store.field_a(h) == head:
            if m == 0:
                return store.cons_app(body_h, store.field_b(h))
            if m == 1:
                if self.tc.tracer.recording:
                    self.tc.tracer.beta()
                return store.instantiate(body_h, store.field_b(h), 0)
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            if self.tc.tracer.recording:
                self.tc.tracer.beta()
            return store.instantiate(store.field_b(val), store.field_b(h), 0)
        mark = store._spine_top
        store.unapp_push(h)
        try:
            n = store._spine_top - mark
            if n >= m:
                return self._apply_stripped_body(body_h, m, mark, n)
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            return self._beta_spine_buf(val, mark, n)
        finally:
            store.unapp_pop(mark)

    @dont_inline
    def _delta_body(self, head, const, j):
        """Peel leading `Lambda` binders from a definition's value before
        importing so fully-applied delta unfolds never import discarded binder
        domain types, and encode argument-picker / projection wrappers directly."""
        store = self.store
        cached_val = _si32(store.leaf_delta[j])
        if cached_val > 0:
            m = 0
            cur_h = cached_val
            while store.kind(cur_h) == KIND_LAMBDA:
                cur_h = store.field_b(cur_h)
                m += 1
            packed = (m << 32) | cur_h
            store.leaf_delta_body[j] = packed
            return packed
        decl = self._leaf_decl(head, const)
        if decl is None or not isinstance(decl.kind, Definition):
            store.leaf_delta_body[j] = -1
            return -1
        target = decl.kind.get_delta_reduce_target()
        if target is None:
            store.leaf_delta_body[j] = -1
            return -1
        if self.tc.tracer.recording and store.leaf_delta_body[j] == 0:
            self.tc.tracer.delta(const.name)
        m = 0
        cur = target
        while isinstance(cur, Lambda):
            cur = cur.body
            m += 1
        fast_packed = self._encode_fast_delta(m, cur)
        if fast_packed != 0:
            store.leaf_delta_body[j] = fast_packed
            return fast_packed
        body_h = store.import_const_term(const, decl, cur)
        if m == 0:
            store.leaf_delta[j] = _i32(body_h)
        packed = (m << 32) | body_h
        store.leaf_delta_body[j] = packed
        return packed

    def _delta_value(self, head, const):
        store = self.store
        j = leaf_index(head)
        cached = _si32(store.leaf_delta[j])
        if cached != 0:
            return cached if cached > 0 else 0
        decl = self._leaf_decl(head, const)
        val = 0
        if decl is not None and isinstance(decl.kind, Definition):
            target = decl.kind.get_delta_reduce_target()
            if target is not None:
                if self.tc.tracer.recording and store.leaf_delta_body[j] == 0:
                    self.tc.tracer.delta(const.name)
                val = store.import_const_term(const, decl, target)
        store.leaf_delta[j] = _i32(val if val > 0 else -1)
        return val

    def _whnf_nat_arg(self, arg):
        """Evaluate an argument of a native Nat binary op to WHNF, using the
        meta-traced evaluator for closed non-literal terms."""
        store = self.store
        if store.litnat_leaf(arg) is not None or arg == self.h_nat_zero:
            return arg
        if not self.tc.tracer.recording:
            if is_leaf(arg):
                cached = _s32(store.leaf_whnf[leaf_index(arg)])
                if cached != 0:
                    return cached
                if (self._leaf_flags(arg) & _LF_DELTA) != 0:
                    ev = eval_closed_scalar(self, arg)
                    if ev != 0:
                        store.leaf_whnf[leaf_index(arg)] = _u32(ev)
                        return ev
            elif not store.has_fvar(arg) and store.loose_bvar_range(arg) == 0:
                cached = store.memo(arg, M_WHNF)
                if cached != 0:
                    return cached
                if store.kind(arg) == KIND_APP:
                    cheap = self.try_reduce_nat_cheap(arg)
                    if cheap != 0:
                        store.set_memo(arg, M_WHNF, cheap)
                        return cheap
                ev = eval_closed_scalar(self, arg)
                if ev != 0:
                    store.set_memo(arg, M_WHNF, ev)
                    return ev
        return self.whnf(arg)

    def _is_nat_zero(self, h):
        if not is_leaf(h):
            return False
        if (self._leaf_flags(h) & _LF_NAT_ZERO) != 0:
            return True
        lit = self.store.litnat_leaf(h)
        if lit is not None:
            return lit.val.eq(rbigint.fromint(0))
        return False

    def _nat_succ_pred(self, h):
        """The predecessor of a syntactic `Nat.succ pred` / non-zero
        literal, or 0."""
        store = self.store
        if is_leaf(h):
            lit = store.litnat_leaf(h)
            if lit is not None:
                if lit.val.eq(rbigint.fromint(0)):
                    return 0
                return store.leaf_for(_mk_litnat(lit.val.sub(rbigint.fromint(1))))
            return 0
        if store.kind(h) == KIND_APP:
            if (self._leaf_flags(store.field_a(h)) & _LF_NAT_SUCC) != 0:
                return store.field_b(h)
        return 0

    def _try_quot_lift_spine(self, mark, n):
        """``Quot.lift α r β f h (Quot.mk r a) extra... ⇒ f a extra...``, or 0."""
        store = self.store
        if n < 6:
            return 0
        mk = self.whnf(store.spine_arg(mark + n - 6))
        mk_mark = store._spine_top
        mk_head = store.unapp_push(mk)
        try:
            if ((store._spine_top - mk_mark) != 3
                    or (self._leaf_flags(mk_head) & _LF_QUOT_MK) == 0):
                return 0
            a = store.spine_arg(mk_mark)
        finally:
            store.unapp_pop(mk_mark)
        res = store.cons_app(store.spine_arg(mark + n - 4), a)
        return store.apply_buf_rev(res, mark, n - 7)

    def _try_iota_spine(self, h, target, const, decl, rec, mark, n_args):
        """One recursor iota step on ``target`` applied to
        `_spine_buf[mark .. mark + n_args)` (outermost-first), or 0."""
        store = self.store
        tc = self.tc
        skip = rec.num_params + rec.num_indices + rec.num_minors + rec.num_motives
        major_idx = n_args - 1 - skip
        if major_idx < 0:
            return 0

        # `Nat.rec motive zero succ (literal N)` in one step.
        if const.name.syntactic_eq(_NAT_REC_NAME):
            lit = store.litnat_leaf(store.spine_arg(mark + major_idx))
            if lit is not None:
                if tc.tracer.recording:
                    tc.tracer.iota(const.name)
                succ_case = store.spine_arg(mark + major_idx + 1)
                zero_case = store.spine_arg(mark + major_idx + 2)
                if lit.val.eq(rbigint.fromint(0)):
                    if major_idx == 0:
                        return zero_case
                    if (store.kind(zero_case) == KIND_LAMBDA
                            and not (tc.tracer.recording and tc.tracer.writes)):
                        return self._beta_spine_buf(zero_case, mark, major_idx)
                    return store.apply_buf_rev(zero_case, mark, major_idx - 1)
                pred = store.leaf_for(
                    _mk_litnat(lit.val.sub(rbigint.fromint(1))),
                )
                rec_prefix = store.field_a(h)
                step = major_idx
                while step > 0:
                    rec_prefix = store.field_a(rec_prefix)
                    step -= 1
                rec_at_pred = store.cons_app(rec_prefix, pred)
                if (store.kind(succ_case) == KIND_LAMBDA
                        and not (tc.tracer.recording and tc.tracer.writes)):
                    rmark = store._spine_top
                    try:
                        i = 0
                        while i < major_idx:
                            store.spine_push(store.spine_arg(mark + i))
                            i += 1
                        store.spine_push(rec_at_pred)
                        store.spine_push(pred)
                        return self._beta_spine_buf(
                            succ_case, rmark, store._spine_top - rmark,
                        )
                    finally:
                        store.unapp_pop(rmark)
                res = store.cons_app(
                    store.cons_app(succ_case, pred), rec_at_pred,
                )
                return store.apply_buf_rev(res, mark, major_idx - 1)

        major = self.whnf(store.spine_arg(mark + major_idx))

        if rec.k == 1:
            major = self._to_cnstr_when_k(rec, mark, n_args, major)
            if major == 0:
                return 0

        lit = store.litnat_leaf(major)
        if lit is not None:
            major = store.import_term(lit.one_step_constructor())
        elif rec.k == 0:
            expanded = self._to_cnstr_when_structure(decl, rec, major)
            if expanded != 0:
                major = expanded

        cmark = store._spine_top
        ctor_head = store.unapp_push(major)
        try:
            n_ctor = store._spine_top - cmark
            if (self._leaf_flags(ctor_head) & _LF_CTOR) == 0:
                return 0
            cj = leaf_index(ctor_head)
            ctor = store.leaves[cj]
            assert isinstance(ctor, Const)
            rule = rec.rule_for_ctor(ctor.name)
            if rule is None:
                return 0
            ctor_decl = store.leaf_decl[cj]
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
            )
            if sminor >= 0 and lo >= 0:
                if tc.tracer.recording:
                    tc.tracer.iota(const.name)
                    expected = total + nf
                    j = 0
                    while j < expected:
                        tc.tracer.beta()
                        j += 1
                minor = store.spine_arg(
                    mark + n_args - 1 - (rec.num_params + rec.num_motives + sminor),
                )
                rec_fields = rule._rec_fields
                if rec_fields is None:
                    if nf == 0:
                        if major_idx == 0:
                            return minor
                        if (store.kind(minor) == KIND_LAMBDA
                                and not (tc.tracer.recording and tc.tracer.writes)):
                            return self._beta_spine_buf(minor, mark, major_idx)
                        return store.apply_buf_rev(minor, mark, major_idx - 1)
                    if (store.kind(minor) == KIND_LAMBDA
                            and not (tc.tracer.recording and tc.tracer.writes)):
                        if nf == 1 and major_idx == 0:
                            if tc.tracer.recording:
                                tc.tracer.beta()
                            return store.instantiate(
                                store.field_b(minor), store.spine_arg(cmark + hi), 0,
                            )
                        rmark = store._spine_top
                        i = 0
                        while i < major_idx:
                            store.spine_push(store.spine_arg(mark + i))
                            i += 1
                        i = lo
                        while i <= hi:
                            store.spine_push(store.spine_arg(cmark + i))
                            i += 1
                        return self._beta_spine_buf(
                            minor, rmark, store._spine_top - rmark,
                        )
                    res = minor
                    i = hi
                    while i >= lo:
                        res = store.cons_app(res, store.spine_arg(cmark + i))
                        i -= 1
                    return store.apply_buf_rev(res, mark, major_idx - 1)
                # Standard non-indexed recursive rule (e.g. List.cons, Nat.succ,
                # Poly.add, Expr.add): reuse `rec_prefix` directly from `h`!
                rec_prefix = store.field_a(h)
                step = major_idx
                while step > 0:
                    rec_prefix = store.field_a(rec_prefix)
                    step -= 1
                nr = len(rec_fields)
                if (store.kind(minor) == KIND_LAMBDA
                        and not (tc.tracer.recording and tc.tracer.writes)):
                    rmark = store._spine_top
                    i = 0
                    while i < major_idx:
                        store.spine_push(store.spine_arg(mark + i))
                        i += 1
                    j = nr - 1
                    while j >= 0:
                        ih = store.cons_app(
                            rec_prefix, store.spine_arg(cmark + hi - rec_fields[j]),
                        )
                        store.spine_push(ih)
                        j -= 1
                    i = lo
                    while i <= hi:
                        store.spine_push(store.spine_arg(cmark + i))
                        i += 1
                    return self._beta_spine_buf(
                        minor, rmark, store._spine_top - rmark,
                    )
                res = minor
                i = hi
                while i >= lo:
                    res = store.cons_app(res, store.spine_arg(cmark + i))
                    i -= 1
                j = 0
                while j < nr:
                    ih = store.cons_app(
                        rec_prefix, store.spine_arg(cmark + hi - rec_fields[j]),
                    )
                    res = store.cons_app(res, ih)
                    j += 1
                return store.apply_buf_rev(res, mark, major_idx - 1)

            packed = self._rule_rhs_stripped(
                target, const, ctor_head, rule, total + nf,
            )
            if tc.tracer.recording:
                tc.tracer.iota(const.name)

            # Push rhs args onto `_spine_buf` outermost-first (extra args,
            # ctor fields, then params/motives/minors) so `_apply_stripped_body`
            # substitutes the stripped lambdas in one zero-allocation pass.
            rmark = store._spine_top
            i = 0
            while i < major_idx:
                store.spine_push(store.spine_arg(mark + i))
                i += 1
            if lo < 0:
                return 0
            i = lo
            while i <= hi:
                store.spine_push(store.spine_arg(cmark + i))
                i += 1
            i = n_args - total
            while i < n_args:
                store.spine_push(store.spine_arg(mark + i))
                i += 1
            m = store._spine_top - rmark
            k = packed >> 32
            body_h = packed & 0xFFFFFFFF
            if m >= k:
                return self._apply_stripped_body(body_h, k, rmark, m)
            decl = self._leaf_decl(target, const)
            if decl is None:
                decl = get_decl(tc.declarations, const.name)
            rhs = store.import_const_term(const, decl, rule.rhs)
            return self._beta_spine_buf(rhs, rmark, m)
        finally:
            store.unapp_pop(cmark)

    def _rule_rhs_stripped(self, target, const, ctor_head, rule, max_strip):
        key = ((leaf_index(target) + 1) << 30) | leaf_index(ctor_head)
        packed = self._rule_memo.get(key, 0)
        if packed != 0:
            return packed
        decl = self._leaf_decl(target, const)
        if decl is None:
            decl = get_decl(self.tc.declarations, const.name)
        k = 0
        cur = rule.rhs
        while k < max_strip and isinstance(cur, Lambda):
            cur = cur.body
            k += 1
        body_h = self.store.import_const_term(const, decl, cur)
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
        store = self.store
        tc = self.tc
        tracer = tc.tracer
        old_ty = self.whnf(self.infer(major, False))
        old_const = store.const_leaf(store.head(old_ty))
        if old_const is None:
            if tracer.recording:
                tracer.klike(KLIKE_BAIL_HEAD)
            return 0
        if len(rec.all) != 1:
            if tracer.recording:
                tracer.klike(KLIKE_BAIL_MUTUAL)
            return 0
        if not old_const.name.syntactic_eq(rec.all[0]):
            if tracer.recording:
                tracer.klike(KLIKE_BAIL_HEAD)
            return 0
        ind_kind = get_decl(tc.declarations, rec.all[0]).kind
        assert isinstance(ind_kind, Inductive)
        if len(ind_kind.ctor_names) != 1:
            if tracer.recording:
                tracer.klike(KLIKE_BAIL_CTORS)
            return 0
        ctor_decl = get_decl(tc.declarations, ind_kind.ctor_names[0])
        if len(old_const.levels) != len(ctor_decl.levels):
            if tracer.recording:
                tracer.klike(KLIKE_BAIL_HEAD)
            return 0
        ctor_kind = ctor_decl.kind
        assert isinstance(ctor_kind, Constructor)
        ctor = store.leaf_for(ctor_decl.name.const(old_const.levels))
        i = n - 1
        stop = n - 1 - ctor_kind.num_params
        while i > stop and i >= 0:
            ctor = store.cons_app(ctor, store.spine_arg(mark + i))
            i -= 1
        new_ty = self.infer(ctor, False)
        if not self.def_eq(old_ty, new_ty):
            if tracer.recording:
                tracer.klike(KLIKE_BAIL_DEFEQ)
            return 0
        if tracer.recording:
            tracer.klike(KLIKE_FIRED)
        return ctor

    def _to_cnstr_when_structure(self, rec_decl, rec, major):
        """
        A stuck major of non-recursive-structure type, eta-expanded to
        its constructor applied to its projections so the rule can
        fire; 0 when that doesn't apply.
        """
        store = self.store
        tc = self.tc
        induct_name = rec.major_induct_name(rec_decl.type)
        if induct_name is None:
            return 0
        ind_decl = find_decl(tc.declarations, induct_name)
        if ind_decl is None:
            return 0
        ind = ind_decl.kind
        if not isinstance(ind, Inductive):
            return 0
        if not ind.is_non_recursive_structure():
            return 0
        head_const = store.const_leaf(store.head(major))
        if head_const is not None:
            head_decl = find_decl(tc.declarations, head_const.name)
            if head_decl is not None and head_decl.kind.is_constructor():
                return 0
        e_type = self.whnf(self.infer(major, False))
        if len(rec_decl.levels) <= len(ind_decl.levels) and self._is_prop(e_type, False):
            return 0
        type_head, type_args = store.unapp(e_type)
        type_const = store.const_leaf(type_head)
        if type_const is None:
            return 0
        if not type_const.name.syntactic_eq(induct_name):
            return 0
        ctor_decl = constructor_decls(ind, tc.declarations)[0]
        ctor_kind = ctor_decl.kind
        assert isinstance(ctor_kind, Constructor)
        num_params = ctor_kind.num_params
        n = len(type_args)
        if n != num_params:
            return 0
        result = store.leaf_for(ctor_decl.name.const(type_const.levels))
        i = n - 1
        stop = n - 1 - num_params
        while i > stop:
            result = store.cons_app(result, type_args[i])
            i -= 1
        for i in range(ctor_kind.num_fields):
            result = store.cons_app(
                result, store.proj(induct_name, i, major),
            )
        return result


def _install_nat_reducers(machine_cls):
    """Import-time factory installing `_nat_value`, `_nat_value_cheap`,
    `try_reduce_nat`, and `try_reduce_nat_cheap` onto `Machine`."""
    def _make_nat_value(eval_succ):
        def _fn(self, h):
            store = self.store
            succs = 0
            while True:
                if is_leaf(h):
                    if (self._leaf_flags(h) & _LF_NAT_ZERO) != 0:
                        return rbigint.fromint(succs)
                    lit = store.litnat_leaf(h)
                    if lit is not None:
                        return lit.val.add(rbigint.fromint(succs))
                    return None
                if store.kind(h) == KIND_APP:
                    if (self._leaf_flags(store.field_a(h)) & _LF_NAT_SUCC) != 0:
                        succs += 1
                        h = store.field_b(h)
                        if eval_succ:
                            h = self.whnf(h)
                        continue
                return None
        _fn.__name__ = "_nat_value" if eval_succ else "_nat_value_cheap"
        return _fn

    def _make_try_reduce(eval_args):
        def _fn(self, h):
            store = self.store
            fn = store.field_a(h)
            if store.kind(fn) != KIND_APP:
                return 0
            head = store.field_a(fn)
            if (self._leaf_flags(head) & _LF_NAT_BINOP) == 0:
                return 0
            const = store.leaves[leaf_index(head)]
            assert isinstance(const, Const)
            if eval_args:
                v1 = self._nat_value(self._whnf_nat_arg(store.field_b(fn)))
            else:
                v1 = self._nat_value_cheap(store.field_b(fn))
            if v1 is None:
                return 0
            if eval_args:
                v2 = self._nat_value(self._whnf_nat_arg(store.field_b(h)))
            else:
                v2 = self._nat_value_cheap(store.field_b(h))
            if v2 is None:
                return 0
            result = nat_binop_value(const.name, v1, v2)
            if result is None:
                return 0
            if self.tc.tracer.recording:
                self.tc.tracer.nat_reduce(const.name)
            return store.leaf_for(result)
        _fn.__name__ = "try_reduce_nat" if eval_args else "try_reduce_nat_cheap"
        return _fn

    machine_cls._nat_value = _make_nat_value(True)
    machine_cls._nat_value_cheap = _make_nat_value(False)
    machine_cls.try_reduce_nat = _make_try_reduce(True)
    machine_cls.try_reduce_nat_cheap = _make_try_reduce(False)


def _install_unfold_fast(machine_cls):
    """Import-time factory installing `_unfold_fast_bvar` (`is_proj=False`)
    and `_unfold_fast_proj` (`is_proj=True`) onto `Machine`."""
    def _make(is_proj):
        @dont_inline
        def _fn(self, h, head, const, packed):
            store = self.store
            if not is_proj:
                m = (packed >> 32) & 0xFFFFFFF
                b = packed & 0xFFFFFFFF
                name_id = 0
                proj_packed = 0
            else:
                m = (packed >> 52) & 0xFF
                b = (packed >> 44) & 0xFF
                name_id = (packed >> 24) & 0xFFFFF
                proj_packed = packed & 0xFFFFFF
            fn = store.field_a(h)
            if m == 2 and store.kind(fn) == KIND_APP and store.field_a(fn) == head:
                if self.tc.tracer.recording:
                    self.tc.tracer.beta()
                    self.tc.tracer.beta()
                arg = store.field_b(h) if b == 0 else store.field_b(fn)
                if not is_proj:
                    return arg
                return store._cons_general(KIND_PROJ, arg, proj_packed, name_id)
            if m == 1 and fn == head:
                if self.tc.tracer.recording:
                    self.tc.tracer.beta()
                arg = store.field_b(h)
                if not is_proj:
                    return arg
                return store._cons_general(KIND_PROJ, arg, proj_packed, name_id)
            mark = store._spine_top
            store.unapp_push(h)
            try:
                n = store._spine_top - mark
                if n >= m:
                    if self.tc.tracer.recording:
                        k = 0
                        while k < m:
                            self.tc.tracer.beta()
                            k += 1
                    arg = store.spine_arg(mark + n - m + b)
                    if not is_proj:
                        if n > m and store.kind(arg) == KIND_LAMBDA:
                            return self._beta_spine_buf(arg, mark, n - m)
                        return store.apply_buf_rev(arg, mark, n - 1 - m)
                    if not self.tc.tracer.recording:
                        arg_hd = arg if is_leaf(arg) else store.head(arg)
                        if (self._leaf_flags(arg_hd) & _LF_DELTA) != 0:
                            fast = self._try_proj_app_rule(
                                arg, store.proj_index_from_packed(proj_packed),
                                mark, n - m,
                            )
                            if fast != 0:
                                return fast
                    res = store._cons_general(KIND_PROJ, arg, proj_packed, name_id)
                    return store.apply_buf_rev(res, mark, n - 1 - m)
                val = self._delta_value(head, const)
                if val == 0:
                    return 0
                return self._beta_spine_buf(val, mark, n)
            finally:
                store.unapp_pop(mark)
        _fn.__name__ = "_unfold_fast_proj" if is_proj else "_unfold_fast_bvar"
        return _fn

    machine_cls._unfold_fast_bvar = _make(False)
    machine_cls._unfold_fast_proj = _make(True)
