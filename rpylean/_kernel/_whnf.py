"""
Weak-head normal form, beta/delta reduction mixin, and fast-unfold factory
for `KernelChecker`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline

from rpylean._env._analyses import init_cases_body
from rpylean._objects._dag import (
    DAG_APP,
    DAG_BVAR,
    DAG_LAM,
    DAG_LBR_SHIFT,
    DAG_PROJ,
    DAG_TAG_MASK,
)
from rpylean.objects import (
    Const,
    Definition,
    Recursor,
)

from rpylean._kernel._ll import (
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
    _LF_DELTA,
    _LF_QUOT_LIFT,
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
    """Core WHNF loop, beta spine, and delta unfolding for `KernelChecker`."""

    # ---- whnf ------------------------------------------------------------

    @dont_inline
    def _trace_whnf_leaf(self, h):
        if self.tracer.writes:
            self.tracer.whnf_step(self.export_expr(h), self.declarations)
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
            if traced and self.def_eq_hooked:
                return self._trace_whnf_leaf(h)
            return h
        arena = self.arena
        slot = M_WHNF_CORE_CHEAP if cheap_proj else M_WHNF_CORE
        memos = arena.memos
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
        arena = self.arena
        has_limits = self.has_limits
        tracer = self.tracer
        recording = traced and tracer.recording
        writes = recording and tracer.writes
        start = h
        while True:
            if has_limits:
                self.tick_wall_time()
            if recording:
                if writes:
                    tracer.whnf_step(self.export_expr(h), self.declarations)
                else:
                    tracer.counted_whnf_step()
            next = self._whnf_core_step(h, cheap_proj)
            if next == 0:
                break
            h = next
            if not writes:
                if is_leaf(h):
                    break
                cached = arena.memo(h, slot)
                if cached != 0:
                    if (cached & _UNFOLD_TAG) != 0:
                        break
                    h = cached
                    break
        arena.set_memo(start, slot, h)
        return h

    def _beta_spine_buf(self, head, mark, n):
        """Multi-arg beta-reduce a leading `KIND_LAMBDA` telescope ``head``
        applied to `_spine_buf[mark .. mark + n)` (outermost-first) in a single
        substitution pass without allocating argument lists."""
        arena = self.arena
        k = 0
        body = head
        while k < n and arena.kind(body) == KIND_LAMBDA:
            body = arena.field_b(body)
            k += 1
        if k == 0:
            return arena.apply_buf_rev(body, mark, n - 1)
        if self.tracer.recording:
            j = 0
            while j < k:
                self.tracer.beta()
                j += 1
        if arena.loose_bvar_range(body) == 0:
            res = body
        elif is_leaf(body):
            bid = (_s32(arena.leaf_meta[leaf_index(body)]) >> 1) - 1
            if bid < k:
                res = arena.spine_arg(mark + n - k + bid)
            else:
                res = arena.bvar(bid - k)
        elif k == 1:
            res = arena.instantiate(body, arena.spine_arg(mark + n - 1), 0)
        else:
            res = arena.instantiate_multi_buf(body, mark + n - k, k, 0)
        return arena.apply_buf_rev(res, mark, n - 1 - k)

    @dont_inline
    def _whnf_app_leaf_reduce(self, h, head, flags):
        arena = self.arena
        if (flags & _LF_RECURSOR) != 0:
            j = leaf_index(head)
            const = arena.leaves[j]
            assert isinstance(const, Const)
            decl = arena.leaf_decl[j]
            assert decl is not None
            dkind = decl.kind
            assert isinstance(dkind, Recursor)
            mark = arena._spine_top
            arena.unapp_push(h)
            try:
                return self._try_iota_spine(
                    h, head, const, decl, dkind, mark, arena._spine_top - mark,
                )
            finally:
                arena.unapp_pop(mark)
        mark = arena._spine_top
        arena.unapp_push(h)
        try:
            return self._try_quot_lift_spine(mark, arena._spine_top - mark)
        finally:
            arena.unapp_pop(mark)

    @dont_inline
    def _whnf_app_nonleaf_head(self, h, head, hk, cheap_proj):
        arena = self.arena
        if hk == KIND_LAMBDA:
            mark = arena._spine_top
            arena.unapp_push(h)
            try:
                return self._beta_spine_buf(head, mark, arena._spine_top - mark)
            finally:
                arena.unapp_pop(mark)
        if (hk == KIND_PROJ
                and not cheap_proj
                and not self.tracer.recording):
            p_raw = arena.field_a(head)
            p_hd = p_raw if is_leaf(p_raw) else arena.head(p_raw)
            if (self._leaf_flags(p_hd) & _LF_DELTA) != 0:
                mark = arena._spine_top
                arena.unapp_push(h)
                try:
                    fast = self._try_proj_app_rule(
                        p_raw, arena.proj_index(head),
                        mark, arena._spine_top - mark,
                    )
                    if fast != 0:
                        return fast
                finally:
                    arena.unapp_pop(mark)
        head_w = self.whnf_core(head, cheap_proj, False)
        if head_w == head:
            return 0
        mark = arena._spine_top
        arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            if (arena.kind(head_w) == KIND_LAMBDA
                    and not (self.tracer.recording
                             and self.tracer.writes)):
                return self._beta_spine_buf(head_w, mark, n)
            return arena.apply_buf_rev(head_w, mark, n - 1)
        finally:
            arena.unapp_pop(mark)

    def _whnf_core_step(self, h, cheap_proj):
        """One whnf_core step of ``h``, or 0 when there is none."""
        if is_leaf(h):
            return 0
        arena = self.arena
        recs = arena.recs
        base = rec_index(h) << 2
        kind = _s32(recs[base]) & _KIND_MASK
        if kind == KIND_APP:
            fn = _s32(recs[base + F_A])
            if (fn & 1) == 0:
                fbase = rec_index(fn) << 2
                fk = _s32(recs[fbase]) & _KIND_MASK
                if fk == KIND_LAMBDA:
                    if self.tracer.recording:
                        self.tracer.beta()
                    return arena.instantiate(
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
                return self._whnf_app_leaf_reduce(h, head, flags)
            hk = _s32(recs[rec_index(head) << 2]) & _KIND_MASK
            if hk == KIND_LAMBDA or hk == KIND_PROJ or hk == KIND_LET:
                return self._whnf_app_nonleaf_head(h, head, hk, cheap_proj)
            return 0
        if kind == KIND_LET:
            pair = _s32(recs[base + F_B])
            return arena.instantiate(arena.field_b(pair), arena.field_a(pair), 0)
        if kind == KIND_PROJ:
            return self.try_proj(h, cheap_proj)
        return 0

    def whnf(self, h):
        """Weak head normal form, unfolding definitions as needed."""
        arena = self.arena
        if is_leaf(h):
            cached = _s32(arena.leaf_whnf[leaf_index(h)])
        else:
            cached = arena.memo(h, M_WHNF)
        if cached != 0:
            return cached
        return self._whnf_miss(h)

    @dont_inline
    def _whnf_miss(self, h):
        arena = self.arena
        has_limits = self.has_limits
        start = h
        while True:
            if has_limits:
                self.tick_wall_time()
            h = self.whnf_core(h)
            if arena.kind(h) == KIND_APP:
                reduced = self.try_reduce_nat(h)
                if reduced != 0:
                    h = reduced
                    continue
            unfolded = self.try_unfold_head(h)
            if unfolded == 0:
                break
            h = unfolded
        if is_leaf(start):
            arena.leaf_whnf[leaf_index(start)] = _u32(h)
        else:
            arena.set_memo(start, M_WHNF, h)
        return h

    def _apply_stripped_body(self, body, k, mark, n):
        """Substitute ``k`` already-stripped leading lambdas (plus any further
        leading `KIND_LAMBDA`s on ``body`` up to ``n``) with `_spine_buf[mark .. mark + n)`
        (outermost-first) and apply any leftover arguments."""
        arena = self.arena
        while k < n and arena.kind(body) == KIND_LAMBDA:
            body = arena.field_b(body)
            k += 1
        if k == 0:
            return arena.apply_buf_rev(body, mark, n - 1)
        if self.tracer.recording:
            j = 0
            while j < k:
                self.tracer.beta()
                j += 1
        if arena.loose_bvar_range(body) == 0:
            res = body
        elif is_leaf(body):
            bid = (_s32(arena.leaf_meta[leaf_index(body)]) >> 1) - 1
            if bid < k:
                res = arena.spine_arg(mark + n - k + bid)
            else:
                res = arena.bvar(bid - k)
        elif k == 1:
            res = arena.instantiate(body, arena.spine_arg(mark + n - 1), 0)
        else:
            res = arena.instantiate_multi_buf(body, mark + n - k, k, 0)
        return arena.apply_buf_rev(res, mark, n - 1 - k)

    def try_unfold_head(self, h):
        """``h`` with its head constant unfolded one definition layer and
        the spine re-applied (beta-reducing leading lambdas when not writing
        traces), or 0 when the head isn't unfoldable."""
        arena = self.arena
        if not is_leaf(h):
            ri = rec_index(h)
            if (_s32(arena.recs[ri << 2]) & _KIND_MASK) != KIND_APP:
                return 0
            if not self.tracer.recording:
                cached = _s32(arena.memos[ri * MEMO_SLOTS + M_WHNF_CORE_CHEAP])
                if (cached & _UNFOLD_TAG) != 0:
                    return cached & _UNFOLD_MASK
            res = self._try_unfold_app_miss(h)
            if res != 0 and not self.tracer.recording:
                arena.memos[ri * MEMO_SLOTS + M_WHNF_CORE_CHEAP] = _u32(
                    res | _UNFOLD_TAG,
                )
            return res
        if (self._leaf_flags(h) & _LF_DELTA) == 0:
            return 0
        const = arena.leaves[leaf_index(h)]
        assert isinstance(const, Const)
        return self._delta_value(h, const)

    @dont_inline
    def _try_unfold_app_miss(self, h):
        arena = self.arena
        head = arena.head(h)
        flags = self._leaf_flags(head)
        if (flags & _LF_DELTA) == 0:
            return 0
        j = leaf_index(head)
        const = arena.leaves[j]
        assert isinstance(const, Const)
        if self.tracer.recording and self.tracer.writes:
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            if arena.field_a(h) == head:
                return arena.cons_app(val, arena.field_b(h))
            mark = arena._spine_top
            arena.unapp_push(h)
            try:
                return arena.apply_buf_rev(val, mark, arena._spine_top - mark - 1)
            finally:
                arena.unapp_pop(mark)
        if (flags & _LF_CASES) != 0:
            res = self._try_cases_unfold(h, head, const, j)
            if res != 0:
                return res
        packed = arena.leaf_delta_body[j]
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
        if arena.field_a(h) == head:
            if m == 0:
                return arena.cons_app(body_h, arena.field_b(h))
            if m == 1:
                if self.tracer.recording:
                    self.tracer.beta()
                return arena.instantiate(body_h, arena.field_b(h), 0)
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            if self.tracer.recording:
                self.tracer.beta()
            return arena.instantiate(arena.field_b(val), arena.field_b(h), 0)
        mark = arena._spine_top
        arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            if n >= m:
                return self._apply_stripped_body(body_h, m, mark, n)
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            return self._beta_spine_buf(val, mark, n)
        finally:
            arena.unapp_pop(mark)

    @always_inline
    def _unfold_fast(self, h, head, const, packed, tag):
        """Direct delta unfold for argument-picker (`λ... => BVar(b)`) and
        structure-projection (`λ... => Proj(S, idx, BVar(b))`) definitions,
        bypassing `import_const_expr` and `instantiate`."""
        if tag == 1:
            return self._unfold_fast_bvar(h, head, const, packed)
        return self._unfold_fast_proj(h, head, const, packed)

    def _encode_fast_delta_dag(self, dag, m, cur_id):
        """Pack an argument-picker or structure-projection lambda body from
        `FlatDAG`, or return 0 if neither matches."""
        if m <= 0:
            return 0
        nodes = dag.nodes
        cbase = cur_id * 3
        tag = _s32(nodes[cbase]) & DAG_TAG_MASK
        if tag == DAG_BVAR:
            bid = _s32(nodes[cbase + 1])
            if 0 <= bid < m and m < (1 << 28):
                return _DB_BVAR_TAG | (m << 32) | bid
        elif tag == DAG_PROJ and m < 256:
            inner_id = _s32(nodes[cbase + 1])
            if (_s32(nodes[inner_id * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                bid = _s32(nodes[inner_id * 3 + 1])
                if 0 <= bid < m:
                    arena = self.arena
                    pidx = _s32(nodes[cbase + 2])
                    ppairs = dag.proj_pairs
                    sname = dag.get_name(_s32(ppairs[pidx << 1]))
                    fidx = _s32(ppairs[(pidx << 1) + 1])
                    name_id = arena._name_index(sname)
                    proj_packed = arena._proj_pack(name_id, fidx)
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
    def _try_unfold_first_use_dag(self, h, head, const, j, decl, dkind, dag):
        """First-use delta unfold directly on `FlatDAG` ``dkind.value_id``."""
        arena = self.arena
        nodes = dag.nodes
        vid = dkind.value_id
        cur_id = vid
        m = 0
        while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_LAM:
            cur_id = _s32(nodes[cur_id * 3 + 2])
            m += 1
        fast_packed = self._encode_fast_delta_dag(dag, m, cur_id)
        if fast_packed != 0:
            if self.tracer.recording:
                self.tracer.delta(const.name)
            arena.leaf_delta_body[j] = fast_packed
            return self._unfold_fast(
                h, head, const, fast_packed, fast_packed >> _DB_TAG_SHIFT,
            )
        chdr = _s32(nodes[cur_id * 3])
        if (m >= 2 and (chdr & DAG_TAG_MASK) == DAG_APP
                and (_s32(arena.leaf_head_kind[j]) & _LF_CASES) == 0):
            dc = dkind._cache
            cases = dc.cases_body if dc is not None else None
            if cases is None:
                cases = init_cases_body(dkind, self.env.store)
            if cases.m >= 0:
                arena.leaf_head_kind[j] = _u32(
                    _s32(arena.leaf_head_kind[j]) | _LF_CASES,
                )
                res = self._try_cases_unfold(h, head, const, j)
                if res != 0:
                    return res
        if m > 0 and (chdr >> DAG_LBR_SHIFT) > 0:
            if arena.field_a(h) == head:
                arena.leaf_delta_body[j] = _DB_SEEN_TAG
                if self.tracer.recording:
                    self.tracer.delta(const.name)
                    self.tracer.beta()
                cur1_id = cur_id if m == 1 else _s32(nodes[vid * 3 + 2])
                sm = arena._spine_top
                arena.spine_push(arena.field_b(h))
                try:
                    return arena.import_const_dag_subst_buf(
                        const, decl, dag, cur1_id, sm, 1,
                    )
                finally:
                    arena.unapp_pop(sm)
            mark = arena._spine_top
            arena.unapp_push(h)
            try:
                n = arena._spine_top - mark
                arena.leaf_delta_body[j] = _DB_SEEN_TAG
                if n >= m:
                    if self.tracer.recording:
                        self.tracer.delta(const.name)
                        k = 0
                        while k < m:
                            self.tracer.beta()
                            k += 1
                    res = arena.import_const_dag_subst_buf(
                        const, decl, dag, cur_id, mark + n - m, m,
                    )
                    if n > m and arena.kind(res) == KIND_LAMBDA:
                        return self._beta_spine_buf(res, mark, n - m)
                    return arena.apply_buf_rev(res, mark, n - 1 - m)
                if self.tracer.recording:
                    self.tracer.delta(const.name)
                    k = 0
                    while k < n:
                        self.tracer.beta()
                        k += 1
                cur_n_id = vid
                k = 0
                while k < n:
                    cur_n_id = _s32(nodes[cur_n_id * 3 + 2])
                    k += 1
                return arena.import_const_dag_subst_buf(
                    const, decl, dag, cur_n_id, mark, n,
                )
            finally:
                arena.unapp_pop(mark)
        if self.tracer.recording:
            self.tracer.delta(const.name)
        body_h = arena.import_const_dag(const, decl, dag, cur_id)
        if m == 0:
            arena.leaf_delta[j] = _i32(body_h)
        packed = (m << 32) | body_h
        arena.leaf_delta_body[j] = packed
        if arena.field_a(h) == head:
            if m == 0:
                return arena.cons_app(body_h, arena.field_b(h))
            if m == 1:
                if self.tracer.recording:
                    self.tracer.beta()
                return arena.instantiate(body_h, arena.field_b(h), 0)
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            if self.tracer.recording:
                self.tracer.beta()
            return arena.instantiate(arena.field_b(val), arena.field_b(h), 0)
        mark = arena._spine_top
        arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            if n >= m:
                return self._apply_stripped_body(body_h, m, mark, n)
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            return self._beta_spine_buf(val, mark, n)
        finally:
            arena.unapp_pop(mark)

    @dont_inline
    def _try_unfold_first_use(self, h, head, const, j):
        """First-use delta unfold of ``h = head args``: when ``head`` has
        leading lambdas and a BVar-bearing body in `FlatDAG`, fuse level+argument
        substitution directly (`_try_unfold_first_use_dag`) and mark
        `leaf_delta_body[j] = _DB_SEEN_TAG` so single-use definitions (~40-55%
        of `_delta_body` records) never allocate throwaway BVar records, while
        a second unfold promotes the stripped body into `ExprArena`."""
        arena = self.arena
        if _si32(arena.leaf_delta[j]) > 0:
            packed = self._delta_body(head, const, j)
        else:
            decl = self._leaf_decl(head, const)
            if decl is None:
                arena.leaf_delta_body[j] = -1
                return 0
            dkind = decl.kind
            if not isinstance(dkind, Definition):
                arena.leaf_delta_body[j] = -1
                return 0
            if dkind.value_id >= 0 and self.env.dag is not None:
                return self._try_unfold_first_use_dag(
                    h, head, const, j, decl, dkind, self.env.dag,
                )
            packed = self._delta_body(head, const, j)
        if packed < 0:
            return 0
        tag = packed >> _DB_TAG_SHIFT
        if tag != 0:
            return self._unfold_fast(h, head, const, packed, tag)
        m = packed >> 32
        body_h = packed & 0xFFFFFFFF
        if arena.field_a(h) == head:
            if m == 0:
                return arena.cons_app(body_h, arena.field_b(h))
            if m == 1:
                if self.tracer.recording:
                    self.tracer.beta()
                return arena.instantiate(body_h, arena.field_b(h), 0)
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            if self.tracer.recording:
                self.tracer.beta()
            return arena.instantiate(arena.field_b(val), arena.field_b(h), 0)
        mark = arena._spine_top
        arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            if n >= m:
                return self._apply_stripped_body(body_h, m, mark, n)
            val = self._delta_value(head, const)
            if val == 0:
                return 0
            return self._beta_spine_buf(val, mark, n)
        finally:
            arena.unapp_pop(mark)

    @dont_inline
    def _delta_body(self, head, const, j):
        """Peel leading `Lambda` binders from a definition's value before
        importing so fully-applied delta unfolds never import discarded binder
        domain types, and encode argument-picker / projection wrappers directly."""
        arena = self.arena
        cached_val = _si32(arena.leaf_delta[j])
        if cached_val > 0:
            m = 0
            cur_h = cached_val
            while arena.kind(cur_h) == KIND_LAMBDA:
                cur_h = arena.field_b(cur_h)
                m += 1
            packed = (m << 32) | cur_h
            arena.leaf_delta_body[j] = packed
            return packed
        decl = self._leaf_decl(head, const)
        if decl is None:
            arena.leaf_delta_body[j] = -1
            return -1
        dkind = decl.kind
        if not isinstance(dkind, Definition):
            arena.leaf_delta_body[j] = -1
            return -1
        if dkind.value_id >= 0 and self.env.dag is not None:
            dag = self.env.dag
            if self.tracer.recording and arena.leaf_delta_body[j] == 0:
                self.tracer.delta(const.name)
            nodes = dag.nodes
            cur_id = dkind.value_id
            m = 0
            while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_LAM:
                cur_id = _s32(nodes[cur_id * 3 + 2])
                m += 1
            fast_packed = self._encode_fast_delta_dag(dag, m, cur_id)
            if fast_packed != 0:
                arena.leaf_delta_body[j] = fast_packed
                return fast_packed
            body_h = arena.import_const_dag(const, decl, dag, cur_id)
            if m == 0:
                arena.leaf_delta[j] = _i32(body_h)
            packed = (m << 32) | body_h
            arena.leaf_delta_body[j] = packed
            return packed
        val = self._delta_value(head, const)
        if val > 0:
            m = 0
            cur_h = val
            while arena.kind(cur_h) == KIND_LAMBDA:
                cur_h = arena.field_b(cur_h)
                m += 1
            packed = (m << 32) | cur_h
            arena.leaf_delta_body[j] = packed
            return packed
        arena.leaf_delta_body[j] = -1
        return -1

    def _delta_value(self, head, const):
        arena = self.arena
        j = leaf_index(head)
        cached = _si32(arena.leaf_delta[j])
        if cached != 0:
            return cached if cached > 0 else 0
        decl = self._leaf_decl(head, const)
        val = 0
        if decl is not None:
            dkind = decl.kind
            if isinstance(dkind, Definition):
                if dkind.value is None and dkind.value_id >= 0 and self.env.dag is not None:
                    dag = self.env.dag
                    if self.tracer.recording and arena.leaf_delta_body[j] == 0:
                        self.tracer.delta(const.name)
                    val = arena.import_const_dag(const, decl, dag, dkind.value_id)
                else:
                    target = dkind.get_delta_reduce_target()
                    if target is not None:
                        if self.tracer.recording and arena.leaf_delta_body[j] == 0:
                            self.tracer.delta(const.name)
                        val = arena.import_const_expr(const, decl, target)
        arena.leaf_delta[j] = _i32(val if val > 0 else -1)
        return val



def _install_unfold_fast(checker_cls):
    """Import-time factory installing `_unfold_fast_bvar` (`is_proj=False`)
    and `_unfold_fast_proj` (`is_proj=True`) onto `KernelChecker`."""
    def _make(is_proj):
        @dont_inline
        def _fn(self, h, head, const, packed):
            arena = self.arena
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
            fn = arena.field_a(h)
            if m == 2 and arena.kind(fn) == KIND_APP and arena.field_a(fn) == head:
                if self.tracer.recording:
                    self.tracer.beta()
                    self.tracer.beta()
                arg = arena.field_b(h) if b == 0 else arena.field_b(fn)
                if not is_proj:
                    return arg
                return arena._cons_general(KIND_PROJ, arg, proj_packed, name_id)
            if m == 1 and fn == head:
                if self.tracer.recording:
                    self.tracer.beta()
                arg = arena.field_b(h)
                if not is_proj:
                    return arg
                return arena._cons_general(KIND_PROJ, arg, proj_packed, name_id)
            mark = arena._spine_top
            arena.unapp_push(h)
            try:
                n = arena._spine_top - mark
                if n >= m:
                    if self.tracer.recording:
                        k = 0
                        while k < m:
                            self.tracer.beta()
                            k += 1
                    arg = arena.spine_arg(mark + n - m + b)
                    if not is_proj:
                        if n > m and arena.kind(arg) == KIND_LAMBDA:
                            return self._beta_spine_buf(arg, mark, n - m)
                        return arena.apply_buf_rev(arg, mark, n - 1 - m)
                    if not self.tracer.recording:
                        arg_hd = arg if is_leaf(arg) else arena.head(arg)
                        if (self._leaf_flags(arg_hd) & _LF_DELTA) != 0:
                            fast = self._try_proj_app_rule(
                                arg, arena.proj_index_from_packed(proj_packed),
                                mark, n - m,
                            )
                            if fast != 0:
                                return fast
                    res = arena._cons_general(KIND_PROJ, arg, proj_packed, name_id)
                    return arena.apply_buf_rev(res, mark, n - 1 - m)
                val = self._delta_value(head, const)
                if val == 0:
                    return 0
                return self._beta_spine_buf(val, mark, n)
            finally:
                arena.unapp_pop(mark)
        _fn.__name__ = "_unfold_fast_proj" if is_proj else "_unfold_fast_bvar"
        return _fn

    checker_cls._unfold_fast_bvar = _make(False)
    checker_cls._unfold_fast_proj = _make(True)
