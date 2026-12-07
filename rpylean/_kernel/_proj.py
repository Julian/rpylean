"""
Structure projection and `_CtorBody` lazy/fused projection mixin for `KernelChecker`.
"""

from rpython.rlib.debug import make_sure_not_resized
from rpython.rlib.objectmodel import always_inline, dont_inline

from rpylean._env._analyses import (
    _dag_has_bvar_lt,
    init_ctor_body,
    pack_proj_chain_key,
    simple_proj,
)
from rpylean.objects import (
    DAG_BVAR,
    DAG_TAG_MASK,
    BVar,
    Const,
    Constructor,
    Definition,
    LitStr,
    expr_has_bvar_lt,
)

from rpylean._kernel._ll import (
    KIND_APP,
    KIND_LET,
    KIND_PROJ,
    M_WHNF,
    M_WHNF_CORE,
    _DB_BVAR_TAG,
    _DB_PROJ_TAG,
    _DB_TAG_SHIFT,
    _LEAF_INFER_SEEN,
    _LF_CTOR,
    _LF_DELTA,
    _LF_NAT_BINOP,
    _LF_QUOT_LIFT,
    _LF_RECURSOR,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
)


class _ProjMixin(object):
    """Projection and lazy constructor-body reduction for `KernelChecker`."""

    @always_inline
    def _pack_proj_cache_key(self, j, popped, fidxs, ptop):
        if popped == 1:
            f0 = fidxs[ptop - 1]
            if 0 <= f0 < 1024:
                return ((j + 1) << 28) | (1 << 24) | f0
        elif popped == 2:
            f0 = fidxs[ptop - 1]
            f1 = fidxs[ptop - 2]
            if 0 <= f0 < 1024 and 0 <= f1 < 1024:
                return ((j + 1) << 28) | (2 << 24) | (f0 << 10) | f1
        elif popped == 3:
            f0 = fidxs[ptop - 1]
            f1 = fidxs[ptop - 2]
            f2 = fidxs[ptop - 3]
            if 0 <= f0 < 64 and 0 <= f1 < 64 and 0 <= f2 < 64:
                return ((j + 1) << 28) | (3 << 24) | (f0 << 12) | (f1 << 6) | f2
        elif popped == 4:
            f0 = fidxs[ptop - 1]
            f1 = fidxs[ptop - 2]
            f2 = fidxs[ptop - 3]
            f3 = fidxs[ptop - 4]
            if 0 <= f0 < 64 and 0 <= f1 < 64 and 0 <= f2 < 64 and 0 <= f3 < 64:
                return (
                    ((j + 1) << 28) | (4 << 24)
                    | (f0 << 18) | (f1 << 12) | (f2 << 6) | f3
                )
        return 0

    @always_inline
    def _emit_proj_chain(self, res, names, indices):
        arena = self.arena
        i = 0
        nchain = len(names)
        while i < nchain:
            res = arena.proj(names[i], indices[i], res)
            i += 1
        return res

    def _eval_cb_let_vals(self, const, decl, cb, need_mask, base, nlets, m):
        arena = self.arena
        if need_mask == 0:
            li = 0
            while li < nlets:
                arena._spine_buf[base + li] = _u32(self.h_prop)
                li += 1
            return
        let_vals = cb.let_vals
        let_val_ids = cb.let_val_ids
        dag = self.env.dag
        li = 0
        while li < nlets:
            if (need_mask & (1 << li)) == 0:
                arena._spine_buf[base + nlets - 1 - li] = _u32(self.h_prop)
                li += 1
                continue
            if let_val_ids is not None and dag is not None:
                vh = arena.import_const_dag(const, decl, dag, let_val_ids[li])
            else:
                assert let_vals is not None
                vh = arena.import_const_expr(const, decl, let_vals[li])
            cnt = li + m
            if cnt > 0 and arena.loose_bvar_range(vh) > 0:
                if cnt == 1:
                    vh = arena.instantiate(
                        vh, arena.spine_arg(base + nlets - li), 0,
                    )
                else:
                    vh = arena.instantiate_multi_buf(
                        vh, base + nlets - li, cnt, 0,
                    )
            arena._spine_buf[base + nlets - 1 - li] = _u32(vh)
            li += 1

    def _import_proj_field(self, j, popped, fidxs, ptop, const, decl, raw_field):
        """Import ``raw_field`` instantiated at ``const.levels``, memoized per
        `(const_leaf_index, projection_chain)` for the current arena epoch."""
        key = self._pack_proj_cache_key(j, popped, fidxs, ptop)
        if key != 0:
            fh = self._proj_field_cache.get(key, 0)
            if 0 < fh < _LEAF_INFER_SEEN:
                return fh
        raw_id = self._proj_raw_id
        dag = self.env.dag
        if raw_id >= 0 and dag is not None:
            fh = self.arena.import_const_dag(const, decl, dag, raw_id)
        else:
            assert raw_field is not None
            fh = self.arena.import_const_expr(const, decl, raw_field)
        if key != 0:
            self._proj_field_cache.set(key, fh)
        return fh

    def _extract_ctor_field(self, struct, head, fidx):
        """Extract field ``fidx`` from an already-materialized constructor
        application ``struct`` with head ``head``, or return 0."""
        arena = self.arena
        decl = arena.leaf_decl[leaf_index(head)]
        assert decl is not None
        kind = decl.kind
        assert isinstance(kind, Constructor)
        mark = arena._spine_top
        arena.unapp_push(struct)
        try:
            if fidx < 0:
                return 0
            n = arena._spine_top - mark
            idx = kind.num_params + fidx
            if idx < n:
                return arena.spine_arg(mark + n - 1 - idx)
            return 0
        finally:
            arena.unapp_pop(mark)

    def _eval_raw_field(self, j, const, decl, cb, raw_field, arg_base, meta):
        """Import and instantiate ``raw_field`` (originally ``cb.args[raw_idx]``,
        after ``self._proj_popped`` projection peels) in ``cb``'s environment
        with ``cb.m`` lambda arguments at `_spine_buf[arg_base:arg_base+cb.m]`.
        ``meta`` packs ``(raw_idx << 32) | (ptop << 8) | cur_nlets`` so the call
        stays within ARM64's 8 register arguments."""
        arena = self.arena
        m = cb.m
        popped = self._proj_popped
        fidxs = self._proj_fidxs
        ptop = (meta >> 8) & 0xFFFFFF
        nlets = 0 if cb.nlets == 0 else (meta & 0xFF)
        raw_id = self._proj_raw_id
        dag = self.env.dag
        use_dag = raw_id >= 0 and dag is not None
        if nlets == 0:
            if use_dag:
                nodes = dag.nodes
                if (_s32(nodes[raw_id * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                    bid = _s32(nodes[raw_id * 3 + 1])
                    if 0 <= bid < m:
                        return arena.spine_arg(arg_base + bid)
                has_loose = m > 0 and dag.loose_bvar_range(raw_id) > 0
            else:
                assert raw_field is not None
                if isinstance(raw_field, BVar):
                    bid = raw_field.id
                    if 0 <= bid < m:
                        return arena.spine_arg(arg_base + bid)
                has_loose = m > 0 and raw_field.loose_bvar_range() > 0
            if has_loose:
                key = self._pack_proj_cache_key(j, popped, fidxs, ptop)
                if key != 0:
                    fh = self._proj_field_cache.get(key, 0)
                    if fh == 0:
                        self._proj_field_cache.set(key, _LEAF_INFER_SEEN)
                        if use_dag:
                            return arena.import_const_dag_subst_buf(
                                const, decl, dag, raw_id, arg_base, m,
                            )
                        assert raw_field is not None
                        return arena.import_const_subst_buf(
                            const, decl, raw_field, arg_base, m,
                        )
                    if fh == _LEAF_INFER_SEEN:
                        if use_dag:
                            fh = arena.import_const_dag(const, decl, dag, raw_id)
                        else:
                            assert raw_field is not None
                            fh = arena.import_const_expr(const, decl, raw_field)
                        self._proj_field_cache.set(key, fh)
                    if m == 1:
                        return arena.instantiate(fh, arena.spine_arg(arg_base), 0)
                    return arena.instantiate_multi_buf(fh, arg_base, m, 0)
                if use_dag:
                    return arena.import_const_dag_subst_buf(
                        const, decl, dag, raw_id, arg_base, m,
                    )
                assert raw_field is not None
                return arena.import_const_subst_buf(
                    const, decl, raw_field, arg_base, m,
                )
            fh = self._import_proj_field(
                j, popped, fidxs, ptop, const, decl, raw_field,
            )
            if m == 0 or arena.loose_bvar_range(fh) == 0:
                return fh
            if m == 1:
                return arena.instantiate(fh, arena.spine_arg(arg_base), 0)
            return arena.instantiate_multi_buf(fh, arg_base, m, 0)
        raw_idx = meta >> 32
        if use_dag:
            nodes = dag.nodes
            if (_s32(nodes[raw_id * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                bid = _s32(nodes[raw_id * 3 + 1])
                if nlets <= bid < nlets + m:
                    return arena.spine_arg(arg_base + (bid - nlets))
        elif isinstance(raw_field, BVar):
            bid = raw_field.id
            if nlets <= bid < nlets + m:
                return arena.spine_arg(arg_base + (bid - nlets))
        smark = arena._spine_top
        total = nlets + m
        arena.ensure_spine_room(total)
        buf = arena._spine_buf
        k = 0
        while k < m:
            buf[smark + nlets + k] = buf[arg_base + k]
            k += 1
        uses = cb.uses_lets
        assert uses is not None
        need_mask = uses[raw_idx] & ((1 << nlets) - 1)
        if need_mask != 0 and popped > 1:
            if use_dag:
                if not _dag_has_bvar_lt(dag, raw_id, nlets, 0):
                    need_mask = 0
            else:
                assert raw_field is not None
                if not expr_has_bvar_lt(raw_field, nlets, 0):
                    need_mask = 0
        arena._spine_top = smark + total
        try:
            self._eval_cb_let_vals(
                const, decl, cb, need_mask, smark, nlets, m,
            )
            fh = self._import_proj_field(
                j, popped, fidxs, ptop, const, decl, raw_field,
            )
            if total == 0 or arena.loose_bvar_range(fh) == 0:
                return fh
            if is_leaf(fh):
                bid = (_s32(arena.leaf_meta[leaf_index(fh)]) >> 1) - 1
                return (
                    arena.spine_arg(smark + bid)
                    if bid < total
                    else arena.bvar(bid - total)
                )
            if total == 1:
                return arena.instantiate(fh, arena.spine_arg(smark), 0)
            return arena.instantiate_multi_buf(fh, smark, total, 0)
        finally:
            arena.unapp_pop(smark)

    @dont_inline
    def _try_proj_app_rule(self, raw, fidx, mark, extra):
        """Fast path for `Proj(S, fidx, raw)` applied to `extra` arguments at
        `_spine_buf[mark .. mark + extra)` (outermost-first): when ``raw`` is
        a saturated `DirectCB` whose field ``fidx`` statically collapses to a
        pure projection chain (e.g. `LinearMap.instFunLike`,
        `ContinuousLinearMap.funLike`, `instHAdd`, `instHSMul`,
        `EquivLike.toFunLike`), emit that projection chain directly without
        instantiating the wrapper body or unfolding intermediate projections."""
        arena = self.arena
        cur = raw
        cur_fidx = fidx
        cur_extra = extra
        matched = False
        last_name = None
        last_idx = 0
        hops = 0
        while hops < 8:
            hops += 1
            head = cur if is_leaf(cur) else arena.head(cur)
            if (self._leaf_flags(head) & _LF_DELTA) == 0:
                break
            j = leaf_index(head)
            const = arena.leaves[j]
            assert isinstance(const, Const)
            decl = self._leaf_decl(head, const)
            if decl is None or len(const.levels) != len(decl.levels):
                break
            kind = decl.kind
            if not isinstance(kind, Definition):
                break
            dc = kind._cache
            cb = dc.ctor_body if dc is not None else None
            if cb is None:
                cb = init_ctor_body(kind, self.declarations, dag=self.env.dag)
            cm = cb.m
            if cm < 0 or cb.delegate_decl is not None or cb.nlets > 0:
                break
            rule = cb.proj_field_rule(cur_fidx, self.declarations, dag=self.env.dag)
            if rule is None or cur_extra < rule.req_extra:
                break
            if rule.target_bvar >= 0:
                if is_leaf(cur):
                    break
                amark = arena._spine_top
                arena.unapp_push(cur)
                na = arena._spine_top - amark
                if na < cm:
                    arena.unapp_pop(amark)
                    break
                base = arena.spine_arg(amark + na - cm + rule.target_bvar)
                arena.unapp_pop(amark)
            else:
                if cm > 0:
                    if is_leaf(cur):
                        break
                    na = 0
                    t = cur
                    while na < cm and arena.kind(t) == KIND_APP:
                        t = arena.field_a(t)
                        na += 1
                    if na < cm:
                        break
                base = arena.spine_arg(mark + cur_extra - 1 - rule.target_extra)
            cur_extra -= rule.tail_start
            names = rule.struct_names
            indices = rule.field_indices
            nchain = len(names)
            if nchain == 1:
                last_name = names[0]
                last_idx = indices[0]
                cur = base
                cur_fidx = last_idx
                matched = True
                continue
            res = self._emit_proj_chain(base, names, indices)
            return arena.apply_buf_rev(res, mark, cur_extra - 1)
        if matched:
            assert last_name is not None
            res = arena.proj(last_name, last_idx, cur)
            return arena.apply_buf_rev(res, mark, cur_extra - 1)
        return 0

    def _eval_direct_ctor_proj(self, j, const, decl, cb, arg_base, pb_pt):
        """Evaluate a direct `_CtorBody` (``cb.delegate_const is None``) with
        its ``cb.m`` lambda arguments sitting at `_spine_buf[arg_base:arg_base+cb.m]`."""
        pbase = pb_pt >> 24
        ptop = pb_pt & 0xFFFFFF
        fidxs = self._proj_fidxs
        fidx = fidxs[ptop - 1]
        if fidx < 0:
            return 0
        idx = cb.num_params + fidx
        if idx >= cb.nargs:
            return 0
        m = cb.m
        raw = cb.args[idx] if cb.args is not None else None
        arg_ids = cb.arg_ids
        raw_id = arg_ids[idx] if arg_ids is not None else -1
        nlets = cb.nlets
        if nlets == 0 and ptop == pbase + 1:
            rule = cb.proj_field_rule(fidx, self.declarations, dag=self.env.dag)
            if rule is not None and rule.req_extra == 0 and rule.target_bvar >= 0:
                self._proj_popped = 1
                return self._emit_proj_chain(
                    self.arena.spine_arg(arg_base + rule.target_bvar),
                    rule.struct_names, rule.field_indices,
                )
            self._proj_popped = 1
            self._proj_raw_id = raw_id
            return self._eval_raw_field(
                j, const, decl, cb, raw, arg_base, (idx << 32) | (ptop << 8),
            )
        ckey = pack_proj_chain_key(fidxs, pbase, ptop)
        if ckey != 0:
            peel = cb.get_peel_result(
                ckey, fidxs, ptop - (ckey & 7), ptop, self.declarations,
                self.env.dag,
            )
            raw_field = peel.raw_field
            raw_field_id = peel.raw_field_id
            if raw_field is None and raw_field_id < 0:
                return 0
            popped = peel.popped
            if peel.bvar_id >= 0 and peel.bvar_id < m:
                self._proj_popped = popped
                return self.arena.spine_arg(arg_base + peel.bvar_id)
            cur_nlets = peel.cur_nlets
            extra = popped - 1
        elif raw is None:
            dag = self.env.dag
            assert dag is not None
            raw_field = None
            raw_field_id, cur_nlets, extra = cb._peel_dag_expr(
                dag, raw_id, nlets, fidxs, pbase, ptop - 1,
                self.declarations, 6,
            )
            popped = 1 + extra
        else:
            raw_field, raw_field_id, cur_nlets, extra = cb._peel_ast_expr(
                raw, nlets, fidxs, pbase, ptop - 1, self.declarations,
                6, self.env.dag, raw_id,
            )
            popped = 1 + extra
        if extra == 0 and nlets == 0:
            rule = cb.proj_field_rule(fidx, self.declarations, dag=self.env.dag)
            if rule is not None and rule.req_extra == 0 and rule.target_bvar >= 0:
                self._proj_popped = 1
                return self._emit_proj_chain(
                    self.arena.spine_arg(arg_base + rule.target_bvar),
                    rule.struct_names, rule.field_indices,
                )
        self._proj_popped = popped
        self._proj_raw_id = raw_field_id
        return self._eval_raw_field(
            j, const, decl, cb, raw_field, arg_base,
            (idx << 32) | (ptop << 8) | (cur_nlets & 0xFF),
        )

    def _eval_delegate_ctor_proj(self, j, const, decl, cb, arg_base, pb_pt):
        """Evaluate a delegating `_CtorBody` (`Outer := Inner a_0 ... a_{k-1}`)
        using cached static projection-chain peel/mask analysis on `_CtorBody`."""
        arena = self.arena
        pbase = pb_pt >> 24
        ptop = pb_pt & 0xFFFFFF
        m = cb.m
        fidxs = self._proj_fidxs
        decls = self.declarations
        inner_decl = cb.delegate_decl
        assert inner_decl is not None
        inner_kind = inner_decl.kind
        assert isinstance(inner_kind, Definition)
        inner_c = inner_kind._cache
        assert inner_c is not None
        inner_cb = inner_c.ctor_body
        assert inner_cb is not None
        inner_m = inner_cb.m
        ckey = pack_proj_chain_key(fidxs, pbase, ptop)
        if ckey != 0:
            pbase_eff = ptop - (ckey & 7)
            peel = cb.get_peel_result(
                ckey, fidxs, pbase_eff, ptop, decls, self.env.dag,
            )
            raw_field = peel.raw_field
            if raw_field is not None or peel.raw_field_id >= 0:
                popped = peel.popped
                self._proj_popped = popped
                if peel.bvar_id >= 0 and peel.bvar_id < m:
                    return arena.spine_arg(arg_base + peel.bvar_id)
                self._proj_raw_id = peel.raw_field_id
                return self._eval_raw_field(
                    j, const, decl, cb, raw_field, arg_base,
                    (peel.arg_idx << 32) | (ptop << 8) | (peel.cur_nlets & 0xFF),
                )
            inner_mask = peel.inner_mask
            if inner_mask < 0:
                return 0
        else:
            pbase_eff = pbase
            ibid, ipop = inner_cb.bvar_field_chain(
                fidxs, pbase, ptop, decls, dag=self.env.dag,
            )
            if ibid >= 0:
                arg_idx = inner_m - 1 - ibid
                arg_ids = cb.arg_ids
                raw_id = arg_ids[arg_idx] if arg_ids is not None else -1
                if cb.args is None:
                    dag = self.env.dag
                    assert dag is not None
                    raw_field = None
                    raw_field_id, cur_nlets, extra = cb._peel_dag_expr(
                        dag, raw_id, cb.nlets, fidxs, pbase, ptop - ipop,
                        decls, 6,
                    )
                else:
                    raw = cb.args[arg_idx]
                    raw_field, raw_field_id, cur_nlets, extra = cb._peel_ast_expr(
                        raw, cb.nlets, fidxs, pbase, ptop - ipop, decls,
                        6, self.env.dag, raw_id,
                    )
                popped = ipop + extra
                self._proj_popped = popped
                self._proj_raw_id = raw_field_id
                return self._eval_raw_field(
                    j, const, decl, cb, raw_field, arg_base,
                    (arg_idx << 32) | (ptop << 8) | (cur_nlets & 0xFF),
                )
            inner_mask = inner_cb.field_mask_chain(
                fidxs, pbase, ptop, decls, 6, self.env.dag,
            )
            if inner_mask < 0:
                return 0
            if inner_m <= 62 and inner_mask == ((1 << inner_m) - 1):
                return 0
        dkey = ((j + 1) << 28) | 1023
        inner_head = self._proj_field_cache.get(dkey, 0)
        dag = self.env.dag
        if inner_head == 0:
            if cb.delegate_const_id >= 0 and dag is not None:
                inner_head = arena.import_const_dag(
                    const, decl, dag, cb.delegate_const_id,
                )
            else:
                del_const = cb.delegate_const
                assert del_const is not None
                inner_head = arena.import_const_expr(const, decl, del_const)
            self._proj_field_cache.set(dkey, inner_head)
        inner_j = leaf_index(inner_head)
        inner_const = arena.leaves[inner_j]
        assert isinstance(inner_const, Const)
        save_top = arena._spine_top
        try:
            if cb.nlets == 0:
                env_base = arg_base
                env_total = m
            else:
                nlets = cb.nlets
                env_total = nlets + m
                uses = cb.uses_lets
                assert uses is not None
                need_mask = 0
                bid = 0
                while bid < inner_m:
                    if inner_mask < 0 or (inner_mask & (1 << bid)) != 0:
                        need_mask |= uses[inner_m - 1 - bid]
                    bid += 1
                env_base = arena._spine_top
                arena.ensure_spine_room(env_total)
                buf = arena._spine_buf
                k = 0
                while k < m:
                    buf[env_base + nlets + k] = buf[arg_base + k]
                    k += 1
                arena._spine_top = env_base + env_total
                self._eval_cb_let_vals(
                    const, decl, cb, need_mask, env_base, nlets, m,
                )
            imark = arena._spine_top
            arena.ensure_spine_room(inner_m)
            buf = arena._spine_buf
            k = 0
            while k < inner_m:
                buf[imark + k] = _u32(self.h_prop)
                k += 1
            arena._spine_top = imark + inner_m
            args = cb.args
            arg_ids = cb.arg_ids
            use_dag_args = arg_ids is not None and dag is not None
            bid = 0
            while bid < inner_m:
                if inner_mask >= 0 and (inner_mask & (1 << bid)) == 0:
                    bid += 1
                    continue
                aidx = inner_m - 1 - bid
                is_bvar = False
                obid = 0
                if use_dag_args:
                    aid = arg_ids[aidx]
                    nodes = dag.nodes
                    if (_s32(nodes[aid * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                        is_bvar = True
                        obid = _s32(nodes[aid * 3 + 1])
                else:
                    assert args is not None
                    arg_ast = args[aidx]
                    if isinstance(arg_ast, BVar):
                        is_bvar = True
                        obid = arg_ast.id
                if is_bvar:
                    if 0 <= obid < env_total:
                        ah = arena.spine_arg(env_base + obid)
                    else:
                        ah = arena.bvar(obid - env_total)
                else:
                    if bid < 1023:
                        akey = ((j + 1) << 28) | bid
                        ah = self._proj_field_cache.get(akey, 0)
                        if ah == 0:
                            if use_dag_args:
                                ah = arena.import_const_dag(
                                    const, decl, dag, arg_ids[aidx],
                                )
                            else:
                                assert args is not None
                                ah = arena.import_const_expr(
                                    const, decl, args[aidx],
                                )
                            self._proj_field_cache.set(akey, ah)
                    elif use_dag_args:
                        ah = arena.import_const_dag(
                            const, decl, dag, arg_ids[aidx],
                        )
                    else:
                        assert args is not None
                        ah = arena.import_const_expr(const, decl, args[aidx])
                    if env_total > 0 and arena.loose_bvar_range(ah) > 0:
                        if env_total == 1:
                            ah = arena.instantiate(
                                ah, arena.spine_arg(env_base), 0,
                            )
                        else:
                            ah = arena.instantiate_multi_buf(
                                ah, env_base, env_total, 0,
                            )
                arena._spine_buf[imark + bid] = _u32(ah)
                bid += 1
            ipb_pt = (pbase_eff << 24) | ptop
            if inner_cb.delegate_decl is not None:
                return self._eval_delegate_ctor_proj(
                    inner_j, inner_const, inner_decl, inner_cb,
                    imark, ipb_pt,
                )
            return self._eval_direct_ctor_proj(
                inner_j, inner_const, inner_decl, inner_cb,
                imark, ipb_pt,
            )
        finally:
            arena.unapp_pop(save_top)

    def _try_lazy_ctor_proj(self, cur, head, pbase, ptop):
        """When ``cur`` is an application (or nullary leaf) of a `_LF_DELTA`
        `Definition` ``head`` whose stripped body is a constructor application
        (directly or via delegating `_CtorBody` wrappers), peel pending
        projection layers on the AST and import/instantiate only the final
        projected field and the arguments it actually depends on."""
        arena = self.arena
        fidxs = self._proj_fidxs
        fidx = fidxs[ptop - 1]
        j = leaf_index(head)
        const = arena.leaves[j]
        assert isinstance(const, Const)
        decl = self._leaf_decl(head, const)
        if decl is None or len(const.levels) != len(decl.levels):
            return 0
        kind = decl.kind
        if not isinstance(kind, Definition):
            return 0
        dc = kind._cache
        cb = dc.ctor_body if dc is not None else None
        if cb is None:
            cb = init_ctor_body(kind, self.declarations, dag=self.env.dag)
        m = cb.m
        if m < 0:
            return 0
        pb_pt = (pbase << 24) | ptop
        if is_leaf(cur):
            if m != 0:
                return 0
            if cb.delegate_decl is not None:
                return self._eval_delegate_ctor_proj(
                    j, const, decl, cb, 0, pb_pt,
                )
            return self._eval_direct_ctor_proj(
                j, const, decl, cb, 0, pb_pt,
            )
        mark = arena._spine_top
        arena.unapp_push(cur)
        try:
            n = arena._spine_top - mark
            if n < m:
                return 0
            if cb.delegate_decl is not None:
                if n != m:
                    return 0
                return self._eval_delegate_ctor_proj(
                    j, const, decl, cb, mark, pb_pt,
                )
            if fidx < 0:
                return 0
            idx = cb.num_params + fidx
            nargs = cb.nargs
            if idx >= nargs + (n - m):
                return 0
            if idx >= nargs:
                self._proj_popped = 1
                return arena.spine_arg(mark + (nargs + n - m - 1 - idx))
            return self._eval_direct_ctor_proj(
                j, const, decl, cb, mark + n - m, pb_pt,
            )
        finally:
            arena.unapp_pop(mark)

    def try_proj(self, h, cheap_proj=False):
        """Projection of a constructor application, or 0."""
        arena = self.arena
        raw = arena.field_a(h)
        if cheap_proj or self.tracer.recording:
            if cheap_proj:
                struct = self.whnf_core(raw, True)
            else:
                struct = self.whnf(raw)
        else:
            if is_leaf(raw):
                struct = _s32(arena.leaf_whnf[leaf_index(raw)])
            else:
                struct = arena.memo(raw, M_WHNF)
            if struct == 0:
                return self._try_proj_fused(raw, arena.proj_index(h))
        lit = None
        if is_leaf(struct):
            e = arena.leaf(struct)
            if isinstance(e, LitStr):
                lit = e
        if lit is not None:
            struct = self.whnf(arena.import_expr(lit.build_str_expr()))
        if arena.kind(struct) != KIND_APP:
            return 0
        head = arena.head(struct)
        if (self._leaf_flags(head) & _LF_CTOR) == 0:
            return 0
        return self._extract_ctor_field(struct, head, arena.proj_index(h))

    @dont_inline
    def _try_init_simple_proj_delta(self, ch, ch_j):
        """Populate `arena.leaf_delta_body[ch_j]` on first sight inside
        `_try_proj_fused` when ``ch`` is a simple argument-picker or
        projection-wrapper definition, returning the packed tag word or 0."""
        arena = self.arena
        const = arena.leaves[ch_j]
        assert isinstance(const, Const)
        decl = self._leaf_decl(ch, const)
        if decl is None or len(const.levels) != len(decl.levels):
            return 0
        wk = decl.kind
        if not isinstance(wk, Definition):
            return 0
        sp = simple_proj(wk, self.env.dag)
        if sp < 0:
            return 0
        pm = (sp >> 10) & 0x3FF
        pb = sp & 0x3FF
        if (sp & (1 << 30)) == 0:
            packed = _DB_BVAR_TAG | (pm << 32) | pb
            arena.leaf_delta_body[ch_j] = packed
            return packed
        if pm >= 256:
            return 0
        dc = wk._cache
        assert dc is not None
        sname = dc.simple_proj_name
        assert sname is not None
        fidx = (sp >> 20) & 0x3FF
        name_id = arena._name_index(sname)
        proj_packed = arena._proj_pack(name_id, fidx)
        if name_id < (1 << 20) and proj_packed < (1 << 24):
            packed = (
                _DB_PROJ_TAG
                | (pm << 52)
                | (pb << 44)
                | (name_id << 24)
                | proj_packed
            )
            arena.leaf_delta_body[ch_j] = packed
            return packed
        return 0

    @dont_inline
    def _grow_proj_fidxs(self):
        old = self._proj_fidxs
        n = len(old)
        new = [0] * (n * 2)
        make_sure_not_resized(new)
        i = 0
        while i < n:
            new[i] = old[i]
            i += 1
        self._proj_fidxs = new
        return new

    @dont_inline
    def _proj_unapp_pick(self, cur, pm, pb):
        arena = self.arena
        pmark = arena._spine_top
        arena.unapp_push(cur)
        parg = 0
        if arena._spine_top - pmark == pm:
            parg = arena.spine_arg(pmark + pb)
        arena.unapp_pop(pmark)
        return parg

    @dont_inline
    def _expand_litstr_whnf(self, cur):
        arena = self.arena
        e = arena.leaf(cur)
        if isinstance(e, LitStr):
            return self.whnf(arena.import_expr(e.build_str_expr()))
        return 0

    def _try_proj_fused(self, raw, fidx0):
        """Evaluate a projection (or chain of nested projections / projection
        wrappers) lazily, deferring intermediate `KIND_PROJ` materialization so
        `_try_lazy_ctor_proj` can peel nested constructor bodies on the AST."""
        arena = self.arena
        has_limits = self.has_limits
        pbase = self._proj_fidx_top
        ptop = pbase
        fidxs = self._proj_fidxs
        if ptop == len(fidxs):
            fidxs = self._grow_proj_fidxs()
        fidxs[ptop] = fidx0
        ptop += 1
        self._proj_fidx_top = ptop
        cur = raw
        expanded_str = False
        try:
            while True:
                if has_limits:
                    self.tick_wall_time()
                # Peel uncached nested `KIND_PROJ` records onto `fidxs` instead
                # of calling `whnf_core` on them and forcing intermediate ctors.
                while arena.kind(cur) == KIND_PROJ:
                    c_whnf = arena.memo(cur, M_WHNF)
                    if c_whnf != 0:
                        cur = c_whnf
                        break
                    c_core = arena.memo(cur, M_WHNF_CORE)
                    if c_core != 0:
                        if c_core == cur:
                            return 0
                        cur = c_core
                        continue
                    fidxs = self._proj_fidxs
                    if ptop == len(fidxs):
                        fidxs = self._grow_proj_fidxs()
                    fidxs[ptop] = arena.proj_index(cur)
                    ptop += 1
                    self._proj_fidx_top = ptop
                    cur = arena.field_a(cur)
                cached = 0
                if cur != raw:
                    cached = (
                        _s32(arena.leaf_whnf[leaf_index(cur)])
                        if is_leaf(cur)
                        else arena.memo(cur, M_WHNF)
                    )
                    if cached != 0:
                        cur = cached
                k = arena.kind(cur)
                if k == KIND_LET:
                    cur = self.whnf_core(cur)
                    continue
                if k == KIND_APP:
                    ch = arena.head(cur)
                    if not is_leaf(ch):
                        if cached == 0:
                            next_cur = self.whnf_core(cur)
                            if next_cur != cur:
                                cur = next_cur
                                continue
                    else:
                        flags = self._leaf_flags(ch)
                        if cached == 0:
                            if (flags & (_LF_RECURSOR | _LF_QUOT_LIFT)) != 0:
                                next_cur = self.whnf_core(cur)
                                if next_cur != cur:
                                    cur = next_cur
                                    continue
                            elif (flags & _LF_NAT_BINOP) != 0:
                                reduced = self.try_reduce_nat(cur)
                                if reduced != 0:
                                    cur = reduced
                                    continue
                        if (flags & _LF_CTOR) != 0:
                            if ptop == pbase + 1 and cur != raw and not expanded_str:
                                if is_leaf(raw):
                                    arena.leaf_whnf[leaf_index(raw)] = _u32(cur)
                                else:
                                    arena.set_memo(raw, M_WHNF, cur)
                            fld = self._extract_ctor_field(
                                cur, ch, self._proj_fidxs[ptop - 1],
                            )
                            if fld == 0:
                                return 0
                            ptop -= 1
                            self._proj_fidx_top = ptop
                            if ptop == pbase:
                                return fld
                            cur = fld
                            continue
                        if cached == 0 and (flags & _LF_DELTA) != 0:
                            ch_j = leaf_index(ch)
                            packed = arena.leaf_delta_body[ch_j]
                            if packed == 0:
                                packed = self._try_init_simple_proj_delta(ch, ch_j)
                            tag = packed >> _DB_TAG_SHIFT if packed > 0 else 0
                            if tag == 1 or tag == 2:
                                if tag == 2:
                                    pm = (packed >> 52) & 0xFF
                                    pb = (packed >> 44) & 0xFF
                                else:
                                    pm = (packed >> 32) & 0xFFFFFFF
                                    pb = packed & 0xFFFFFFFF
                                fn = arena.field_a(cur)
                                parg = 0
                                if pm == 2 and arena.kind(fn) == KIND_APP and arena.field_a(fn) == ch:
                                    parg = arena.field_b(cur) if pb == 0 else arena.field_b(fn)
                                elif pm == 1 and fn == ch:
                                    parg = arena.field_b(cur)
                                else:
                                    parg = self._proj_unapp_pick(cur, pm, pb)
                                if parg != 0:
                                    if tag == 2:
                                        fidxs = self._proj_fidxs
                                        if ptop == len(fidxs):
                                            fidxs = self._grow_proj_fidxs()
                                        fidxs[ptop] = arena.proj_index_from_packed(packed & 0xFFFFFF)
                                        ptop += 1
                                        self._proj_fidx_top = ptop
                                    cur = parg
                                    continue
                            else:
                                fld = self._try_lazy_ctor_proj(cur, ch, pbase, ptop)
                                if fld != 0:
                                    ptop -= self._proj_popped
                                    self._proj_fidx_top = ptop
                                    if ptop == pbase:
                                        return fld
                                    cur = fld
                                    continue
                            unfolded = self.try_unfold_head(cur)
                            if unfolded != 0:
                                cur = unfolded
                                continue
                elif k == 0:
                    if cached == 0 and (self._leaf_flags(cur) & _LF_DELTA) != 0:
                        fld = self._try_lazy_ctor_proj(cur, cur, pbase, ptop)
                        if fld != 0:
                            ptop -= self._proj_popped
                            self._proj_fidx_top = ptop
                            if ptop == pbase:
                                return fld
                            cur = fld
                            continue
                        unfolded = self.try_unfold_head(cur)
                        if unfolded != 0:
                            cur = unfolded
                            continue
                    lit_whnf = self._expand_litstr_whnf(cur)
                    if lit_whnf != 0:
                        expanded_str = True
                        cur = lit_whnf
                        continue
                if ptop == pbase + 1 and not expanded_str:
                    if is_leaf(raw):
                        arena.leaf_whnf[leaf_index(raw)] = _u32(cur)
                    else:
                        arena.set_memo(raw, M_WHNF, cur)
                return 0
        finally:
            self._proj_fidx_top = pbase
