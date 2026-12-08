"""
Direct `FlatDAG` -> `ExprArena` import mixin (zero GC AST / zero COW cache).
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rarithmetic import intmask

from rpylean.exceptions import IncorrectLevelCount
from rpylean._objects._dag import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_FORALL,
    DAG_LAM,
    DAG_LBR_SHIFT,
    DAG_LET,
    DAG_LIT,
    DAG_LP_BIT,
    DAG_PROJ,
    DAG_SHARED_BIT,
    DAG_SORT,
    DAG_SUB_MASK,
    DAG_SUB_SHIFT,
    DAG_TAG_MASK,
)
from rpylean._objects._names import _next_cache_gen
from rpylean.objects import (
    Const,
    Name,
)

from rpylean._kernel._import import _is_identity_levels
from rpylean._kernel._ll import (
    _ANON_BINDER,
    _TABLE_SLOT_MASK,
    _alloc_u32_uninit,
    _alloc_words,
    _grow_u32_uninit,
    _s32,
    _subst_lvl_inline,
    _u32,
)

_DAG_P_SETS = 1 << 14
_DAG_P_WORDS = _DAG_P_SETS << 2
_DAG_P_BASE_MASK = (_DAG_P_SETS - 1) << 2
_DAG_T_SETS = 1 << 13
_DAG_T_WORDS = _DAG_T_SETS << 2
_DAG_T_BASE_MASK = (_DAG_T_SETS - 1) << 2


class _ImportDagMixin(object):
    """Direct `FlatDAG` import, level-instantiation, and fused substitution
    methods for `ExprArena`."""

    # ---- FlatDAG direct import (zero GC AST / zero COW cache) -------------

    @dont_inline
    def _ensure_dag_caches(self):
        if not self._dag_p:
            self._dag_p = _alloc_words(_DAG_P_WORDS)
            self._dag_t = _alloc_words(_DAG_T_WORDS)
            self._dag_spine_cap = 64
            self._dag_spine = _alloc_u32_uninit(64)
            self._dag_spine_len = 0

    @dont_inline
    def _grow_dag_spine(self, needed):
        old_cap = self._dag_spine_cap
        new_cap = old_cap << 1
        while new_cap < needed:
            new_cap <<= 1
        self._dag_spine = _grow_u32_uninit(self._dag_spine, old_cap, new_cap)
        self._dag_spine_cap = new_cap
        return self._dag_spine

    @always_inline
    def _dag_p_get(self, eidx, gen):
        key = (gen << 32) | eidx
        base = (intmask(eidx * 2654435761) >> 16) & _DAG_P_BASE_MASK
        p = self._dag_p
        if p[base] == key:
            return p[base + 1]
        if p[base + 2] == key:
            return p[base + 3]
        return 0

    @always_inline
    def _dag_p_put(self, eidx, gen, h):
        key = (gen << 32) | eidx
        base = (intmask(eidx * 2654435761) >> 16) & _DAG_P_BASE_MASK
        p = self._dag_p
        k0 = p[base]
        if (k0 >> 32) < self._arena_gen or k0 == key:
            p[base] = key
            p[base + 1] = h
            return
        k1 = p[base + 2]
        if (k1 >> 32) < self._arena_gen or k1 == key:
            p[base + 2] = key
            p[base + 3] = h
            return
        p[base + 2] = k0
        p[base + 3] = p[base + 1]
        p[base] = key
        p[base + 1] = h

    @always_inline
    def _dag_t_get(self, eidx, dgen):
        key = (dgen << 32) | eidx
        base = (intmask(eidx * 2654435761) >> 17) & _DAG_T_BASE_MASK
        t = self._dag_t
        if t[base] == key:
            return t[base + 1]
        if t[base + 2] == key:
            return t[base + 3]
        return 0

    @always_inline
    def _dag_t_put(self, eidx, dgen, h):
        key = (dgen << 32) | eidx
        base = (intmask(eidx * 2654435761) >> 17) & _DAG_T_BASE_MASK
        t = self._dag_t
        k0 = t[base]
        if (k0 >> 32) != dgen or k0 == key:
            t[base] = key
            t[base + 1] = h
            return
        k1 = t[base + 2]
        if (k1 >> 32) != dgen or k1 == key:
            t[base + 2] = key
            t[base + 3] = h
            return
        t[base + 2] = k0
        t[base + 3] = t[base + 1]
        t[base] = key
        t[base + 1] = h

    @dont_inline
    def _import_dag_leaf(self, dag, eidx, hdr, base):
        nodes = dag.nodes
        tag = hdr & DAG_TAG_MASK
        if tag == DAG_BVAR:
            return self.bvar(_s32(nodes[base + 1]))
        sgen = self._arena_gen
        if tag == DAG_SORT:
            h = self.leaf_for(dag.levels[_s32(nodes[base + 1])].sort())
        elif tag == DAG_CONST:
            name = dag.get_name(_s32(nodes[base + 1]))
            sub = (hdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
            if sub == 0:
                h = self.leaf_for(name.const_empty())
            elif sub == 1:
                h = self._const_leaf1(name, dag.levels[_s32(nodes[base + 2])])
            else:
                start = _s32(nodes[base + 2])
                lids = dag.level_ids
                levels = dag.levels
                cnt = _s32(lids[start])
                if cnt == 2:
                    h = self._const_leaf2(
                        name,
                        levels[_s32(lids[start + 1])],
                        levels[_s32(lids[start + 2])],
                    )
                else:
                    lvls = [levels[_s32(lids[start + 1 + i])] for i in range(cnt)]
                    h = self.leaf_for(Const(name, lvls))
        elif tag == DAG_LIT:
            h = self.leaf_for(dag.lits[_s32(nodes[base + 1])])
        else:
            raise AssertionError("invalid FlatDAG leaf tag %d" % tag)
        if (hdr & DAG_SHARED_BIT) != 0:
            self._dag_p_put(eidx, sgen, h)
        return h

    @dont_inline
    def _import_dag_non_app(self, dag, eidx, hdr, sgen):
        base = eidx * 3
        tag = hdr & DAG_TAG_MASK
        if tag == DAG_BVAR or tag == DAG_SORT or tag == DAG_CONST or tag == DAG_LIT:
            return self._import_dag_leaf(dag, eidx, hdr, base)
        nodes = dag.nodes
        if tag == DAG_LAM or tag == DAG_FORALL:
            ty_h = self._import_dag_rec(dag, _s32(nodes[base + 1]), sgen)
            body_h = self._import_dag_rec(dag, _s32(nodes[base + 2]), sgen)
            if tag == DAG_LAM:
                h = self.lam(_ANON_BINDER, ty_h, body_h)
            else:
                h = self.forall(_ANON_BINDER, ty_h, body_h)
        elif tag == DAG_PROJ:
            sh = self._import_dag_rec(dag, _s32(nodes[base + 1]), sgen)
            pidx = _s32(nodes[base + 2])
            ppairs = dag.proj_pairs
            h = self.proj(
                dag.get_name(_s32(ppairs[pidx << 1])),
                _s32(ppairs[(pidx << 1) + 1]), sh,
            )
        elif tag == DAG_LET:
            pidx = _s32(nodes[base + 2])
            lpairs = dag.let_pairs
            th = self._import_dag_rec(dag, _s32(nodes[base + 1]), sgen)
            vh = self._import_dag_rec(dag, _s32(lpairs[pidx << 1]), sgen)
            bh = self._import_dag_rec(dag, _s32(lpairs[(pidx << 1) + 1]), sgen)
            h = self.let(Name.ANONYMOUS, th, vh, bh)
        else:
            raise AssertionError("invalid FlatDAG tag %d" % tag)
        if (hdr & DAG_SHARED_BIT) != 0:
            self._dag_p_put(eidx, sgen, h)
        return h

    def _import_dag_rec(self, dag, eidx, sgen):
        nodes = dag.nodes
        ebase = eidx * 3
        hdr = _s32(nodes[ebase])
        if (hdr & DAG_SHARED_BIT) != 0:
            h = self._dag_p_get(eidx, sgen)
            if h != 0:
                return h
        tag = hdr & DAG_TAG_MASK
        if tag != DAG_APP:
            return self._import_dag_non_app(dag, eidx, hdr, sgen)
        fn_id = _s32(nodes[ebase + 1])
        fbase = fn_id * 3
        fn_hdr = _s32(nodes[fbase])
        if (fn_hdr & DAG_TAG_MASK) == DAG_APP:
            fn_h = (
                self._dag_p_get(fn_id, sgen)
                if (fn_hdr & DAG_SHARED_BIT) != 0 else 0
            )
            if fn_h == 0:
                mark = self._dag_spine_len
                top = mark
                spine = self._dag_spine
                if top + 2 > self._dag_spine_cap:
                    spine = self._grow_dag_spine(top + 2)
                spine[top] = _u32(eidx)
                spine[top + 1] = _u32(fn_id)
                top += 2
                cur = _s32(nodes[fbase + 1])
                head = 0
                while True:
                    cbase = cur * 3
                    chdr = _s32(nodes[cbase])
                    if (chdr & DAG_SHARED_BIT) != 0:
                        head = self._dag_p_get(cur, sgen)
                        if head != 0:
                            break
                    if (chdr & DAG_TAG_MASK) != DAG_APP:
                        if (chdr & DAG_TAG_MASK) == DAG_BVAR:
                            head = self.bvar(_s32(nodes[cbase + 1]))
                        else:
                            self._dag_spine_len = top
                            head = self._import_dag_non_app(dag, cur, chdr, sgen)
                        break
                    if top >= self._dag_spine_cap:
                        spine = self._grow_dag_spine(top + 1)
                    spine[top] = _u32(cur)
                    top += 1
                    cur = _s32(nodes[cbase + 1])
                while top > mark:
                    top -= 1
                    app_id = _s32(self._dag_spine[top])
                    app_base = app_id * 3
                    arg_id = _s32(nodes[app_base + 2])
                    abase = arg_id * 3
                    arghdr = _s32(nodes[abase])
                    if (arghdr & DAG_TAG_MASK) == DAG_BVAR:
                        arg_h = self.bvar(_s32(nodes[abase + 1]))
                    else:
                        arg_h = (
                            self._dag_p_get(arg_id, sgen)
                            if (arghdr & DAG_SHARED_BIT) != 0 else 0
                        )
                        if arg_h == 0:
                            self._dag_spine_len = top
                            if (arghdr & DAG_TAG_MASK) != DAG_APP:
                                arg_h = self._import_dag_non_app(dag, arg_id, arghdr, sgen)
                            else:
                                arg_h = self._import_dag_rec(dag, arg_id, sgen)
                    head = self._cons_app_fast(head, arg_h)
                    if (_s32(nodes[app_base]) & DAG_SHARED_BIT) != 0:
                        self._dag_p_put(app_id, sgen, head)
                self._dag_spine_len = mark
                return head
        elif (fn_hdr & DAG_TAG_MASK) == DAG_BVAR:
            fn_h = self.bvar(_s32(nodes[fbase + 1]))
        else:
            fn_h = (
                self._dag_p_get(fn_id, sgen)
                if (fn_hdr & DAG_SHARED_BIT) != 0 else 0
            )
            if fn_h == 0:
                fn_h = self._import_dag_non_app(dag, fn_id, fn_hdr, sgen)
        arg_id = _s32(nodes[ebase + 2])
        abase = arg_id * 3
        arghdr = _s32(nodes[abase])
        if (arghdr & DAG_TAG_MASK) == DAG_BVAR:
            arg_h = self.bvar(_s32(nodes[abase + 1]))
        else:
            arg_h = (
                self._dag_p_get(arg_id, sgen)
                if (arghdr & DAG_SHARED_BIT) != 0 else 0
            )
            if arg_h == 0:
                if (arghdr & DAG_TAG_MASK) != DAG_APP:
                    arg_h = self._import_dag_non_app(dag, arg_id, arghdr, sgen)
                else:
                    arg_h = self._import_dag_rec(dag, arg_id, sgen)
        head = self._cons_app_fast(fn_h, arg_h)
        if (hdr & DAG_SHARED_BIT) != 0:
            self._dag_p_put(eidx, sgen, head)
        return head

    def import_dag(self, dag, eidx):
        """Import closed `FlatDAG` node ``eidx`` directly into this arena."""
        if not self._dag_p:
            self._ensure_dag_caches()
        sgen = self._arena_gen
        mark = self._dag_spine_len
        try:
            return self._import_dag_rec(dag, eidx, sgen)
        finally:
            self._dag_spine_len = mark

    @dont_inline
    def _import_dag_with_levels_non_app(self, dag, eidx, hdr, params, clevels, lgen):
        nodes = dag.nodes
        base = eidx * 3
        tag = hdr & DAG_TAG_MASK
        np = len(params)
        if tag == DAG_CONST:
            name = dag.get_name(_s32(nodes[base + 1]))
            sub = (hdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
            levels = dag.levels
            if sub == 1:
                l0 = _subst_lvl_inline(
                    levels[_s32(nodes[base + 2])], params, clevels, np,
                )
                h = self._const_leaf1(name, l0)
            else:
                start = _s32(nodes[base + 2])
                lids = dag.level_ids
                cnt = _s32(lids[start])
                if cnt == 2:
                    l0 = _subst_lvl_inline(
                        levels[_s32(lids[start + 1])], params, clevels, np,
                    )
                    l1 = _subst_lvl_inline(
                        levels[_s32(lids[start + 2])], params, clevels, np,
                    )
                    h = self._const_leaf2(name, l0, l1)
                else:
                    lvls = [
                        _subst_lvl_inline(
                            levels[_s32(lids[start + 1 + i])], params, clevels, np,
                        )
                        for i in range(cnt)
                    ]
                    h = self.leaf_for(Const(name, lvls))
        elif tag == DAG_SORT:
            lvl = _subst_lvl_inline(
                dag.levels[_s32(nodes[base + 1])], params, clevels, np,
            )
            h = self.leaf_for(lvl.sort())
        elif tag == DAG_LAM or tag == DAG_FORALL:
            ty_h = self._import_dag_with_levels(
                dag, _s32(nodes[base + 1]), params, clevels, lgen,
            )
            body_h = self._import_dag_with_levels(
                dag, _s32(nodes[base + 2]), params, clevels, lgen,
            )
            if tag == DAG_LAM:
                h = self.lam(_ANON_BINDER, ty_h, body_h)
            else:
                h = self.forall(_ANON_BINDER, ty_h, body_h)
        elif tag == DAG_PROJ:
            sh = self._import_dag_with_levels(
                dag, _s32(nodes[base + 1]), params, clevels, lgen,
            )
            pidx = _s32(nodes[base + 2])
            ppairs = dag.proj_pairs
            h = self.proj(
                dag.get_name(_s32(ppairs[pidx << 1])),
                _s32(ppairs[(pidx << 1) + 1]), sh,
            )
        elif tag == DAG_LET:
            pidx = _s32(nodes[base + 2])
            lpairs = dag.let_pairs
            th = self._import_dag_with_levels(
                dag, _s32(nodes[base + 1]), params, clevels, lgen,
            )
            vh = self._import_dag_with_levels(
                dag, _s32(lpairs[pidx << 1]), params, clevels, lgen,
            )
            bh = self._import_dag_with_levels(
                dag, _s32(lpairs[(pidx << 1) + 1]), params, clevels, lgen,
            )
            h = self.let(Name.ANONYMOUS, th, vh, bh)
        else:
            return self._import_dag_leaf(dag, eidx, hdr, base)
        if (hdr & DAG_SHARED_BIT) != 0:
            self._dag_p_put(eidx, lgen, h)
        return h

    def _import_dag_with_levels(self, dag, eidx, params, clevels, lgen):
        nodes = dag.nodes
        ebase = eidx * 3
        hdr = _s32(nodes[ebase])
        sgen = self._arena_gen
        if (hdr & DAG_LP_BIT) == 0:
            return self._import_dag_rec(dag, eidx, sgen)
        if (hdr & DAG_SHARED_BIT) != 0:
            h = self._dag_p_get(eidx, lgen)
            if h != 0:
                return h
        if (hdr & DAG_TAG_MASK) != DAG_APP:
            return self._import_dag_with_levels_non_app(
                dag, eidx, hdr, params, clevels, lgen,
            )
        fn_id = _s32(nodes[ebase + 1])
        fbase = fn_id * 3
        fn_hdr = _s32(nodes[fbase])
        if (fn_hdr & DAG_LP_BIT) == 0:
            fn_h = self._import_dag_rec(dag, fn_id, sgen)
        elif (fn_hdr & DAG_TAG_MASK) == DAG_APP:
            fn_h = (
                self._dag_p_get(fn_id, lgen)
                if (fn_hdr & DAG_SHARED_BIT) != 0 else 0
            )
            if fn_h == 0:
                mark = self._dag_spine_len
                top = mark
                spine = self._dag_spine
                if top + 2 > self._dag_spine_cap:
                    spine = self._grow_dag_spine(top + 2)
                spine[top] = _u32(eidx)
                spine[top + 1] = _u32(fn_id)
                top += 2
                cur = _s32(nodes[fbase + 1])
                head = 0
                while True:
                    cbase = cur * 3
                    chdr = _s32(nodes[cbase])
                    if (chdr & DAG_LP_BIT) == 0:
                        if (chdr & DAG_TAG_MASK) == DAG_BVAR:
                            head = self.bvar(_s32(nodes[cbase + 1]))
                        else:
                            self._dag_spine_len = top
                            head = self._import_dag_rec(dag, cur, sgen)
                        break
                    if (chdr & DAG_SHARED_BIT) != 0:
                        head = self._dag_p_get(cur, lgen)
                        if head != 0:
                            break
                    if (chdr & DAG_TAG_MASK) != DAG_APP:
                        self._dag_spine_len = top
                        head = self._import_dag_with_levels_non_app(
                            dag, cur, chdr, params, clevels, lgen,
                        )
                        break
                    if top >= self._dag_spine_cap:
                        spine = self._grow_dag_spine(top + 1)
                    spine[top] = _u32(cur)
                    top += 1
                    cur = _s32(nodes[cbase + 1])
                while top > mark:
                    top -= 1
                    app_id = _s32(self._dag_spine[top])
                    app_base = app_id * 3
                    arg_id = _s32(nodes[app_base + 2])
                    abase = arg_id * 3
                    arghdr = _s32(nodes[abase])
                    if (arghdr & DAG_LP_BIT) == 0:
                        if (arghdr & DAG_TAG_MASK) == DAG_BVAR:
                            arg_h = self.bvar(_s32(nodes[abase + 1]))
                        else:
                            arg_h = (
                                self._dag_p_get(arg_id, sgen)
                                if (arghdr & DAG_SHARED_BIT) != 0 else 0
                            )
                            if arg_h == 0:
                                self._dag_spine_len = top
                                if (arghdr & DAG_TAG_MASK) != DAG_APP:
                                    arg_h = self._import_dag_non_app(
                                        dag, arg_id, arghdr, sgen,
                                    )
                                else:
                                    arg_h = self._import_dag_rec(dag, arg_id, sgen)
                    else:
                        arg_h = (
                            self._dag_p_get(arg_id, lgen)
                            if (arghdr & DAG_SHARED_BIT) != 0 else 0
                        )
                        if arg_h == 0:
                            self._dag_spine_len = top
                            if (arghdr & DAG_TAG_MASK) != DAG_APP:
                                arg_h = self._import_dag_with_levels_non_app(
                                    dag, arg_id, arghdr, params, clevels, lgen,
                                )
                            else:
                                arg_h = self._import_dag_with_levels(
                                    dag, arg_id, params, clevels, lgen,
                                )
                    head = self._cons_app_fast(head, arg_h)
                    if (_s32(nodes[app_base]) & DAG_SHARED_BIT) != 0:
                        self._dag_p_put(app_id, lgen, head)
                self._dag_spine_len = mark
                return head
        else:
            fn_h = (
                self._dag_p_get(fn_id, lgen)
                if (fn_hdr & DAG_SHARED_BIT) != 0 else 0
            )
            if fn_h == 0:
                fn_h = self._import_dag_with_levels_non_app(
                    dag, fn_id, fn_hdr, params, clevels, lgen,
                )
        arg_id = _s32(nodes[ebase + 2])
        abase = arg_id * 3
        arghdr = _s32(nodes[abase])
        if (arghdr & DAG_LP_BIT) == 0:
            if (arghdr & DAG_TAG_MASK) == DAG_BVAR:
                arg_h = self.bvar(_s32(nodes[abase + 1]))
            else:
                arg_h = (
                    self._dag_p_get(arg_id, sgen)
                    if (arghdr & DAG_SHARED_BIT) != 0 else 0
                )
                if arg_h == 0:
                    if (arghdr & DAG_TAG_MASK) != DAG_APP:
                        arg_h = self._import_dag_non_app(dag, arg_id, arghdr, sgen)
                    else:
                        arg_h = self._import_dag_rec(dag, arg_id, sgen)
        else:
            arg_h = (
                self._dag_p_get(arg_id, lgen)
                if (arghdr & DAG_SHARED_BIT) != 0 else 0
            )
            if arg_h == 0:
                if (arghdr & DAG_TAG_MASK) != DAG_APP:
                    arg_h = self._import_dag_with_levels_non_app(
                        dag, arg_id, arghdr, params, clevels, lgen,
                    )
                else:
                    arg_h = self._import_dag_with_levels(
                        dag, arg_id, params, clevels, lgen,
                    )
        head = self._cons_app_fast(fn_h, arg_h)
        if (hdr & DAG_SHARED_BIT) != 0:
            self._dag_p_put(eidx, lgen, head)
        return head

    def import_const_dag(self, const, decl, dag, root_id):
        """Import ``root_id`` from `FlatDAG`, substituting ``decl.levels`` ->
        ``const.levels``."""
        if not self._dag_p:
            self._ensure_dag_caches()
        params = decl.levels
        clevels = const.levels
        n = len(params)
        if len(clevels) != n:
            raise IncorrectLevelCount(const.name, n, len(clevels))
        if n == 0 or not dag.has_level_param(root_id):
            return self.import_dag(dag, root_id)
        if _is_identity_levels(params, clevels, n):
            return self.import_dag(dag, root_id)
        lgen = self._level_cache_gen(params, clevels)
        mark = self._dag_spine_len
        try:
            return self._import_dag_with_levels(
                dag, root_id, params, clevels, lgen,
            )
        finally:
            self._dag_spine_len = mark

    @dont_inline
    def _import_dag_fvars_non_app(self, dag, eidx, hdr, depth, dgen):
        nodes = dag.nodes
        base = eidx * 3
        tag = hdr & DAG_TAG_MASK
        if tag == DAG_BVAR:
            bid = _s32(nodes[base + 1])
            if bid < depth:
                return self.bvar(bid)
            rel = bid - depth
            nf = self._fvar_nf
            if rel < nf:
                return _s32(self._fvar_buf[nf - 1 - rel])
            return self.bvar(bid - nf)
        sgen = self._arena_gen
        if tag == DAG_LAM or tag == DAG_FORALL:
            ty_id = _s32(nodes[base + 1])
            body_id = _s32(nodes[base + 2])
            ty_h = self._import_dag_fvars_rec(dag, ty_id, depth, dgen)
            if (_s32(nodes[body_id * 3]) >> DAG_LBR_SHIFT) <= depth + 1:
                body_h = self._import_dag_rec(dag, body_id, sgen)
            else:
                ndepth = depth + 1
                ndgen = self._fvar_gen_for_depth(ndepth)
                body_h = self._import_dag_fvars_rec(dag, body_id, ndepth, ndgen)
            if tag == DAG_LAM:
                h = self.lam(_ANON_BINDER, ty_h, body_h)
            else:
                h = self.forall(_ANON_BINDER, ty_h, body_h)
        elif tag == DAG_PROJ:
            sh = self._import_dag_fvars_rec(
                dag, _s32(nodes[base + 1]), depth, dgen,
            )
            pidx = _s32(nodes[base + 2])
            ppairs = dag.proj_pairs
            h = self.proj(
                dag.get_name(_s32(ppairs[pidx << 1])),
                _s32(ppairs[(pidx << 1) + 1]), sh,
            )
        elif tag == DAG_LET:
            pidx = _s32(nodes[base + 2])
            lpairs = dag.let_pairs
            ty_id = _s32(nodes[base + 1])
            val_id = _s32(lpairs[pidx << 1])
            body_id = _s32(lpairs[(pidx << 1) + 1])
            th = self._import_dag_fvars_rec(dag, ty_id, depth, dgen)
            vh = self._import_dag_fvars_rec(dag, val_id, depth, dgen)
            if (_s32(nodes[body_id * 3]) >> DAG_LBR_SHIFT) <= depth + 1:
                bh = self._import_dag_rec(dag, body_id, sgen)
            else:
                ndepth = depth + 1
                ndgen = self._fvar_gen_for_depth(ndepth)
                bh = self._import_dag_fvars_rec(dag, body_id, ndepth, ndgen)
            h = self.let(Name.ANONYMOUS, th, vh, bh)
        else:
            return self._import_dag_leaf(dag, eidx, hdr, base)
        if dgen > 0 and (hdr & DAG_SHARED_BIT) != 0:
            self._dag_t_put(eidx, dgen, h)
        return h

    def _import_dag_fvars_rec(self, dag, eidx, depth, dgen):
        nodes = dag.nodes
        sgen = self._arena_gen
        ebase = eidx * 3
        hdr = _s32(nodes[ebase])
        if (hdr >> DAG_LBR_SHIFT) <= depth:
            return self._import_dag_rec(dag, eidx, sgen)
        if dgen > 0 and (hdr & DAG_SHARED_BIT) != 0:
            th = self._dag_t_get(eidx, dgen)
            if th != 0:
                return th
        tag = hdr & DAG_TAG_MASK
        if tag != DAG_APP:
            return self._import_dag_fvars_non_app(dag, eidx, hdr, depth, dgen)
        fvars = self._fvar_buf
        nf = self._fvar_nf
        fn_id = _s32(nodes[ebase + 1])
        fbase = fn_id * 3
        fn_hdr = _s32(nodes[fbase])
        if (fn_hdr >> DAG_LBR_SHIFT) <= depth:
            if (fn_hdr & DAG_TAG_MASK) == DAG_BVAR:
                fn_h = self.bvar(_s32(nodes[fbase + 1]))
            else:
                fn_h = (
                    self._dag_p_get(fn_id, sgen)
                    if (fn_hdr & DAG_SHARED_BIT) != 0 else 0
                )
                if fn_h == 0:
                    if (fn_hdr & DAG_TAG_MASK) != DAG_APP:
                        fn_h = self._import_dag_non_app(dag, fn_id, fn_hdr, sgen)
                    else:
                        fn_h = self._import_dag_rec(dag, fn_id, sgen)
        elif (fn_hdr & DAG_TAG_MASK) == DAG_APP:
            fn_h = 0
            if dgen > 0 and (fn_hdr & DAG_SHARED_BIT) != 0:
                fn_h = self._dag_t_get(fn_id, dgen)
            if fn_h == 0:
                mark = self._dag_spine_len
                top = mark
                spine = self._dag_spine
                if top + 2 > self._dag_spine_cap:
                    spine = self._grow_dag_spine(top + 2)
                spine[top] = _u32(eidx)
                spine[top + 1] = _u32(fn_id)
                top += 2
                cur = _s32(nodes[fbase + 1])
                head = 0
                while True:
                    cbase = cur * 3
                    chdr = _s32(nodes[cbase])
                    if (chdr >> DAG_LBR_SHIFT) <= depth:
                        if (chdr & DAG_TAG_MASK) == DAG_BVAR:
                            head = self.bvar(_s32(nodes[cbase + 1]))
                        else:
                            head = (
                                self._dag_p_get(cur, sgen)
                                if (chdr & DAG_SHARED_BIT) != 0 else 0
                            )
                            if head == 0:
                                self._dag_spine_len = top
                                if (chdr & DAG_TAG_MASK) != DAG_APP:
                                    head = self._import_dag_non_app(
                                        dag, cur, chdr, sgen,
                                    )
                                else:
                                    head = self._import_dag_rec(dag, cur, sgen)
                        break
                    if dgen > 0 and (chdr & DAG_SHARED_BIT) != 0:
                        head = self._dag_t_get(cur, dgen)
                        if head != 0:
                            break
                    ctag = chdr & DAG_TAG_MASK
                    if ctag == DAG_APP:
                        if top >= self._dag_spine_cap:
                            spine = self._grow_dag_spine(top + 1)
                        spine[top] = _u32(cur)
                        top += 1
                        cur = _s32(nodes[cbase + 1])
                        continue
                    if ctag == DAG_BVAR:
                        bid = _s32(nodes[cbase + 1])
                        rel = bid - depth
                        if rel < nf:
                            head = _s32(fvars[nf - 1 - rel])
                        else:
                            head = self.bvar(bid - nf)
                    else:
                        self._dag_spine_len = top
                        head = self._import_dag_fvars_non_app(
                            dag, cur, chdr, depth, dgen,
                        )
                    break
                while top > mark:
                    top -= 1
                    app_id = _s32(self._dag_spine[top])
                    app_base = app_id * 3
                    arg_id = _s32(nodes[app_base + 2])
                    abase = arg_id * 3
                    arghdr = _s32(nodes[abase])
                    if (arghdr >> DAG_LBR_SHIFT) <= depth:
                        if (arghdr & DAG_TAG_MASK) == DAG_BVAR:
                            arg_h = self.bvar(_s32(nodes[abase + 1]))
                        else:
                            arg_h = (
                                self._dag_p_get(arg_id, sgen)
                                if (arghdr & DAG_SHARED_BIT) != 0 else 0
                            )
                            if arg_h == 0:
                                self._dag_spine_len = top
                                if (arghdr & DAG_TAG_MASK) != DAG_APP:
                                    arg_h = self._import_dag_non_app(
                                        dag, arg_id, arghdr, sgen,
                                    )
                                else:
                                    arg_h = self._import_dag_rec(
                                        dag, arg_id, sgen,
                                    )
                    elif (arghdr & DAG_TAG_MASK) == DAG_BVAR:
                        bid = _s32(nodes[abase + 1])
                        rel = bid - depth
                        if rel < nf:
                            arg_h = _s32(fvars[nf - 1 - rel])
                        else:
                            arg_h = self.bvar(bid - nf)
                    else:
                        arg_h = 0
                        if dgen > 0 and (arghdr & DAG_SHARED_BIT) != 0:
                            arg_h = self._dag_t_get(arg_id, dgen)
                        if arg_h == 0:
                            self._dag_spine_len = top
                            if (arghdr & DAG_TAG_MASK) != DAG_APP:
                                arg_h = self._import_dag_fvars_non_app(
                                    dag, arg_id, arghdr, depth, dgen,
                                )
                            else:
                                arg_h = self._import_dag_fvars_rec(
                                    dag, arg_id, depth, dgen,
                                )
                    head = self._cons_app_fast(head, arg_h)
                    ahdr = _s32(nodes[app_base])
                    if dgen > 0 and (ahdr & DAG_SHARED_BIT) != 0:
                        self._dag_t_put(app_id, dgen, head)
                self._dag_spine_len = mark
                return head
        elif (fn_hdr & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[fbase + 1])
            rel = bid - depth
            if rel < nf:
                fn_h = _s32(fvars[nf - 1 - rel])
            else:
                fn_h = self.bvar(bid - nf)
        else:
            fn_h = self._import_dag_fvars_non_app(dag, fn_id, fn_hdr, depth, dgen)
        arg_id = _s32(nodes[ebase + 2])
        abase = arg_id * 3
        arghdr = _s32(nodes[abase])
        if (arghdr >> DAG_LBR_SHIFT) <= depth:
            if (arghdr & DAG_TAG_MASK) == DAG_BVAR:
                arg_h = self.bvar(_s32(nodes[abase + 1]))
            else:
                arg_h = (
                    self._dag_p_get(arg_id, sgen)
                    if (arghdr & DAG_SHARED_BIT) != 0 else 0
                )
                if arg_h == 0:
                    if (arghdr & DAG_TAG_MASK) != DAG_APP:
                        arg_h = self._import_dag_non_app(dag, arg_id, arghdr, sgen)
                    else:
                        arg_h = self._import_dag_rec(dag, arg_id, sgen)
        elif (arghdr & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[abase + 1])
            rel = bid - depth
            if rel < nf:
                arg_h = _s32(fvars[nf - 1 - rel])
            else:
                arg_h = self.bvar(bid - nf)
        else:
            arg_h = 0
            if dgen > 0 and (arghdr & DAG_SHARED_BIT) != 0:
                arg_h = self._dag_t_get(arg_id, dgen)
            if arg_h == 0:
                if (arghdr & DAG_TAG_MASK) != DAG_APP:
                    arg_h = self._import_dag_fvars_non_app(
                        dag, arg_id, arghdr, depth, dgen,
                    )
                else:
                    arg_h = self._import_dag_fvars_rec(dag, arg_id, depth, dgen)
        head = self._cons_app_fast(fn_h, arg_h)
        if dgen > 0 and (hdr & DAG_SHARED_BIT) != 0:
            self._dag_t_put(eidx, dgen, head)
        return head

    def import_dag_fvars_buf(self, dag, eidx, nf, fgen=0):
        """Import `FlatDAG` node ``eidx``, substituting loose bvars `0..nf-1`
        with `self._fvar_buf[0..nf-1]`."""
        if not self._dag_p:
            self._ensure_dag_caches()
        if nf == 0 or dag.loose_bvar_range(eidx) == 0:
            return self.import_dag(dag, eidx)
        nodes = dag.nodes
        hdr = _s32(nodes[eidx * 3])
        if (hdr & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[eidx * 3 + 1])
            if bid < nf:
                return _s32(self._fvar_buf[nf - 1 - bid])
            return self.bvar(bid - nf)
        self._fvar_nf = nf
        if fgen <= 0:
            fgen = -1
        elif self._fvar_base_gen == 0:
            self._fvar_base_gen = fgen
        mark = self._dag_spine_len
        try:
            return self._import_dag_fvars_rec(dag, eidx, 0, fgen)
        finally:
            self._dag_spine_len = mark

    @dont_inline
    def _import_dag_const_subst_non_app(self, dag, eidx, hdr, depth, dgen, lgen):
        nodes = dag.nodes
        base = eidx * 3
        tag = hdr & DAG_TAG_MASK
        if tag == DAG_BVAR:
            bid = _s32(nodes[base + 1])
            if bid < depth:
                return self.bvar(bid)
            rel = bid - depth
            m = self._cs_m
            if rel < m:
                return _s32(self._spine_buf[self._cs_base + rel])
            return self.bvar(bid - m)
        sgen = self._arena_gen
        if tag == DAG_LAM or tag == DAG_FORALL:
            ty_id = _s32(nodes[base + 1])
            body_id = _s32(nodes[base + 2])
            ty_h = self._import_dag_const_subst_rec(dag, ty_id, depth, dgen, lgen)
            bhdr = _s32(nodes[body_id * 3])
            ndepth = depth + 1
            if (bhdr >> DAG_LBR_SHIFT) <= ndepth:
                if lgen != 0 and (bhdr & DAG_LP_BIT) != 0:
                    body_h = self._import_dag_with_levels(
                        dag, body_id, self._cs_params, self._cs_clevels, lgen,
                    )
                else:
                    body_h = self._import_dag_rec(dag, body_id, sgen)
            else:
                ndgen = self._cs_gen_for_depth(ndepth)
                body_h = self._import_dag_const_subst_rec(
                    dag, body_id, ndepth, ndgen, lgen,
                )
            if tag == DAG_LAM:
                h = self.lam(_ANON_BINDER, ty_h, body_h)
            else:
                h = self.forall(_ANON_BINDER, ty_h, body_h)
        elif tag == DAG_PROJ:
            sh = self._import_dag_const_subst_rec(
                dag, _s32(nodes[base + 1]), depth, dgen, lgen,
            )
            pidx = _s32(nodes[base + 2])
            ppairs = dag.proj_pairs
            h = self.proj(
                dag.get_name(_s32(ppairs[pidx << 1])),
                _s32(ppairs[(pidx << 1) + 1]), sh,
            )
        elif tag == DAG_LET:
            pidx = _s32(nodes[base + 2])
            lpairs = dag.let_pairs
            ty_id = _s32(nodes[base + 1])
            val_id = _s32(lpairs[pidx << 1])
            body_id = _s32(lpairs[(pidx << 1) + 1])
            th = self._import_dag_const_subst_rec(dag, ty_id, depth, dgen, lgen)
            vh = self._import_dag_const_subst_rec(dag, val_id, depth, dgen, lgen)
            bhdr = _s32(nodes[body_id * 3])
            ndepth = depth + 1
            if (bhdr >> DAG_LBR_SHIFT) <= ndepth:
                if lgen != 0 and (bhdr & DAG_LP_BIT) != 0:
                    bh = self._import_dag_with_levels(
                        dag, body_id, self._cs_params, self._cs_clevels, lgen,
                    )
                else:
                    bh = self._import_dag_rec(dag, body_id, sgen)
            else:
                ndgen = self._cs_gen_for_depth(ndepth)
                bh = self._import_dag_const_subst_rec(
                    dag, body_id, ndepth, ndgen, lgen,
                )
            h = self.let(Name.ANONYMOUS, th, vh, bh)
        else:
            return self._import_dag_leaf(dag, eidx, hdr, base)
        if dgen > 0 and (hdr & DAG_SHARED_BIT) != 0:
            self._dag_t_put(eidx, dgen, h)
        return h

    def _import_dag_const_subst_rec(self, dag, eidx, depth, dgen, lgen):
        nodes = dag.nodes
        sgen = self._arena_gen
        ebase = eidx * 3
        hdr = _s32(nodes[ebase])
        if (hdr >> DAG_LBR_SHIFT) <= depth:
            if lgen != 0 and (hdr & DAG_LP_BIT) != 0:
                return self._import_dag_with_levels(
                    dag, eidx, self._cs_params, self._cs_clevels, lgen,
                )
            return self._import_dag_rec(dag, eidx, sgen)
        if dgen > 0 and (hdr & DAG_SHARED_BIT) != 0:
            th = self._dag_t_get(eidx, dgen)
            if th != 0:
                return th
        tag = hdr & DAG_TAG_MASK
        if tag != DAG_APP:
            return self._import_dag_const_subst_non_app(
                dag, eidx, hdr, depth, dgen, lgen,
            )
        sbuf = self._spine_buf
        cs_base = self._cs_base
        m = self._cs_m
        fn_id = _s32(nodes[ebase + 1])
        fbase = fn_id * 3
        fn_hdr = _s32(nodes[fbase])
        if (fn_hdr >> DAG_LBR_SHIFT) <= depth:
            if (fn_hdr & DAG_TAG_MASK) == DAG_BVAR:
                fn_h = self.bvar(_s32(nodes[fbase + 1]))
            elif lgen != 0 and (fn_hdr & DAG_LP_BIT) != 0:
                fn_h = (
                    self._dag_p_get(fn_id, lgen)
                    if (fn_hdr & DAG_SHARED_BIT) != 0 else 0
                )
                if fn_h == 0:
                    if (fn_hdr & DAG_TAG_MASK) != DAG_APP:
                        fn_h = self._import_dag_with_levels_non_app(
                            dag, fn_id, fn_hdr,
                            self._cs_params, self._cs_clevels, lgen,
                        )
                    else:
                        fn_h = self._import_dag_with_levels(
                            dag, fn_id, self._cs_params, self._cs_clevels, lgen,
                        )
            else:
                fn_h = (
                    self._dag_p_get(fn_id, sgen)
                    if (fn_hdr & DAG_SHARED_BIT) != 0 else 0
                )
                if fn_h == 0:
                    if (fn_hdr & DAG_TAG_MASK) != DAG_APP:
                        fn_h = self._import_dag_non_app(dag, fn_id, fn_hdr, sgen)
                    else:
                        fn_h = self._import_dag_rec(dag, fn_id, sgen)
        elif (fn_hdr & DAG_TAG_MASK) == DAG_APP:
            fn_h = 0
            if dgen > 0 and (fn_hdr & DAG_SHARED_BIT) != 0:
                fn_h = self._dag_t_get(fn_id, dgen)
            if fn_h == 0:
                mark = self._dag_spine_len
                top = mark
                spine = self._dag_spine
                if top + 2 > self._dag_spine_cap:
                    spine = self._grow_dag_spine(top + 2)
                spine[top] = _u32(eidx)
                spine[top + 1] = _u32(fn_id)
                top += 2
                cur = _s32(nodes[fbase + 1])
                head = 0
                while True:
                    cbase = cur * 3
                    chdr = _s32(nodes[cbase])
                    if (chdr >> DAG_LBR_SHIFT) <= depth:
                        if (chdr & DAG_TAG_MASK) == DAG_BVAR:
                            head = self.bvar(_s32(nodes[cbase + 1]))
                        elif lgen != 0 and (chdr & DAG_LP_BIT) != 0:
                            head = (
                                self._dag_p_get(cur, lgen)
                                if (chdr & DAG_SHARED_BIT) != 0 else 0
                            )
                            if head == 0:
                                self._dag_spine_len = top
                                if (chdr & DAG_TAG_MASK) != DAG_APP:
                                    head = self._import_dag_with_levels_non_app(
                                        dag, cur, chdr,
                                        self._cs_params, self._cs_clevels, lgen,
                                    )
                                else:
                                    head = self._import_dag_with_levels(
                                        dag, cur, self._cs_params, self._cs_clevels, lgen,
                                    )
                        else:
                            head = (
                                self._dag_p_get(cur, sgen)
                                if (chdr & DAG_SHARED_BIT) != 0 else 0
                            )
                            if head == 0:
                                self._dag_spine_len = top
                                if (chdr & DAG_TAG_MASK) != DAG_APP:
                                    head = self._import_dag_non_app(
                                        dag, cur, chdr, sgen,
                                    )
                                else:
                                    head = self._import_dag_rec(dag, cur, sgen)
                        break
                    if dgen > 0 and (chdr & DAG_SHARED_BIT) != 0:
                        head = self._dag_t_get(cur, dgen)
                        if head != 0:
                            break
                    ctag = chdr & DAG_TAG_MASK
                    if ctag == DAG_APP:
                        if top >= self._dag_spine_cap:
                            spine = self._grow_dag_spine(top + 1)
                        spine[top] = _u32(cur)
                        top += 1
                        cur = _s32(nodes[cbase + 1])
                        continue
                    if ctag == DAG_BVAR:
                        bid = _s32(nodes[cbase + 1])
                        rel = bid - depth
                        if rel < m:
                            head = _s32(sbuf[cs_base + rel])
                        else:
                            head = self.bvar(bid - m)
                    else:
                        self._dag_spine_len = top
                        head = self._import_dag_const_subst_non_app(
                            dag, cur, chdr, depth, dgen, lgen,
                        )
                    break
                while top > mark:
                    top -= 1
                    app_id = _s32(self._dag_spine[top])
                    app_base = app_id * 3
                    arg_id = _s32(nodes[app_base + 2])
                    abase = arg_id * 3
                    arghdr = _s32(nodes[abase])
                    if (arghdr >> DAG_LBR_SHIFT) <= depth:
                        if (arghdr & DAG_TAG_MASK) == DAG_BVAR:
                            arg_h = self.bvar(_s32(nodes[abase + 1]))
                        elif lgen != 0 and (arghdr & DAG_LP_BIT) != 0:
                            arg_h = (
                                self._dag_p_get(arg_id, lgen)
                                if (arghdr & DAG_SHARED_BIT) != 0 else 0
                            )
                            if arg_h == 0:
                                self._dag_spine_len = top
                                if (arghdr & DAG_TAG_MASK) != DAG_APP:
                                    arg_h = self._import_dag_with_levels_non_app(
                                        dag, arg_id, arghdr,
                                        self._cs_params, self._cs_clevels, lgen,
                                    )
                                else:
                                    arg_h = self._import_dag_with_levels(
                                        dag, arg_id, self._cs_params, self._cs_clevels, lgen,
                                    )
                        else:
                            arg_h = (
                                self._dag_p_get(arg_id, sgen)
                                if (arghdr & DAG_SHARED_BIT) != 0 else 0
                            )
                            if arg_h == 0:
                                self._dag_spine_len = top
                                if (arghdr & DAG_TAG_MASK) != DAG_APP:
                                    arg_h = self._import_dag_non_app(
                                        dag, arg_id, arghdr, sgen,
                                    )
                                else:
                                    arg_h = self._import_dag_rec(dag, arg_id, sgen)
                    elif (arghdr & DAG_TAG_MASK) == DAG_BVAR:
                        bid = _s32(nodes[abase + 1])
                        rel = bid - depth
                        if rel < m:
                            arg_h = _s32(sbuf[cs_base + rel])
                        else:
                            arg_h = self.bvar(bid - m)
                    else:
                        arg_h = 0
                        if dgen > 0 and (arghdr & DAG_SHARED_BIT) != 0:
                            arg_h = self._dag_t_get(arg_id, dgen)
                        if arg_h == 0:
                            self._dag_spine_len = top
                            if (arghdr & DAG_TAG_MASK) != DAG_APP:
                                arg_h = self._import_dag_const_subst_non_app(
                                    dag, arg_id, arghdr, depth, dgen, lgen,
                                )
                            else:
                                arg_h = self._import_dag_const_subst_rec(
                                    dag, arg_id, depth, dgen, lgen,
                                )
                    head = self._cons_app_fast(head, arg_h)
                    ahdr = _s32(nodes[app_base])
                    if dgen > 0 and (ahdr & DAG_SHARED_BIT) != 0:
                        self._dag_t_put(app_id, dgen, head)
                self._dag_spine_len = mark
                return head
        elif (fn_hdr & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[fbase + 1])
            rel = bid - depth
            if rel < m:
                fn_h = _s32(sbuf[cs_base + rel])
            else:
                fn_h = self.bvar(bid - m)
        else:
            fn_h = self._import_dag_const_subst_non_app(
                dag, fn_id, fn_hdr, depth, dgen, lgen,
            )
        arg_id = _s32(nodes[ebase + 2])
        abase = arg_id * 3
        arghdr = _s32(nodes[abase])
        if (arghdr >> DAG_LBR_SHIFT) <= depth:
            if (arghdr & DAG_TAG_MASK) == DAG_BVAR:
                arg_h = self.bvar(_s32(nodes[abase + 1]))
            elif lgen != 0 and (arghdr & DAG_LP_BIT) != 0:
                arg_h = (
                    self._dag_p_get(arg_id, lgen)
                    if (arghdr & DAG_SHARED_BIT) != 0 else 0
                )
                if arg_h == 0:
                    if (arghdr & DAG_TAG_MASK) != DAG_APP:
                        arg_h = self._import_dag_with_levels_non_app(
                            dag, arg_id, arghdr,
                            self._cs_params, self._cs_clevels, lgen,
                        )
                    else:
                        arg_h = self._import_dag_with_levels(
                            dag, arg_id, self._cs_params, self._cs_clevels, lgen,
                        )
            else:
                arg_h = (
                    self._dag_p_get(arg_id, sgen)
                    if (arghdr & DAG_SHARED_BIT) != 0 else 0
                )
                if arg_h == 0:
                    if (arghdr & DAG_TAG_MASK) != DAG_APP:
                        arg_h = self._import_dag_non_app(dag, arg_id, arghdr, sgen)
                    else:
                        arg_h = self._import_dag_rec(dag, arg_id, sgen)
        elif (arghdr & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[abase + 1])
            rel = bid - depth
            if rel < m:
                arg_h = _s32(sbuf[cs_base + rel])
            else:
                arg_h = self.bvar(bid - m)
        else:
            arg_h = 0
            if dgen > 0 and (arghdr & DAG_SHARED_BIT) != 0:
                arg_h = self._dag_t_get(arg_id, dgen)
            if arg_h == 0:
                if (arghdr & DAG_TAG_MASK) != DAG_APP:
                    arg_h = self._import_dag_const_subst_non_app(
                        dag, arg_id, arghdr, depth, dgen, lgen,
                    )
                else:
                    arg_h = self._import_dag_const_subst_rec(
                        dag, arg_id, depth, dgen, lgen,
                    )
        head = self._cons_app_fast(fn_h, arg_h)
        if dgen > 0 and (hdr & DAG_SHARED_BIT) != 0:
            self._dag_t_put(eidx, dgen, head)
        return head

    @dont_inline
    def import_const_dag_subst_buf(self, const, decl, dag, root_id, arg_base, m):
        """Import `FlatDAG` node ``root_id`` instantiated with ``const.levels``
        while simultaneously substituting ``BVar(k) -> _spine_buf[arg_base + k]``
        (``0 <= k < m``) in a single pass."""
        if not self._dag_p:
            self._ensure_dag_caches()
        params = decl.levels
        np = len(params)
        clevels = const.levels
        if len(clevels) != np:
            raise IncorrectLevelCount(const.name, np, len(clevels))
        if m == 0 or dag.loose_bvar_range(root_id) == 0:
            return self.import_const_dag(const, decl, dag, root_id)
        nodes = dag.nodes
        hdr = _s32(nodes[root_id * 3])
        if (hdr & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[root_id * 3 + 1])
            return self.spine_arg(arg_base + bid) if bid < m else self.bvar(bid - m)
        has_lp = False
        lgen = 0
        if np > 0 and (hdr & DAG_LP_BIT) != 0:
            if not _is_identity_levels(params, clevels, np):
                has_lp = True
                lgen = self._level_cache_gen(params, clevels)
        fgen = _next_cache_gen()
        if has_lp:
            self._cs_params = params
            self._cs_clevels = clevels
            self._cs_has_lp = True
            self._cs_lgen = lgen
        else:
            self._cs_has_lp = False
            self._cs_lgen = 0
        self._cs_base = arg_base
        self._cs_m = m
        self._cs_base_gen = fgen
        mark = self._dag_spine_len
        try:
            return self._import_dag_const_subst_rec(dag, root_id, 0, fgen, lgen)
        finally:
            self._dag_spine_len = mark
            self._clear_cs_state()
