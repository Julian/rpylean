"""
Zero-allocation structural pattern-equality mixin and factory for `ExprArena`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean.objects import (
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
    App,
    BVar,
    Const,
    ForAll,
    FunBase,
    Lambda,
    Let,
    LitNat,
    LitStr,
    Proj,
    Sort,
    _CLOSED_GROUND_MASK,
)

from rpylean._kernel._ll import (
    F_A,
    F_B,
    KIND_APP,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    _KIND_MASK,
    _LVL_TAG_PARAM,
    _TABLE_SLOT_MASK,
    _level_subst_eq,
    _s32,
    _subst_lvl_inline,
    is_leaf,
    leaf_index,
    rec_index,
)


class _PatEqMixin(object):
    """Zero-allocation structural pattern equality for `ExprArena`."""

    @dont_inline
    def inst_eq_buf(self, pat, start, n, target):
        """Return True only when ``instantiate_multi_buf(pat, start, n, 0)``
        would produce the exact handle ``target``, without allocating records
        or probing consing tables. Bounded by a step budget so heavily shared
        DAGs fall back cleanly to memoized instantiation."""
        return self._inst_eq_d0(
            pat, rffi.ptradd(self._spine_buf, start), n, target, 512,
        ) >= 0

    @dont_inline
    def ast_inst_eq_buf(self, pat, params, clevels, start, n, target):
        """Return True only when instantiating raw AST ``pat`` with universe
        levels ``params -> clevels`` and ``_spine_buf[start:start+n]`` produces
        a term structurally equal to handle ``target`` (modulo binder names/info),
        without importing ``pat`` or allocating any `ExprArena` records."""
        self._pe_params = params
        self._pe_clevels = clevels
        sub_buf = rffi.ptradd(self._spine_buf, start)
        if self._cow_mode:
            res = self._ast_inst_eq_d0_cow(
                pat, sub_buf, n, target, 512,
            ) >= 0
        else:
            res = self._ast_inst_eq_d0(
                pat, sub_buf, n, target, 512,
            ) >= 0
        self._pe_params = None
        self._pe_clevels = None
        return res

    def ast_inst_eq_inst_buf(self, pat, params, clevels, s1, n1, h2, s2, n2):
        """Return True only when instantiating raw AST ``pat`` with levels
        ``params -> clevels`` and ``_spine_buf[s1:s1+n1]`` produces a term
        structurally equal to ``instantiate_multi_buf(h2, s2, n2, 0)`` (modulo
        binder names/info), without importing ``pat`` or allocating records."""
        return self._ast_inst_eq_inst_packed(
            pat, params, clevels, (s1 << 32) | n1, h2, (s2 << 32) | n2,
        )

    @dont_inline
    def _ast_inst_eq_inst_packed(self, pat, params, clevels, sn1, h2, sn2):
        self._pe_params = params
        self._pe_clevels = clevels
        if self._cow_mode:
            res = self._ast_inst_eq_inst_cow(
                pat, self._spine_buf, sn1, h2, sn2, 0, 512,
            ) >= 0
        else:
            res = self._ast_inst_eq_inst(
                pat, self._spine_buf, sn1, h2, sn2, 0, 512,
            ) >= 0
        self._pe_params = None
        self._pe_clevels = None
        return res

    def inst_eq_inst_buf(self, p1, s1, n1, p2, s2, n2):
        """Return True only when ``instantiate_multi_buf(p1, s1, n1, 0)`` and
        ``instantiate_multi_buf(p2, s2, n2, 0)`` would produce the exact same
        handle, without allocating records or probing consing tables. Bounded
        by a step budget so heavily shared DAGs fall back cleanly."""
        return self._inst_eq_inst_d0(
            p1, self._spine_buf, (s1 << 32) | n1, p2, (s2 << 32) | n2, 512,
        ) >= 0

    @dont_inline
    def dag_inst_eq_buf(self, dag, pat_id, params, clevels, start, n, target):
        """Return True only when instantiating `FlatDAG` node ``pat_id`` with
        universe levels ``params -> clevels`` and ``_spine_buf[start:start+n]``
        produces a term structurally equal to handle ``target`` (modulo binder
        names/info), without importing ``pat_id`` or allocating records."""
        self._pe_params = params
        self._pe_clevels = clevels
        sub_buf = rffi.ptradd(self._spine_buf, start)
        res = self._dag_inst_eq_d0(dag, pat_id, sub_buf, n, target, 512) >= 0
        self._pe_params = None
        self._pe_clevels = None
        return res

    @always_inline
    def _dag_match_lvl(self, pl, tl, has_lp):
        if not has_lp:
            return pl is tl or pl.eq(tl)
        params = self._pe_params
        clevels = self._pe_clevels
        assert params is not None and clevels is not None
        if rffi.cast(lltype.Signed, pl._subst_tag) <= _LVL_TAG_PARAM:
            sub = _subst_lvl_inline(pl, params, clevels, len(params))
            return sub is tl or sub.eq(tl)
        return _level_subst_eq(pl, params, clevels, tl)

    @always_inline
    def _dag_match_const_levels(self, dag, pat_id, hdr, target, budget):
        if not is_leaf(target):
            return -1
        te = self.leaves[leaf_index(target)]
        if not isinstance(te, Const):
            return -1
        nodes = dag.nodes
        base = pat_id * 3
        if dag.names[_s32(nodes[base + 1])] is not te.name:
            return -1
        sub = (hdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
        tlvls = te.levels
        nt = len(tlvls)
        if sub == 0:
            return budget if nt == 0 else -1
        dlevels = dag.levels
        has_lp = (hdr & DAG_LP_BIT) != 0
        if sub == 1:
            if nt != 1:
                return -1
            pl0 = dlevels[_s32(nodes[base + 2])]
            return budget if self._dag_match_lvl(pl0, tlvls[0], has_lp) else -1
        lo = _s32(nodes[base + 2])
        lids = dag.level_ids
        nl = _s32(lids[lo])
        if nl != nt:
            return -1
        k = 0
        while k < nl:
            pl = dlevels[_s32(lids[lo + 1 + k])]
            if not self._dag_match_lvl(pl, tlvls[k], has_lp):
                return -1
            k += 1
        return budget

    def _dag_inst_eq_d0(self, dag, pat_id, buf, n, target, budget):
        nodes = dag.nodes
        recs = self.recs
        leaf_meta = self.leaf_meta
        arena_gen = self._arena_gen
        has_cache = bool(self._dag_p)
        while True:
            hdr = _s32(nodes[pat_id * 3])
            if has_cache and (hdr & ~0x3F) == DAG_SHARED_BIT:
                ch = self._dag_p_get(pat_id, arena_gen)
                if ch != 0:
                    return budget if ch == target else -1
            tag = hdr & DAG_TAG_MASK
            if tag == DAG_APP:
                if is_leaf(target):
                    return -1
                tbase = rec_index(target) << 2
                if (_s32(recs[tbase]) & _KIND_MASK) != KIND_APP:
                    return -1
                cur_id = pat_id
                while True:
                    if budget <= 0:
                        return -1
                    budget -= 1
                    cbase = cur_id * 3
                    pa_id = _s32(nodes[cbase + 2])
                    tb = _s32(recs[tbase + F_B])
                    pa_hdr = _s32(nodes[pa_id * 3])
                    if (pa_hdr & DAG_TAG_MASK) == DAG_BVAR:
                        bid = _s32(nodes[pa_id * 3 + 1])
                        if bid < n:
                            if _s32(buf[bid]) != tb:
                                return -1
                        else:
                            if (not is_leaf(tb)
                                    or (_s32(leaf_meta[leaf_index(tb)]) >> 1) - 1 != bid - n):
                                return -1
                    elif has_cache and (pa_hdr & ~0x3F) == DAG_SHARED_BIT:
                        ch = self._dag_p_get(pa_id, arena_gen)
                        if ch != 0:
                            if ch != tb:
                                return -1
                        else:
                            budget = self._dag_inst_eq_d0(
                                dag, pa_id, buf, n, tb, budget,
                            )
                            if budget < 0:
                                return -1
                    else:
                        budget = self._dag_inst_eq_d0(
                            dag, pa_id, buf, n, tb, budget,
                        )
                        if budget < 0:
                            return -1
                    pf_id = _s32(nodes[cbase + 1])
                    ta = _s32(recs[tbase + F_A])
                    if (_s32(nodes[pf_id * 3]) & DAG_TAG_MASK) == DAG_APP:
                        if is_leaf(ta):
                            return -1
                        tbase = rec_index(ta) << 2
                        if (_s32(recs[tbase]) & _KIND_MASK) != KIND_APP:
                            return -1
                        cur_id = pf_id
                        continue
                    pat_id = pf_id
                    target = ta
                    break
                continue
            if tag == DAG_BVAR:
                bid = _s32(nodes[pat_id * 3 + 1])
                if bid < n:
                    return budget if _s32(buf[bid]) == target else -1
                if not is_leaf(target):
                    return -1
                return (
                    budget
                    if (_s32(leaf_meta[leaf_index(target)]) >> 1) - 1 == bid - n
                    else -1
                )
            if tag == DAG_CONST:
                return self._dag_match_const_levels(dag, pat_id, hdr, target, budget)
            return self._dag_inst_eq_depth(dag, pat_id, buf, n, target, 0, budget)

    @dont_inline
    def _dag_inst_eq_depth(self, dag, pat_id, buf, n, target, depth, budget):
        nodes = dag.nodes
        recs = self.recs
        leaf_meta = self.leaf_meta
        arena_gen = self._arena_gen
        has_cache = bool(self._dag_p)
        while True:
            base = pat_id * 3
            hdr = _s32(nodes[base])
            if (has_cache and (hdr & DAG_SHARED_BIT) != 0
                    and (hdr >> DAG_LBR_SHIFT) <= depth
                    and (hdr & DAG_LP_BIT) == 0):
                ch = self._dag_p_get(pat_id, arena_gen)
                if ch != 0:
                    return budget if ch == target else -1
            tag = hdr & DAG_TAG_MASK
            if tag == DAG_BVAR:
                bid = _s32(nodes[base + 1])
                if bid < depth:
                    if not is_leaf(target):
                        return -1
                    return (
                        budget
                        if (_s32(leaf_meta[leaf_index(target)]) >> 1) - 1 == bid
                        else -1
                    )
                rel = bid - depth
                if rel < n:
                    if depth == 0:
                        return budget if _s32(buf[rel]) == target else -1
                    sub = _s32(buf[rel])
                    if self.loose_bvar_range(sub) == 0:
                        return budget if sub == target else -1
                    return -1
                if not is_leaf(target):
                    return -1
                return (
                    budget
                    if (_s32(leaf_meta[leaf_index(target)]) >> 1) - 1 == bid - n
                    else -1
                )
            if tag == DAG_CONST:
                return self._dag_match_const_levels(dag, pat_id, hdr, target, budget)
            if tag == DAG_APP:
                if is_leaf(target):
                    return -1
                tbase = rec_index(target) << 2
                if (_s32(recs[tbase]) & _KIND_MASK) != KIND_APP:
                    return -1
                if budget <= 0:
                    return -1
                budget -= 1
                budget = self._dag_inst_eq_depth(
                    dag, _s32(nodes[base + 2]), buf, n,
                    _s32(recs[tbase + F_B]), depth, budget,
                )
                if budget < 0:
                    return -1
                pat_id = _s32(nodes[base + 1])
                target = _s32(recs[tbase + F_A])
                continue
            if tag == DAG_FORALL or tag == DAG_LAM:
                if is_leaf(target):
                    return -1
                tbase = rec_index(target) << 2
                tk = _s32(recs[tbase]) & _KIND_MASK
                if (tag == DAG_FORALL and tk != KIND_FORALL) or (
                        tag == DAG_LAM and tk != KIND_LAMBDA):
                    return -1
                if budget <= 0:
                    return -1
                budget -= 1
                budget = self._dag_inst_eq_depth(
                    dag, _s32(nodes[base + 1]), buf, n,
                    _s32(recs[tbase + F_A]), depth, budget,
                )
                if budget < 0:
                    return -1
                pat_id = _s32(nodes[base + 2])
                target = _s32(recs[tbase + F_B])
                depth += 1
                continue
            if tag == DAG_SORT:
                if not is_leaf(target):
                    return -1
                te = self.leaves[leaf_index(target)]
                if not isinstance(te, Sort):
                    return -1
                pl = dag.levels[_s32(nodes[base + 1])]
                tl = te.level
                if (hdr & DAG_LP_BIT) == 0:
                    return budget if (pl is tl or pl.eq(tl)) else -1
                params = self._pe_params
                clevels = self._pe_clevels
                assert params is not None and clevels is not None
                if rffi.cast(lltype.Signed, pl._subst_tag) <= _LVL_TAG_PARAM:
                    sub = _subst_lvl_inline(pl, params, clevels, len(params))
                    return budget if (sub is tl or sub.eq(tl)) else -1
                return budget if _level_subst_eq(pl, params, clevels, tl) else -1
            if tag == DAG_PROJ:
                if is_leaf(target):
                    return -1
                tbase = rec_index(target) << 2
                if (_s32(recs[tbase]) & _KIND_MASK) != KIND_PROJ:
                    return -1
                if budget <= 0:
                    return -1
                budget -= 1
                pidx = _s32(nodes[base + 2])
                ppairs = dag.proj_pairs
                if _s32(ppairs[(pidx << 1) + 1]) != self.proj_index(target):
                    return -1
                if dag.names[_s32(ppairs[pidx << 1])] is not self.name_of(target):
                    return -1
                pat_id = _s32(nodes[base + 1])
                target = _s32(recs[tbase + F_A])
                continue
            if tag == DAG_LET:
                if is_leaf(target):
                    return -1
                tbase = rec_index(target) << 2
                if (_s32(recs[tbase]) & _KIND_MASK) != KIND_LET:
                    return -1
                if budget <= 0:
                    return -1
                budget -= 1
                pidx = _s32(nodes[base + 2])
                lpairs = dag.let_pairs
                budget = self._dag_inst_eq_depth(
                    dag, _s32(nodes[base + 1]), buf, n,
                    _s32(recs[tbase + F_A]), depth, budget,
                )
                if budget < 0:
                    return -1
                pair = _s32(recs[tbase + F_B])
                budget = self._dag_inst_eq_depth(
                    dag, _s32(lpairs[pidx << 1]), buf, n,
                    self.field_a(pair), depth, budget,
                )
                if budget < 0:
                    return -1
                pat_id = _s32(lpairs[(pidx << 1) + 1])
                target = self.field_b(pair)
                depth += 1
                continue
            if tag == DAG_LIT:
                if not is_leaf(target):
                    return -1
                te = self.leaves[leaf_index(target)]
                le = dag.lits[_s32(nodes[base + 1])]
                if le is te:
                    return budget
                if te.__class__ is le.__class__ and le.syntactic_eq(te):
                    return budget
                return -1
            return -1


def _install_ast_inst_eq(arena_cls, cow):
    """Import-time factory installing `_ast_inst_eq_d0`, `_ast_inst_eq_d0_cold`,
    `_ast_inst_eq_depth`, `_ast_inst_eq_cold`, and `_ast_inst_eq_inst`
    (`cow=False`) or their `_cow` counterparts (`cow=True`). Keeping the hot
    `depth == 0` `App`/`Const`/`BVar` path specialized and free of `depth`,
    `ForAll`/`Lambda`, and `Sort` cuts register spills and branches on every
    `App` argument."""
    suffix = "_cow" if cow else ""

    @always_inline
    def _match_const_levels(self, pat, target, budget):
        if not is_leaf(target):
            return -1
        te = self.leaves[leaf_index(target)]
        if not isinstance(te, Const):
            return -1
        if pat.name is not te.name:
            return -1
        plvls = pat.levels
        tlvls = te.levels
        nl = len(plvls)
        if nl != len(tlvls):
            return -1
        if nl == 0:
            return budget
        if not pat.has_level_param():
            k = 0
            while k < nl:
                if plvls[k] is not tlvls[k] and not plvls[k].eq(tlvls[k]):
                    return -1
                k += 1
            return budget
        params = self._pe_params
        clevels = self._pe_clevels
        assert params is not None and clevels is not None
        np = len(params)
        k = 0
        while k < nl:
            pl = plvls[k]
            tl = tlvls[k]
            if rffi.cast(lltype.Signed, pl._subst_tag) <= _LVL_TAG_PARAM:
                sub = _subst_lvl_inline(pl, params, clevels, np)
                if sub is not tl and not sub.eq(tl):
                    return -1
            elif not _level_subst_eq(pl, params, clevels, tl):
                return -1
            k += 1
        return budget

    @always_inline
    def _ast_eq_dispatch(self, pat, buf, start, n, target, depth, budget):
        sub_buf = rffi.ptradd(buf, start)
        if depth == 0:
            return _ast_inst_eq_d0(self, pat, sub_buf, n, target, budget)
        return _ast_inst_eq_depth(
            self, pat, sub_buf, n, target, depth, budget,
        )

    def _ast_inst_eq_d0(self, pat, buf, n, target, budget):
        recs = self.recs
        leaf_meta = self.leaf_meta
        arena_gen = self._arena_gen
        while True:
            if (pat._packed & _CLOSED_GROUND_MASK) == 0:
                if not cow:
                    c = pat._cache
                    if (c >> 32) == arena_gen:
                        return budget if (c & _TABLE_SLOT_MASK) == target else -1
                else:
                    ch = self._cached_id_cow(pat)
                    if ch != 0:
                        return budget if ch == target else -1
            if isinstance(pat, App):
                if is_leaf(target):
                    return -1
                tbase = rec_index(target) << 2
                if (_s32(recs[tbase]) & _KIND_MASK) != KIND_APP:
                    return -1
                cur = pat
                while True:
                    if budget <= 0:
                        return -1
                    budget -= 1
                    pa = cur.arg
                    tb = _s32(recs[tbase + F_B])
                    if isinstance(pa, BVar):
                        bid = pa.id
                        if bid < n:
                            if _s32(buf[bid]) != tb:
                                return -1
                        elif not (is_leaf(tb)
                                  and _s32(leaf_meta[leaf_index(tb)]) == ((bid - n + 1) << 1)):
                            return -1
                    elif (pa._packed & _CLOSED_GROUND_MASK) == 0:
                        if not cow:
                            ac = pa._cache
                            if (ac >> 32) == arena_gen:
                                if (ac & _TABLE_SLOT_MASK) != tb:
                                    return -1
                            else:
                                budget = _ast_inst_eq_d0(
                                    self, pa, buf, n, tb, budget,
                                )
                                if budget < 0:
                                    return -1
                        else:
                            ach = self._cached_id_cow(pa)
                            if ach != 0:
                                if ach != tb:
                                    return -1
                            else:
                                budget = _ast_inst_eq_d0(
                                    self, pa, buf, n, tb, budget,
                                )
                                if budget < 0:
                                    return -1
                    else:
                        budget = _ast_inst_eq_d0(
                            self, pa, buf, n, tb, budget,
                        )
                        if budget < 0:
                            return -1
                    pf = cur.fn
                    ta = _s32(recs[tbase + F_A])
                    if isinstance(pf, App):
                        if (pf._packed & _CLOSED_GROUND_MASK) == 0:
                            if not cow:
                                fc = pf._cache
                                if (fc >> 32) == arena_gen:
                                    return budget if (fc & _TABLE_SLOT_MASK) == ta else -1
                            else:
                                fch = self._cached_id_cow(pf)
                                if fch != 0:
                                    return budget if fch == ta else -1
                        if is_leaf(ta):
                            return -1
                        tbase = rec_index(ta) << 2
                        if (_s32(recs[tbase]) & _KIND_MASK) != KIND_APP:
                            return -1
                        cur = pf
                        continue
                    pat = pf
                    target = ta
                    break
                continue
            if isinstance(pat, Const):
                return _match_const_levels(self, pat, target, budget)
            if isinstance(pat, BVar):
                bid = pat.id
                if bid < n:
                    return budget if _s32(buf[bid]) == target else -1
                if (is_leaf(target)
                        and _s32(leaf_meta[leaf_index(target)]) == ((bid - n + 1) << 1)):
                    return budget
                return -1
            return _ast_inst_eq_d0_cold(
                self, pat, buf, n, target, budget,
            )

    @dont_inline
    def _ast_inst_eq_d0_cold(self, pat, buf, n, target, budget):
        recs = self.recs
        if isinstance(pat, Sort):
            if not is_leaf(target):
                return -1
            te = self.leaves[leaf_index(target)]
            if not isinstance(te, Sort):
                return -1
            if not pat.has_level_param():
                if pat.level is te.level or pat.level.eq(te.level):
                    return budget
                return -1
            params = self._pe_params
            clevels = self._pe_clevels
            assert params is not None and clevels is not None
            pl = pat.level
            tl = te.level
            if rffi.cast(lltype.Signed, pl._subst_tag) <= _LVL_TAG_PARAM:
                sub = _subst_lvl_inline(pl, params, clevels, len(params))
                return budget if (sub is tl or sub.eq(tl)) else -1
            if _level_subst_eq(pl, params, clevels, tl):
                return budget
            return -1
        if isinstance(pat, FunBase):
            if is_leaf(target) or budget <= 0:
                return -1
            budget -= 1
            tbase = rec_index(target) << 2
            want = KIND_FORALL if isinstance(pat, ForAll) else KIND_LAMBDA
            if (_s32(recs[tbase]) & _KIND_MASK) != want:
                return -1
            budget = _ast_inst_eq_d0(
                self, pat.type, buf, n,
                _s32(recs[tbase + F_A]), budget,
            )
            if budget < 0:
                return -1
            return _ast_inst_eq_depth(
                self, pat.body, buf, n,
                _s32(recs[tbase + F_B]), 1, budget,
            )
        if isinstance(pat, Proj):
            if is_leaf(target) or budget <= 0:
                return -1
            budget -= 1
            tbase = rec_index(target) << 2
            if (_s32(recs[tbase]) & _KIND_MASK) != KIND_PROJ:
                return -1
            if self.proj_index(target) != pat.field_index:
                return -1
            if self.name_of(target) is not pat.struct_name:
                return -1
            return _ast_inst_eq_d0(
                self, pat.struct_expr, buf, n,
                _s32(recs[tbase + F_A]), budget,
            )
        if isinstance(pat, Let):
            if is_leaf(target) or budget <= 0:
                return -1
            budget -= 1
            tbase = rec_index(target) << 2
            if (_s32(recs[tbase]) & _KIND_MASK) != KIND_LET:
                return -1
            budget = _ast_inst_eq_d0(
                self, pat.type, buf, n,
                _s32(recs[tbase + F_A]), budget,
            )
            if budget < 0:
                return -1
            tpair = _s32(recs[tbase + F_B])
            budget = _ast_inst_eq_d0(
                self, pat.value, buf, n,
                self.field_a(tpair), budget,
            )
            if budget < 0:
                return -1
            return _ast_inst_eq_depth(
                self, pat.body, buf, n,
                self.field_b(tpair), 1, budget,
            )
        if isinstance(pat, LitNat) or isinstance(pat, LitStr):
            if not is_leaf(target):
                return -1
            te = self.leaves[leaf_index(target)]
            if te.__class__ is pat.__class__ and pat.syntactic_eq(te):
                return budget
            return -1
        return -1

    @dont_inline
    def _ast_inst_eq_depth(self, pat, buf, n, target, depth, budget):
        recs = self.recs
        leaf_meta = self.leaf_meta
        arena_gen = self._arena_gen
        while True:
            if not pat.has_level_param() and pat.loose_bvar_range() <= depth:
                if not cow:
                    c = pat._cache
                    if (c >> 32) == arena_gen:
                        return budget if (c & _TABLE_SLOT_MASK) == target else -1
                else:
                    ch = self._cached_id_cow(pat)
                    if ch != 0:
                        return budget if ch == target else -1
            if isinstance(pat, App):
                if is_leaf(target):
                    return -1
                tbase = rec_index(target) << 2
                if (_s32(recs[tbase]) & _KIND_MASK) != KIND_APP:
                    return -1
                cur = pat
                while True:
                    if budget <= 0:
                        return -1
                    budget -= 1
                    pa = cur.arg
                    tb = _s32(recs[tbase + F_B])
                    if isinstance(pa, BVar):
                        bid = pa.id
                        if bid < depth:
                            if not (is_leaf(tb)
                                    and _s32(leaf_meta[leaf_index(tb)]) == ((bid + 1) << 1)):
                                return -1
                        else:
                            rel = bid - depth
                            if rel < n:
                                sub = _s32(buf[rel])
                                if sub != tb or self.loose_bvar_range(sub) != 0:
                                    return -1
                            elif not (is_leaf(tb)
                                      and _s32(leaf_meta[leaf_index(tb)]) == ((bid - n + 1) << 1)):
                                return -1
                    elif not pa.has_level_param() and pa.loose_bvar_range() <= depth:
                        if not cow:
                            ac = pa._cache
                            if (ac >> 32) == arena_gen:
                                if (ac & _TABLE_SLOT_MASK) != tb:
                                    return -1
                            else:
                                budget = _ast_inst_eq_depth(
                                    self, pa, buf, n, tb, depth, budget,
                                )
                                if budget < 0:
                                    return -1
                        else:
                            ach = self._cached_id_cow(pa)
                            if ach != 0:
                                if ach != tb:
                                    return -1
                            else:
                                budget = _ast_inst_eq_depth(
                                    self, pa, buf, n, tb, depth, budget,
                                )
                                if budget < 0:
                                    return -1
                    else:
                        budget = _ast_inst_eq_depth(
                            self, pa, buf, n, tb, depth, budget,
                        )
                        if budget < 0:
                            return -1
                    pf = cur.fn
                    ta = _s32(recs[tbase + F_A])
                    if isinstance(pf, App):
                        if not pf.has_level_param() and pf.loose_bvar_range() <= depth:
                            if not cow:
                                fc = pf._cache
                                if (fc >> 32) == arena_gen:
                                    return budget if (fc & _TABLE_SLOT_MASK) == ta else -1
                            else:
                                fch = self._cached_id_cow(pf)
                                if fch != 0:
                                    return budget if fch == ta else -1
                        if is_leaf(ta):
                            return -1
                        tbase = rec_index(ta) << 2
                        if (_s32(recs[tbase]) & _KIND_MASK) != KIND_APP:
                            return -1
                        cur = pf
                        continue
                    pat = pf
                    target = ta
                    break
                continue
            if isinstance(pat, Const):
                return _match_const_levels(self, pat, target, budget)
            if isinstance(pat, BVar):
                bid = pat.id
                if bid < depth:
                    if (is_leaf(target)
                            and _s32(leaf_meta[leaf_index(target)]) == ((bid + 1) << 1)):
                        return budget
                    return -1
                rel = bid - depth
                if rel < n:
                    sub = _s32(buf[rel])
                    if sub == target and self.loose_bvar_range(sub) == 0:
                        return budget
                    return -1
                if (is_leaf(target)
                        and _s32(leaf_meta[leaf_index(target)]) == ((bid - n + 1) << 1)):
                    return budget
                return -1
            if isinstance(pat, Sort):
                if not is_leaf(target):
                    return -1
                te = self.leaves[leaf_index(target)]
                if not isinstance(te, Sort):
                    return -1
                if not pat.has_level_param():
                    if pat.level is te.level or pat.level.eq(te.level):
                        return budget
                    return -1
                params = self._pe_params
                clevels = self._pe_clevels
                assert params is not None and clevels is not None
                pl = pat.level
                tl = te.level
                if rffi.cast(lltype.Signed, pl._subst_tag) <= _LVL_TAG_PARAM:
                    sub = _subst_lvl_inline(pl, params, clevels, len(params))
                    return budget if (sub is tl or sub.eq(tl)) else -1
                if _level_subst_eq(pl, params, clevels, tl):
                    return budget
                return -1
            if isinstance(pat, FunBase):
                if is_leaf(target) or budget <= 0:
                    return -1
                budget -= 1
                tbase = rec_index(target) << 2
                want = KIND_FORALL if isinstance(pat, ForAll) else KIND_LAMBDA
                if (_s32(recs[tbase]) & _KIND_MASK) != want:
                    return -1
                budget = _ast_inst_eq_depth(
                    self, pat.type, buf, n,
                    _s32(recs[tbase + F_A]), depth, budget,
                )
                if budget < 0:
                    return -1
                pat = pat.body
                target = _s32(recs[tbase + F_B])
                depth += 1
                continue
            return _ast_inst_eq_cold(
                self, pat, buf, n, target, depth, budget,
            )

    @dont_inline
    def _ast_inst_eq_cold(self, pat, buf, n, target, depth, budget):
        recs = self.recs
        if isinstance(pat, Proj):
            if is_leaf(target) or budget <= 0:
                return -1
            budget -= 1
            tbase = rec_index(target) << 2
            if (_s32(recs[tbase]) & _KIND_MASK) != KIND_PROJ:
                return -1
            if self.proj_index(target) != pat.field_index:
                return -1
            if self.name_of(target) is not pat.struct_name:
                return -1
            return _ast_inst_eq_depth(
                self, pat.struct_expr, buf, n,
                _s32(recs[tbase + F_A]), depth, budget,
            )
        if isinstance(pat, Let):
            if is_leaf(target) or budget <= 0:
                return -1
            budget -= 1
            tbase = rec_index(target) << 2
            if (_s32(recs[tbase]) & _KIND_MASK) != KIND_LET:
                return -1
            budget = _ast_inst_eq_depth(
                self, pat.type, buf, n,
                _s32(recs[tbase + F_A]), depth, budget,
            )
            if budget < 0:
                return -1
            tpair = _s32(recs[tbase + F_B])
            budget = _ast_inst_eq_depth(
                self, pat.value, buf, n,
                self.field_a(tpair), depth, budget,
            )
            if budget < 0:
                return -1
            return _ast_inst_eq_depth(
                self, pat.body, buf, n,
                self.field_b(tpair), depth + 1, budget,
            )
        if isinstance(pat, LitNat) or isinstance(pat, LitStr):
            if not is_leaf(target):
                return -1
            te = self.leaves[leaf_index(target)]
            if te.__class__ is pat.__class__ and pat.syntactic_eq(te):
                return budget
            return -1
        return -1

    def _ast_inst_eq_inst(self, pat, buf, sn1, h2, sn2, depth, budget):
        s1 = sn1 >> 32
        n1 = sn1 & _TABLE_SLOT_MASK
        s2 = sn2 >> 32
        n2 = sn2 & _TABLE_SLOT_MASK
        if n2 == 0:
            return _ast_eq_dispatch(
                self, pat, buf, s1, n1, h2, depth, budget,
            )
        recs = self.recs
        leaf_meta = self.leaf_meta
        arena_gen = self._arena_gen
        while True:
            if is_leaf(h2):
                lo2 = _s32(leaf_meta[leaf_index(h2)]) >> 1
                if lo2 <= depth:
                    return _ast_eq_dispatch(
                        self, pat, buf, s1, n1, h2, depth, budget,
                    )
                bid2 = lo2 - 1
                rel2 = bid2 - depth
                if rel2 < n2:
                    sub2 = _s32(buf[s2 + rel2])
                    if depth == 0 or self.loose_bvar_range(sub2) == 0:
                        return _ast_eq_dispatch(
                            self, pat, buf, s1, n1, sub2, depth, budget,
                        )
                    return -1
                if isinstance(pat, BVar):
                    bid1 = pat.id
                    if bid1 < depth:
                        return -1
                    rel1 = bid1 - depth
                    if rel1 < n1:
                        sub1 = _s32(buf[s1 + rel1])
                        if ((depth == 0 or self.loose_bvar_range(sub1) == 0)
                                and is_leaf(sub1)
                                and _s32(leaf_meta[leaf_index(sub1)]) == ((bid2 - n2 + 1) << 1)):
                            return budget
                        return -1
                    return budget if (bid1 - n1) == (bid2 - n2) else -1
                return -1
            b2 = rec_index(h2) << 2
            hdr2 = _s32(recs[b2])
            if (hdr2 >> 4) <= depth:
                return _ast_eq_dispatch(
                    self, pat, buf, s1, n1, h2, depth, budget,
                )
            if not pat.has_level_param() and pat.loose_bvar_range() <= depth:
                if not cow:
                    c = pat._cache
                    if (c >> 32) == arena_gen:
                        v1 = c & _TABLE_SLOT_MASK
                        sub2_buf = rffi.ptradd(buf, s2)
                        if depth == 0:
                            return self._inst_eq_d0(h2, sub2_buf, n2, v1, budget)
                        return self._inst_eq_depth(h2, sub2_buf, n2, v1, depth, budget)
                else:
                    v1 = self._cached_id_cow(pat)
                    if v1 != 0:
                        sub2_buf = rffi.ptradd(buf, s2)
                        if depth == 0:
                            return self._inst_eq_d0(h2, sub2_buf, n2, v1, budget)
                        return self._inst_eq_depth(h2, sub2_buf, n2, v1, depth, budget)
            if isinstance(pat, App):
                if (hdr2 & _KIND_MASK) != KIND_APP:
                    return -1
                cur = pat
                while True:
                    if budget <= 0:
                        return -1
                    budget -= 1
                    pa = cur.arg
                    tb = _s32(recs[b2 + F_B])
                    if isinstance(pa, BVar) and is_leaf(tb):
                        bid1 = pa.id
                        tm = _s32(leaf_meta[leaf_index(tb)])
                        if bid1 >= depth and bid1 - depth < n1:
                            sub1 = _s32(buf[s1 + bid1 - depth])
                            if (tm >> 1) <= depth:
                                if sub1 != tb or (depth > 0 and self.loose_bvar_range(sub1) != 0):
                                    return -1
                            else:
                                tbid = (tm >> 1) - 1
                                trel = tbid - depth
                                if trel < n2:
                                    sub2 = _s32(buf[s2 + trel])
                                    if sub1 != sub2 or (depth > 0 and self.loose_bvar_range(sub1) != 0):
                                        return -1
                                else:
                                    if ((depth > 0 and self.loose_bvar_range(sub1) != 0)
                                            or not is_leaf(sub1)
                                            or _s32(leaf_meta[leaf_index(sub1)]) != ((tbid - n2 + 1) << 1)):
                                        return -1
                        else:
                            budget = _ast_inst_eq_inst(
                                self, pa, buf, sn1, tb, sn2, depth, budget,
                            )
                            if budget < 0:
                                return -1
                    else:
                        budget = _ast_inst_eq_inst(
                            self, pa, buf, sn1, tb, sn2, depth, budget,
                        )
                        if budget < 0:
                            return -1
                    pf = cur.fn
                    ta = _s32(recs[b2 + F_A])
                    if isinstance(pf, App) and not is_leaf(ta):
                        b2 = rec_index(ta) << 2
                        hdr2 = _s32(recs[b2])
                        if (hdr2 >> 4) <= depth:
                            return _ast_eq_dispatch(
                                self, pf, buf, s1, n1, ta, depth, budget,
                            )
                        if (hdr2 & _KIND_MASK) != KIND_APP:
                            return -1
                        cur = pf
                        continue
                    pat = pf
                    h2 = ta
                    break
                continue
            if isinstance(pat, BVar):
                bid1 = pat.id
                if bid1 < depth:
                    return -1
                rel1 = bid1 - depth
                if rel1 < n1:
                    sub1 = _s32(buf[s1 + rel1])
                    sub2_buf = rffi.ptradd(buf, s2)
                    if depth == 0:
                        return self._inst_eq_d0(h2, sub2_buf, n2, sub1, budget)
                    if self.loose_bvar_range(sub1) == 0:
                        return self._inst_eq_depth(h2, sub2_buf, n2, sub1, depth, budget)
                return -1
            if isinstance(pat, FunBase):
                want = KIND_FORALL if isinstance(pat, ForAll) else KIND_LAMBDA
                if (hdr2 & _KIND_MASK) != want or budget <= 0:
                    return -1
                budget = _ast_inst_eq_inst(
                    self, pat.type, buf, sn1,
                    _s32(recs[b2 + F_A]), sn2, depth, budget - 1,
                )
                if budget < 0:
                    return -1
                pat = pat.body
                h2 = _s32(recs[b2 + F_B])
                depth += 1
                continue
            if isinstance(pat, Proj):
                if (hdr2 & _KIND_MASK) != KIND_PROJ or budget <= 0:
                    return -1
                if self.proj_index(h2) != pat.field_index:
                    return -1
                if self.name_of(h2) is not pat.struct_name:
                    return -1
                pat = pat.struct_expr
                h2 = _s32(recs[b2 + F_A])
                budget -= 1
                continue
            return -1

    for name, fn in [
        ("_ast_inst_eq_d0" + suffix, _ast_inst_eq_d0),
        ("_ast_inst_eq_d0_cold" + suffix, _ast_inst_eq_d0_cold),
        ("_ast_inst_eq_depth" + suffix, _ast_inst_eq_depth),
        ("_ast_inst_eq_cold" + suffix, _ast_inst_eq_cold),
        ("_ast_inst_eq_inst" + suffix, _ast_inst_eq_inst),
    ]:
        fn.__name__ = name
        setattr(arena_cls, name, fn)


def _install_inst_eq_family(arena_cls):
    """Import-time factory installing `_inst_eq_{d0,depth}` and
    `_inst_eq_inst_{d0,depth}` onto `ExprArena`."""
    def _make_inst_eq(d0):
        @always_inline
        def _rec(self, p, buf, n, t, depth, budget):
            if d0:
                return self._inst_eq_d0(p, buf, n, t, budget)
            return self._inst_eq_depth(p, buf, n, t, depth, budget)

        @always_inline
        def _leaf_match(self, leaf_meta, p, buf, n, t, depth):
            if d0:
                pm = _s32(leaf_meta[leaf_index(p)])
                if pm <= 1:
                    return p == t
                bid = (pm >> 1) - 1
                if bid < n:
                    return _s32(buf[bid]) == t
                return (
                    is_leaf(t)
                    and _s32(leaf_meta[leaf_index(t)]) == ((bid - n + 1) << 1)
                )
            lo = _s32(leaf_meta[leaf_index(p)]) >> 1
            if lo <= depth:
                return p == t
            bid = lo - 1
            rel = bid - depth
            if rel < n:
                sub = _s32(buf[rel])
                return sub == t and self.loose_bvar_range(sub) == 0
            return (
                is_leaf(t)
                and _s32(leaf_meta[leaf_index(t)]) == ((bid - n + 1) << 1)
            )

        @always_inline
        def _is_closed_hdr(hdr, depth):
            if d0:
                return hdr < 16
            return (hdr >> 4) <= depth

        @always_inline
        def _body(self, pat, buf, n, target, depth, budget):
            recs = self.recs
            leaf_meta = self.leaf_meta
            while True:
                if is_leaf(pat):
                    return budget if _leaf_match(self, leaf_meta, pat, buf, n, target, depth) else -1
                pbase = rec_index(pat) << 2
                phdr = _s32(recs[pbase])
                if _is_closed_hdr(phdr, depth):
                    return budget if pat == target else -1
                if is_leaf(target):
                    return -1
                tbase = rec_index(target) << 2
                thdr = _s32(recs[tbase])
                pkind = phdr & _KIND_MASK
                if pkind != (thdr & _KIND_MASK):
                    return -1
                if pkind == KIND_APP:
                    while True:
                        if budget <= 0:
                            return -1
                        budget -= 1
                        pb = _s32(recs[pbase + F_B])
                        tb = _s32(recs[tbase + F_B])
                        if is_leaf(pb):
                            if not _leaf_match(self, leaf_meta, pb, buf, n, tb, depth):
                                return -1
                        else:
                            if _is_closed_hdr(_s32(recs[rec_index(pb) << 2]), depth):
                                if pb != tb:
                                    return -1
                            else:
                                budget = _rec(self, pb, buf, n, tb, depth, budget)
                                if budget < 0:
                                    return -1
                        pa = _s32(recs[pbase + F_A])
                        ta = _s32(recs[tbase + F_A])
                        if is_leaf(pa):
                            return budget if _leaf_match(self, leaf_meta, pa, buf, n, ta, depth) else -1
                        pbase = rec_index(pa) << 2
                        pahdr = _s32(recs[pbase])
                        if _is_closed_hdr(pahdr, depth):
                            return budget if pa == ta else -1
                        if is_leaf(ta):
                            return -1
                        tbase = rec_index(ta) << 2
                        tahdr = _s32(recs[tbase])
                        pk = pahdr & _KIND_MASK
                        if pk != (tahdr & _KIND_MASK):
                            return -1
                        if pk == KIND_APP:
                            continue
                        pkind = pk
                        break
                if budget <= 0:
                    return -1
                budget -= 1
                ndepth = 1 if d0 else depth + 1
                if pkind == KIND_LAMBDA or pkind == KIND_FORALL:
                    budget = _rec(
                        self, _s32(recs[pbase + F_A]), buf, n,
                        _s32(recs[tbase + F_A]), depth, budget,
                    )
                    if budget < 0:
                        return -1
                    pb = _s32(recs[pbase + F_B])
                    tb = _s32(recs[tbase + F_B])
                    if self.loose_bvar_range(pb) <= ndepth:
                        return budget if pb == tb else -1
                    if d0:
                        return self._inst_eq_depth(pb, buf, n, tb, ndepth, budget)
                    pat = pb
                    target = tb
                    depth = ndepth
                    continue
                if pkind == KIND_PROJ:
                    if _s32(recs[pbase + F_B]) != _s32(recs[tbase + F_B]):
                        return -1
                    pat = _s32(recs[pbase + F_A])
                    target = _s32(recs[tbase + F_A])
                    continue
                assert pkind == KIND_LET
                budget = _rec(
                    self, _s32(recs[pbase + F_A]), buf, n,
                    _s32(recs[tbase + F_A]), depth, budget,
                )
                if budget < 0:
                    return -1
                ppair = _s32(recs[pbase + F_B])
                tpair = _s32(recs[tbase + F_B])
                budget = _rec(
                    self, self.field_a(ppair), buf, n,
                    self.field_a(tpair), depth, budget,
                )
                if budget < 0:
                    return -1
                pbody = self.field_b(ppair)
                tbody = self.field_b(tpair)
                if self.loose_bvar_range(pbody) <= ndepth:
                    return budget if pbody == tbody else -1
                if d0:
                    return self._inst_eq_depth(pbody, buf, n, tbody, ndepth, budget)
                pat = pbody
                target = tbody
                depth = ndepth
                continue

        if d0:
            def _inst_eq_d0(self, pat, buf, n, target, budget):
                return _body(self, pat, buf, n, target, 0, budget)
            return _inst_eq_d0

        def _inst_eq_depth(self, pat, buf, n, target, depth, budget):
            return _body(self, pat, buf, n, target, depth, budget)
        return _inst_eq_depth

    def _make_inst_eq_inst(d0):
        @always_inline
        def _rec(self, a1, buf, sn1, a2, sn2, depth, budget):
            if d0:
                return self._inst_eq_inst_d0(a1, buf, sn1, a2, sn2, budget)
            return self._inst_eq_inst_depth(a1, buf, sn1, a2, sn2, depth, budget)

        @always_inline
        def _rec_one(self, p, buf, s, n, t, depth, budget):
            sub_buf = rffi.ptradd(buf, s)
            if d0:
                return self._inst_eq_d0(p, sub_buf, n, t, budget)
            return self._inst_eq_depth(p, sub_buf, n, t, depth, budget)

        @always_inline
        def _is_closed_hdr(hdr, depth):
            if d0:
                return hdr < 16
            return (hdr >> 4) <= depth

        @always_inline
        def _body(self, p1, buf, sn1, p2, sn2, depth, budget):
            s1 = sn1 >> 32
            n1 = sn1 & _TABLE_SLOT_MASK
            s2 = sn2 >> 32
            n2 = sn2 & _TABLE_SLOT_MASK
            recs = self.recs
            leaf_meta = self.leaf_meta
            while True:
                v1 = 0
                b1 = 0
                h1 = 0
                if is_leaf(p1):
                    if d0:
                        pm1 = _s32(leaf_meta[leaf_index(p1)])
                        if pm1 <= 1:
                            v1 = p1
                        else:
                            bid1 = (pm1 >> 1) - 1
                            if bid1 < n1:
                                v1 = _s32(buf[s1 + bid1])
                            else:
                                if not is_leaf(p2):
                                    return -1
                                pm2 = _s32(leaf_meta[leaf_index(p2)])
                                if pm2 <= 1:
                                    return -1
                                bid2 = (pm2 >> 1) - 1
                                tmeta = (bid1 - n1 + 1) << 1
                                if bid2 < n2:
                                    v2 = _s32(buf[s2 + bid2])
                                    if is_leaf(v2) and _s32(leaf_meta[leaf_index(v2)]) == tmeta:
                                        return budget
                                    return -1
                                return budget if (bid1 - n1) == (bid2 - n2) else -1
                    else:
                        lo1 = _s32(leaf_meta[leaf_index(p1)]) >> 1
                        if lo1 <= depth:
                            v1 = p1
                        else:
                            id1 = lo1 - 1
                            rel1 = id1 - depth
                            if rel1 < n1:
                                sub1 = _s32(buf[s1 + rel1])
                                if self.loose_bvar_range(sub1) != 0:
                                    return -1
                                v1 = sub1
                            else:
                                if not is_leaf(p2):
                                    return -1
                                lo2 = _s32(leaf_meta[leaf_index(p2)]) >> 1
                                if lo2 <= depth:
                                    return -1
                                id2 = lo2 - 1
                                rel2 = id2 - depth
                                if rel2 < n2:
                                    return -1
                                return budget if (id1 - n1) == (id2 - n2) else -1
                else:
                    b1 = rec_index(p1) << 2
                    h1 = _s32(recs[b1])
                    if _is_closed_hdr(h1, depth):
                        v1 = p1
                if v1 != 0:
                    if d0:
                        if is_leaf(p2):
                            pm2 = _s32(leaf_meta[leaf_index(p2)])
                            if pm2 <= 1:
                                return budget if v1 == p2 else -1
                            bid2 = (pm2 >> 1) - 1
                            if bid2 < n2:
                                return budget if v1 == _s32(buf[s2 + bid2]) else -1
                            if (is_leaf(v1)
                                    and _s32(leaf_meta[leaf_index(v1)]) == ((bid2 - n2 + 1) << 1)):
                                return budget
                            return -1
                        if _s32(recs[rec_index(p2) << 2]) < 16:
                            return budget if v1 == p2 else -1
                    return _rec_one(self, p2, buf, s2, n2, v1, depth, budget)
                if is_leaf(p2):
                    if d0:
                        pm2 = _s32(leaf_meta[leaf_index(p2)])
                        if pm2 <= 1:
                            return -1
                        bid2 = (pm2 >> 1) - 1
                        if bid2 < n2:
                            return self._inst_eq_d0(
                                p1, rffi.ptradd(buf, s1), n1, _s32(buf[s2 + bid2]), budget,
                            )
                        return -1
                    lo2 = _s32(leaf_meta[leaf_index(p2)]) >> 1
                    if lo2 <= depth:
                        return -1
                    id2 = lo2 - 1
                    rel2 = id2 - depth
                    if rel2 < n2:
                        sub2 = _s32(buf[s2 + rel2])
                        if self.loose_bvar_range(sub2) != 0:
                            return -1
                        return self._inst_eq_depth(
                            p1, rffi.ptradd(buf, s1), n1, sub2, depth, budget,
                        )
                    return -1
                b2 = rec_index(p2) << 2
                h2 = _s32(recs[b2])
                if _is_closed_hdr(h2, depth):
                    return _rec_one(self, p1, buf, s1, n1, p2, depth, budget)
                k1 = h1 & _KIND_MASK
                if k1 != (h2 & _KIND_MASK):
                    return -1
                if k1 == KIND_APP:
                    while True:
                        if budget <= 0:
                            return -1
                        budget -= 1
                        pb1 = _s32(recs[b1 + F_B])
                        pb2 = _s32(recs[b2 + F_B])
                        if d0 and is_leaf(pb1) and is_leaf(pb2):
                            pm1 = _s32(leaf_meta[leaf_index(pb1)])
                            pm2 = _s32(leaf_meta[leaf_index(pb2)])
                            if pm1 > 1 and pm2 > 1:
                                bid1 = (pm1 >> 1) - 1
                                bid2 = (pm2 >> 1) - 1
                                if bid1 < n1 and bid2 < n2:
                                    if _s32(buf[s1 + bid1]) != _s32(buf[s2 + bid2]):
                                        return -1
                                else:
                                    budget = _rec(self, pb1, buf, sn1, pb2, sn2, depth, budget)
                                    if budget < 0:
                                        return -1
                            elif pm1 <= 1 and pm2 <= 1:
                                if pb1 != pb2:
                                    return -1
                            else:
                                budget = _rec(self, pb1, buf, sn1, pb2, sn2, depth, budget)
                                if budget < 0:
                                    return -1
                        else:
                            budget = _rec(self, pb1, buf, sn1, pb2, sn2, depth, budget)
                            if budget < 0:
                                return -1
                        pa1 = _s32(recs[b1 + F_A])
                        pa2 = _s32(recs[b2 + F_A])
                        if not is_leaf(pa1) and not is_leaf(pa2):
                            nb1 = rec_index(pa1) << 2
                            nb2 = rec_index(pa2) << 2
                            nh1 = _s32(recs[nb1])
                            nh2 = _s32(recs[nb2])
                            if not _is_closed_hdr(nh1, depth) and not _is_closed_hdr(nh2, depth):
                                nk1 = nh1 & _KIND_MASK
                                if nk1 != (nh2 & _KIND_MASK):
                                    return -1
                                if nk1 == KIND_APP:
                                    b1 = nb1
                                    b2 = nb2
                                    continue
                        elif d0 and pa1 == pa2 and is_leaf(pa1):
                            if _s32(leaf_meta[leaf_index(pa1)]) <= 1:
                                return budget
                        p1 = pa1
                        p2 = pa2
                        break
                    continue
                if budget <= 0:
                    return -1
                budget -= 1
                ndepth = 1 if d0 else depth + 1
                if k1 == KIND_LAMBDA or k1 == KIND_FORALL:
                    budget = _rec(
                        self, _s32(recs[b1 + F_A]), buf, sn1,
                        _s32(recs[b2 + F_A]), sn2, depth, budget,
                    )
                    if budget < 0:
                        return -1
                    pb1 = _s32(recs[b1 + F_B])
                    pb2 = _s32(recs[b2 + F_B])
                    if (self.loose_bvar_range(pb1) <= ndepth
                            and self.loose_bvar_range(pb2) <= ndepth):
                        return budget if pb1 == pb2 else -1
                    if d0:
                        return self._inst_eq_inst_depth(
                            pb1, buf, sn1, pb2, sn2, ndepth, budget,
                        )
                    p1 = pb1
                    p2 = pb2
                    depth = ndepth
                    continue
                if k1 == KIND_PROJ:
                    if _s32(recs[b1 + F_B]) != _s32(recs[b2 + F_B]):
                        return -1
                    p1 = _s32(recs[b1 + F_A])
                    p2 = _s32(recs[b2 + F_A])
                    continue
                assert k1 == KIND_LET
                budget = _rec(
                    self, _s32(recs[b1 + F_A]), buf, sn1,
                    _s32(recs[b2 + F_A]), sn2, depth, budget,
                )
                if budget < 0:
                    return -1
                pp1 = _s32(recs[b1 + F_B])
                pp2 = _s32(recs[b2 + F_B])
                budget = _rec(
                    self, self.field_a(pp1), buf, sn1,
                    self.field_a(pp2), sn2, depth, budget,
                )
                if budget < 0:
                    return -1
                pbody1 = self.field_b(pp1)
                pbody2 = self.field_b(pp2)
                if (self.loose_bvar_range(pbody1) <= ndepth
                        and self.loose_bvar_range(pbody2) <= ndepth):
                    return budget if pbody1 == pbody2 else -1
                if d0:
                    return self._inst_eq_inst_depth(
                        pbody1, buf, sn1, pbody2, sn2, ndepth, budget,
                    )
                p1 = pbody1
                p2 = pbody2
                depth = ndepth
                continue

        if d0:
            def _inst_eq_inst_d0(self, p1, buf, sn1, p2, sn2, budget):
                return _body(self, p1, buf, sn1, p2, sn2, 0, budget)
            return _inst_eq_inst_d0

        def _inst_eq_inst_depth(self, p1, buf, sn1, p2, sn2, depth, budget):
            return _body(self, p1, buf, sn1, p2, sn2, depth, budget)
        return _inst_eq_inst_depth

    arena_cls._inst_eq_d0 = _make_inst_eq(True)
    arena_cls._inst_eq_depth = _make_inst_eq(False)
    arena_cls._inst_eq_inst_d0 = _make_inst_eq_inst(True)
    arena_cls._inst_eq_inst_depth = _make_inst_eq_inst(False)
