"""
Zero-allocation structural pattern-equality mixin and factory for `ExprArena`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rtyper.lltypesystem import lltype, rffi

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
from rpylean.objects import (
    Const,
    Sort,
)

from rpylean._kernel._ll import (
    F_A,
    F_B,
    F_INFO,
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    _INFO_MASK,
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


#: Mask keeping `DAG_LP_BIT` (bit 4), `DAG_SHARED_BIT` (bit 5), and
#: `loose_bvar_range` (bits 8..31) while ignoring `tag` (bits 0..3) and `sub`
#: (bits 6..7). `(hdr & _DAG_SHARED_CLOSED_MASK) == DAG_SHARED_BIT` holds iff
#: the node is shared, closed (`lbr == 0`), and free of `LevelParam`s.
_DAG_SHARED_CLOSED_MASK = ~(DAG_TAG_MASK | (DAG_SUB_MASK << DAG_SUB_SHIFT))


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
        if dag.get_name(_s32(nodes[base + 1])) is not te.name:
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
            if has_cache and (hdr & _DAG_SHARED_CLOSED_MASK) == DAG_SHARED_BIT:
                ch = self._dag_p_get(pat_id, arena_gen)
                if ch != 0:
                    return budget if ch == target else -1
            tag = hdr & DAG_TAG_MASK
            if tag == DAG_APP:
                if is_leaf(target):
                    return -1
                tbase = rec_index(target) << 2
                tk = _s32(recs[tbase]) & _KIND_MASK
                if tk == KIND_APP:
                    if budget <= 0:
                        return -1
                    budget -= 1
                    cbase = pat_id * 3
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
                    elif has_cache and (pa_hdr & _DAG_SHARED_CLOSED_MASK) == DAG_SHARED_BIT:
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
                    pat_id = _s32(nodes[cbase + 1])
                    target = _s32(recs[tbase + F_A])
                    continue
                if tk != KIND_APPS:
                    return -1
                off = _s32(recs[tbase + F_B])
                arity = _s32(recs[tbase + F_INFO]) & _INFO_MASK
                app_args = self.app_args
                cur_id = pat_id
                k = 0
                while k < arity:
                    if budget <= 0:
                        return -1
                    budget -= 1
                    cbase = cur_id * 3
                    if k > 0 and (_s32(nodes[cbase]) & DAG_TAG_MASK) != DAG_APP:
                        return -1
                    pa_id = _s32(nodes[cbase + 2])
                    tb = _s32(app_args[off + k])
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
                    elif has_cache and (pa_hdr & _DAG_SHARED_CLOSED_MASK) == DAG_SHARED_BIT:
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
                    cur_id = _s32(nodes[cbase + 1])
                    k += 1
                pat_id = cur_id
                target = _s32(recs[tbase + F_A])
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
                tk = _s32(recs[tbase]) & _KIND_MASK
                if tk == KIND_APP:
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
                if tk != KIND_APPS:
                    return -1
                off = _s32(recs[tbase + F_B])
                arity = _s32(recs[tbase + F_INFO]) & _INFO_MASK
                app_args = self.app_args
                cur_id = pat_id
                k = 0
                while k < arity:
                    if budget <= 0:
                        return -1
                    budget -= 1
                    cbase = cur_id * 3
                    if k > 0 and (_s32(nodes[cbase]) & DAG_TAG_MASK) != DAG_APP:
                        return -1
                    budget = self._dag_inst_eq_depth(
                        dag, _s32(nodes[cbase + 2]), buf, n,
                        _s32(app_args[off + k]), depth, budget,
                    )
                    if budget < 0:
                        return -1
                    cur_id = _s32(nodes[cbase + 1])
                    k += 1
                pat_id = cur_id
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
                return (
                    budget
                    if self._dag_match_lvl(pl, te.level, (hdr & DAG_LP_BIT) != 0)
                    else -1
                )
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
                if dag.get_name(_s32(ppairs[pidx << 1])) is not self.name_of(target):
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
                    if budget <= 0:
                        return -1
                    budget -= 1
                    pb = _s32(recs[pbase + F_B])
                    tb = _s32(recs[tbase + F_B])
                    if is_leaf(pb):
                        if not _leaf_match(self, leaf_meta, pb, buf, n, tb, depth):
                            return -1
                    elif _is_closed_hdr(_s32(recs[rec_index(pb) << 2]), depth):
                        if pb != tb:
                            return -1
                    else:
                        budget = _rec(self, pb, buf, n, tb, depth, budget)
                        if budget < 0:
                            return -1
                    pat = _s32(recs[pbase + F_A])
                    target = _s32(recs[tbase + F_A])
                    continue
                if pkind == KIND_APPS:
                    arity = _s32(recs[pbase + F_INFO]) & _INFO_MASK
                    if (_s32(recs[tbase + F_INFO]) & _INFO_MASK) != arity:
                        return -1
                    poff = _s32(recs[pbase + F_B])
                    toff = _s32(recs[tbase + F_B])
                    app_args = self.app_args
                    k = 0
                    while k < arity:
                        if budget <= 0:
                            return -1
                        budget -= 1
                        pb = _s32(app_args[poff + k])
                        tb = _s32(app_args[toff + k])
                        if is_leaf(pb):
                            if not _leaf_match(self, leaf_meta, pb, buf, n, tb, depth):
                                return -1
                        elif _is_closed_hdr(_s32(recs[rec_index(pb) << 2]), depth):
                            if pb != tb:
                                return -1
                        else:
                            budget = _rec(self, pb, buf, n, tb, depth, budget)
                            if budget < 0:
                                return -1
                        k += 1
                    pat = _s32(recs[pbase + F_A])
                    target = _s32(recs[tbase + F_A])
                    continue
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
                    if budget <= 0:
                        return -1
                    budget -= 1
                    pb1 = _s32(recs[b1 + F_B])
                    pb2 = _s32(recs[b2 + F_B])
                    budget = _rec(self, pb1, buf, sn1, pb2, sn2, depth, budget)
                    if budget < 0:
                        return -1
                    p1 = _s32(recs[b1 + F_A])
                    p2 = _s32(recs[b2 + F_A])
                    continue
                if k1 == KIND_APPS:
                    arity = _s32(recs[b1 + F_INFO]) & _INFO_MASK
                    if (_s32(recs[b2 + F_INFO]) & _INFO_MASK) != arity:
                        return -1
                    off1 = _s32(recs[b1 + F_B])
                    off2 = _s32(recs[b2 + F_B])
                    app_args = self.app_args
                    k = 0
                    while k < arity:
                        if budget <= 0:
                            return -1
                        budget -= 1
                        pb1 = _s32(app_args[off1 + k])
                        pb2 = _s32(app_args[off2 + k])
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
                        k += 1
                    p1 = _s32(recs[b1 + F_A])
                    p2 = _s32(recs[b2 + F_A])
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
