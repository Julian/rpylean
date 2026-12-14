"""
Bound-variable bitmasks (`_dag_bvar_mask`) and lazy constructor-body
projection/peel analysis (`init_ctor_body`, `_CtorBody`, `pack_proj_chain_key`)
on `FlatDAG`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline

from rpylean._env._lookup import find_decl
from rpylean._env._proj_rule import (
    _NO_PROJ_RULE,
    _dag_const_nlevels,
    compute_proj_field_rule_dag,
    simple_proj,
)
from rpylean._rlib.rraw import s32 as _s32
from rpylean._objects._dag import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_FORALL,
    DAG_LAM,
    DAG_LBR_SHIFT,
    DAG_LET,
    DAG_PROJ,
    DAG_SHARED_BIT,
    DAG_TAG_MASK,
)
from rpylean.objects import (
    Constructor,
    Definition,
)


# ---- Bound-variable occurrence & bitmask helpers ---------------------------

def _dag_bvar_mask(dag, nid, limit, depth, seen):
    """Bitmask of bound-variable indices ``b`` in ``[0, limit)`` occurring
    free in `FlatDAG` node ``nid`` at binder depth ``depth``."""
    if limit <= 0:
        return 0
    nodes = dag.nodes
    base = nid * 3
    hdr = _s32(nodes[base])
    if (hdr >> DAG_LBR_SHIFT) <= depth:
        return 0
    if limit > 62 or depth > 128:
        return -1
    tag = hdr & DAG_TAG_MASK
    if tag == DAG_BVAR:
        b = _s32(nodes[base + 1]) - depth
        if 0 <= b < limit:
            return 1 << b
        return 0
    shared = (hdr & DAG_SHARED_BIT) != 0
    key = (nid << 8) | depth
    if shared:
        cached = seen.get(key, -2)
        if cached != -2:
            return cached
        if len(seen) >= 4096:
            return -1
    if tag == DAG_APP:
        m1 = _dag_bvar_mask(dag, _s32(nodes[base + 1]), limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _dag_bvar_mask(dag, _s32(nodes[base + 2]), limit, depth, seen)
            res = -1 if m2 < 0 else (m1 | m2)
    elif tag == DAG_LAM or tag == DAG_FORALL:
        m1 = _dag_bvar_mask(dag, _s32(nodes[base + 1]), limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _dag_bvar_mask(dag, _s32(nodes[base + 2]), limit, depth + 1, seen)
            res = -1 if m2 < 0 else (m1 | m2)
    elif tag == DAG_LET:
        pidx = _s32(nodes[base + 2])
        lpairs = dag.let_pairs
        m1 = _dag_bvar_mask(dag, _s32(nodes[base + 1]), limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _dag_bvar_mask(dag, _s32(lpairs[pidx << 1]), limit, depth, seen)
            if m2 < 0:
                res = -1
            else:
                m3 = _dag_bvar_mask(
                    dag, _s32(lpairs[(pidx << 1) + 1]), limit, depth + 1, seen,
                )
                res = -1 if m3 < 0 else (m1 | m2 | m3)
    elif tag == DAG_PROJ:
        res = _dag_bvar_mask(dag, _s32(nodes[base + 1]), limit, depth, seen)
    else:
        res = 0
    if shared:
        seen[key] = res
    return res


# ---- Lazy constructor-body & projection-peel analysis ----------------------

class _PeelResult(object):
    """Cached static result of peeling a projection chain `(f0, f1, ...)` on a
    `_CtorBody` (direct or delegating)."""

    _attrs_ = [
        'raw_field_id', 'cur_nlets', 'popped',
        'bvar_id', 'arg_idx',
    ]
    _immutable_fields_ = [
        'raw_field_id', 'cur_nlets', 'popped',
        'bvar_id', 'arg_idx',
    ]

    def __init__(self, cur_nlets, popped, bvar_id, arg_idx, raw_field_id=-1):
        self.raw_field_id = raw_field_id
        self.cur_nlets = cur_nlets
        self.popped = popped
        self.bvar_id = bvar_id
        self.arg_idx = arg_idx


_NO_PEEL = _PeelResult(0, 0, -1, -1, -1)


@always_inline
def pack_proj_chain_key(fidxs, pbase, ptop):
    """Pack up to 4 innermost projection indices `fidxs[ptop-1 .. ptop-d]` into
    a positive 28-bit integer key whose low 3 bits hold ``d`` (1..4), or 0."""
    d = ptop - pbase
    if d <= 0:
        return 0
    if d > 4:
        d = 4
    key = d
    shift = 3
    i = 0
    while i < d:
        f = fidxs[ptop - 1 - i]
        if f < 0 or f >= 64:
            if i == 0:
                return 0
            return (key & ~7) | i
        key |= f << shift
        shift += 6
        i += 1
    return key


def _dag_app_nth_from_right(dag, nid, steps):
    nodes = dag.nodes
    cur = nid
    while steps > 0:
        cur = _s32(nodes[cur * 3 + 1])
        steps -= 1
    return _s32(nodes[cur * 3 + 2])


class _CtorBody(object):
    """Pre-stripped `FlatDAG` constructor body for a `Definition` of the form
    `λ... => let... => Ctor p_0 ... p_{np-1} f_0 ...` (direct:
    ``delegate_decl is None``) or a saturated wrapper
    `λ... => let... => Inner a_0 ... a_{k-1}` whose target ``Inner`` itself
    has a valid `_CtorBody` (delegating: ``delegate_decl is not None``)."""

    _attrs_ = [
        'm', 'num_params', 'nargs', 'nlets', 'uses_lets',
        'delegate_decl', 'proj_rules',
        'peel_cache', 'let_val_ids', 'arg_ids',
    ]
    _immutable_fields_ = [
        'm', 'num_params', 'nargs', 'nlets', 'uses_lets',
        'delegate_decl', 'let_val_ids', 'arg_ids',
    ]

    def __init__(self, m, num_params, uses_lets,
                 delegate_decl=None, let_val_ids=None, arg_ids=None):
        self.m = m
        self.num_params = num_params
        self.nargs = len(arg_ids) if arg_ids is not None else 0
        self.nlets = len(let_val_ids) if let_val_ids is not None else 0
        self.uses_lets = uses_lets
        self.delegate_decl = delegate_decl
        self.let_val_ids = let_val_ids
        self.arg_ids = arg_ids
        self.proj_rules = None
        self.peel_cache = None

    def _inner_cb(self):
        inner_decl = self.delegate_decl
        assert inner_decl is not None
        inner_kind = inner_decl.kind
        assert isinstance(inner_kind, Definition)
        inner_c = inner_kind._cache
        assert inner_c is not None
        inner_cb = inner_c.ctor_body
        assert inner_cb is not None
        return inner_cb

    def proj_field_rule(self, fidx, store, max_depth=4):
        """Return a `_ProjFieldRule` if this direct `_CtorBody`'s field
        ``fidx`` statically collapses to a pure projection chain, else None."""
        dag = store.dag
        if (fidx < 0 or self.delegate_decl is not None
                or self.nlets > 0
                or self.num_params + fidx >= self.nargs
                or dag is None):
            return None
        pr = self.proj_rules
        if pr is not None and fidx < len(pr):
            r = pr[fidx]
            if r is not None:
                return r if r.req_extra >= 0 else None
        if pr is None:
            pr = [None] * (fidx + 1)
            self.proj_rules = pr
        elif fidx >= len(pr):
            pr.extend([None] * (fidx + 1 - len(pr)))
        # Install negative sentinel before recursing so cycles terminate.
        pr[fidx] = _NO_PROJ_RULE
        rule = compute_proj_field_rule_dag(
            self, fidx, store, max_depth, init_ctor_body,
        )
        if rule is not None:
            pr[fidx] = rule
        elif max_depth < 4:
            # Don't poison the cache with a negative result that may have
            # failed only because a caller's remaining depth budget was small.
            pr[fidx] = None
        return rule

    def _resolve_let_bvar_dag(self, dag, nid):
        let_val_ids = self.let_val_ids
        cur_nlets = 0 if let_val_ids is None else len(let_val_ids)
        nodes = dag.nodes
        cur = nid
        while (_s32(nodes[cur * 3]) & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[cur * 3 + 1])
            if cur_nlets <= bid < cur_nlets + self.m:
                return bid - cur_nlets
            if 0 <= bid < cur_nlets:
                assert let_val_ids is not None
                li = cur_nlets - 1 - bid
                cur = let_val_ids[li]
                cur_nlets = li
                continue
            return -1
        return -1

    def bvar_field(self, fidx, dag=None):
        """When this `_CtorBody` selects a single lambda argument ``BVar(bid)``
        for structure field ``fidx`` (chaining through any `let_val_ids` and
        delegating `_CtorBody`s), return ``bid`` (``0 <= bid < self.m``);
        otherwise return ``-1``."""
        if fidx < 0 or dag is None or self.arg_ids is None:
            return -1
        if self.delegate_decl is None:
            idx = self.num_params + fidx
            if idx >= self.nargs:
                return -1
            return self._resolve_let_bvar_dag(dag, self.arg_ids[idx])
        inner_cb = self._inner_cb()
        ibid = inner_cb.bvar_field(fidx, dag)
        if ibid < 0:
            return -1
        arg_idx = inner_cb.m - 1 - ibid
        return self._resolve_let_bvar_dag(dag, self.arg_ids[arg_idx])

    def _peel_dag_expr(self, nid, cur_nlets, fidxs, pbase, rem, store, depth=6):
        """Peel nested constructors, simple-proj wrappers, and `_CtorBody` apps
        on `FlatDAG`."""
        dag = store.dag
        assert dag is not None
        decls = store.declarations
        nodes = dag.nodes
        let_val_ids = self.let_val_ids
        popped_extra = 0
        while True:
            while cur_nlets > 0 and (_s32(nodes[nid * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                bid = _s32(nodes[nid * 3 + 1])
                if 0 <= bid < cur_nlets:
                    assert let_val_ids is not None
                    li = cur_nlets - 1 - bid
                    nid = let_val_ids[li]
                    cur_nlets = li
                else:
                    break
            if rem <= pbase or (_s32(nodes[nid * 3]) & DAG_TAG_MASK) != DAG_APP:
                break
            node = nid
            n_app = 0
            while (_s32(nodes[node * 3]) & DAG_TAG_MASK) == DAG_APP:
                node = _s32(nodes[node * 3 + 1])
                n_app += 1
            nhdr = _s32(nodes[node * 3])
            if (nhdr & DAG_TAG_MASK) != DAG_CONST:
                break
            c2_decl = find_decl(decls, dag.get_name(_s32(nodes[node * 3 + 1])))
            if c2_decl is None or _dag_const_nlevels(dag, node, nhdr) != len(c2_decl.levels):
                break
            c2_kind = c2_decl.kind
            if isinstance(c2_kind, Constructor):
                fidx2 = fidxs[rem - 1]
                if fidx2 < 0:
                    break
                idx2 = c2_kind.num_params + fidx2
                if idx2 >= n_app:
                    break
                nid = _dag_app_nth_from_right(dag, nid, n_app - 1 - idx2)
                rem -= 1
                popped_extra += 1
                continue
            if isinstance(c2_kind, Definition):
                sp = simple_proj(c2_kind, dag)
                if sp >= 0 and (sp & (1 << 30)) == 0:
                    sm = (sp >> 10) & 0x3FF
                    sb = sp & 0x3FF
                    if n_app == sm:
                        nid = _dag_app_nth_from_right(dag, nid, sb)
                        continue
                c2_c = c2_kind._cache
                cb2 = c2_c.ctor_body if c2_c is not None else None
                if cb2 is None:
                    cb2 = init_ctor_body(c2_kind, store)
                m2 = cb2.m
                if m2 < 0 or n_app < m2:
                    break
                if depth > 0 and (cb2.delegate_decl is None or n_app == m2):
                    bid2, pop2 = cb2.bvar_field_chain(
                        fidxs, pbase, rem, store, depth - 1,
                    )
                    if bid2 >= 0:
                        nid = _dag_app_nth_from_right(dag, nid, n_app - m2 + bid2)
                        rem -= pop2
                        popped_extra += pop2
                        continue
                if cb2.delegate_decl is None and cb2.nlets == 0 and n_app > m2:
                    fidx2 = fidxs[rem - 1]
                    if fidx2 < 0:
                        break
                    idx2 = cb2.num_params + fidx2
                    nargs2 = cb2.nargs
                    if nargs2 <= idx2 < nargs2 + (n_app - m2):
                        arg_idx = m2 + (idx2 - nargs2)
                        nid = _dag_app_nth_from_right(dag, nid, n_app - 1 - arg_idx)
                        rem -= 1
                        popped_extra += 1
                        continue
            break
        return nid, cur_nlets, popped_extra

    def _peel_bvar_id_dag(self, dag, nid, cur_nlets):
        nodes = dag.nodes
        if (_s32(nodes[nid * 3]) & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[nid * 3 + 1])
            if cur_nlets <= bid < cur_nlets + self.m:
                return bid - cur_nlets
        return -1

    def bvar_field_chain(self, fidxs, pbase, ptop, store, depth=6):
        """When applying the projection chain `fidxs[pbase .. ptop)` (innermost
        first at `ptop - 1`) to this `_CtorBody` statically selects one of its
        lambda arguments ``BVar(bid)`` (chaining through `let_val_ids`,
        delegating `_CtorBody`s, and inline nested constructors / `_CtorBody`s),
        return ``(bid, popped)`` with ``1 <= popped <= ptop - pbase``; else
        ``(-1, 0)``."""
        dag = store.dag
        if ptop <= pbase or dag is None or self.arg_ids is None:
            return -1, 0
        if ptop - pbase == 1:
            bid = self.bvar_field(fidxs[ptop - 1], dag)
            if bid >= 0:
                return bid, 1
            return -1, 0
        if depth <= 0:
            return -1, 0
        nlets = self.nlets
        if self.delegate_decl is None:
            fidx = fidxs[ptop - 1]
            if fidx < 0:
                return -1, 0
            idx = self.num_params + fidx
            if idx >= self.nargs:
                return -1, 0
            ipop = 1
        else:
            inner_cb = self._inner_cb()
            ibid, ipop = inner_cb.bvar_field_chain(
                fidxs, pbase, ptop, store, depth - 1,
            )
            if ibid < 0:
                return -1, 0
            idx = inner_cb.m - 1 - ibid
        nid, cur_nlets, extra = self._peel_dag_expr(
            self.arg_ids[idx], nlets, fidxs, pbase, ptop - ipop, store, depth - 1,
        )
        bid = self._peel_bvar_id_dag(dag, nid, cur_nlets)
        if bid >= 0:
            return bid, ipop + extra
        return -1, 0

    @dont_inline
    def get_peel_result(self, ckey, fidxs, pbase, ptop, store):
        """Return the cached `_PeelResult` for packed chain ``ckey`` on this
        `_CtorBody` (computing and caching it on first sight)."""
        pc = self.peel_cache
        if pc is not None:
            res = pc.get(ckey, None)
            if res is not None:
                return res
        else:
            pc = {}
            self.peel_cache = pc
        res = self._compute_peel_result(fidxs, pbase, ptop, store)
        pc[ckey] = res
        return res

    def _compute_peel_result(self, fidxs, pbase, ptop, store):
        dag = store.dag
        nlets = self.nlets
        arg_ids = self.arg_ids
        if dag is None or arg_ids is None:
            return _NO_PEEL
        if self.delegate_decl is None:
            fidx = fidxs[ptop - 1]
            idx = self.num_params + fidx
            if fidx < 0 or idx >= self.nargs:
                return _NO_PEEL
            raw_field_id, cur_nlets, extra = self._peel_dag_expr(
                arg_ids[idx], nlets, fidxs, pbase, ptop - 1, store, 6,
            )
            bvar_id = self._peel_bvar_id_dag(dag, raw_field_id, cur_nlets)
            return _PeelResult(
                cur_nlets, 1 + extra, bvar_id, idx, raw_field_id,
            )
        inner_cb = self._inner_cb()
        inner_m = inner_cb.m
        ibid, ipop = inner_cb.bvar_field_chain(fidxs, pbase, ptop, store, 6)
        if ibid >= 0:
            arg_idx = inner_m - 1 - ibid
            raw_field_id, cur_nlets, extra = self._peel_dag_expr(
                arg_ids[arg_idx], nlets,
                fidxs, pbase, ptop - ipop, store, 6,
            )
            bvar_id = self._peel_bvar_id_dag(dag, raw_field_id, cur_nlets)
            return _PeelResult(
                cur_nlets, ipop + extra, bvar_id, arg_idx, raw_field_id,
            )
        return _NO_PEEL


def _expand_let_deps(bm, nlets, let_deps):
    d = 0
    b = 0
    while b < nlets:
        if (bm & (1 << b)) != 0:
            prev = nlets - 1 - b
            d |= (1 << prev) | let_deps[prev]
        b += 1
    return d


def _compute_uses_lets_masks_dag(dag, let_val_ids, arg_ids):
    """Compute transitive let-binding dependency bitmasks for `arg_ids` on `FlatDAG`."""
    nlets = len(let_val_ids)
    let_deps = [0] * nlets
    li = 1
    while li < nlets:
        lm = _dag_bvar_mask(dag, let_val_ids[li], li, 0, {})
        if lm < 0:
            let_deps[li] = (1 << li) - 1
        else:
            let_deps[li] = _expand_let_deps(lm, li, let_deps)
        li += 1
    seen = {}
    out = []
    i = 0
    nargs = len(arg_ids)
    while i < nargs:
        bm = _dag_bvar_mask(dag, arg_ids[i], nlets, 0, seen)
        if bm < 0:
            out.append((1 << nlets) - 1)
        elif bm == 0:
            out.append(0)
        else:
            out.append(_expand_let_deps(bm, nlets, let_deps))
        i += 1
    return out


_NO_CTOR_BODY = _CtorBody(-1, 0, None)


@dont_inline
def init_ctor_body(kind, store, max_depth=6):
    """Inspect `kind.value_id` on `FlatDAG` once and cache a `_CtorBody` when
    it peels via leading lambdas (and up to 8 leading lets) to a constructor
    application or to a saturated application of another `_CtorBody`
    definition."""
    declarations = store.declarations
    dag = store.dag
    cache = kind._ensure_cache()
    if kind.value_id < 0 or dag is None:
        cache.ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    nodes = dag.nodes
    cur_id = kind.value_id
    m = 0
    while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_LAM:
        cur_id = _s32(nodes[cur_id * 3 + 2])
        m += 1
    dag_let_val_ids = None
    nlets = 0
    while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_LET:
        nlets += 1
        if nlets > 8:
            cache.ctor_body = _NO_CTOR_BODY
            return _NO_CTOR_BODY
        pidx = _s32(nodes[cur_id * 3 + 2])
        if dag_let_val_ids is None:
            dag_let_val_ids = []
        dag_let_val_ids.append(_s32(dag.let_pairs[pidx << 1]))
        cur_id = _s32(dag.let_pairs[(pidx << 1) + 1])
    if (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) != DAG_APP:
        cache.ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    dag_rev_arg_ids = []
    node_id = cur_id
    while (_s32(nodes[node_id * 3]) & DAG_TAG_MASK) == DAG_APP:
        dag_rev_arg_ids.append(_s32(nodes[node_id * 3 + 2]))
        node_id = _s32(nodes[node_id * 3 + 1])
    n_app = len(dag_rev_arg_ids)
    nhdr = _s32(nodes[node_id * 3])
    if (nhdr & DAG_TAG_MASK) != DAG_CONST:
        cache.ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    target_decl = find_decl(declarations, dag.get_name(_s32(nodes[node_id * 3 + 1])))
    if target_decl is None:
        cache.ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    if _dag_const_nlevels(dag, node_id, nhdr) != len(target_decl.levels):
        cache.ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    target_kind = target_decl.kind
    if isinstance(target_kind, Constructor):
        dag_arg_ids = [dag_rev_arg_ids[n_app - 1 - i] for i in range(n_app)]
        uses_lets = (
            _compute_uses_lets_masks_dag(dag, dag_let_val_ids, dag_arg_ids)
            if dag_let_val_ids is not None
            else None
        )
        cb = _CtorBody(
            m, target_kind.num_params, uses_lets,
            let_val_ids=dag_let_val_ids, arg_ids=dag_arg_ids,
        )
        cache.ctor_body = cb
        return cb
    if isinstance(target_kind, Definition):
        if max_depth <= 0:
            return _NO_CTOR_BODY
        cache.ctor_body = _NO_CTOR_BODY
        tc = target_kind._cache
        inner_cb = tc.ctor_body if tc is not None else None
        if inner_cb is None:
            inner_cb = init_ctor_body(target_kind, store, max_depth - 1)
        if inner_cb.m >= 0 and n_app == inner_cb.m:
            dag_arg_ids = [dag_rev_arg_ids[n_app - 1 - i] for i in range(n_app)]
            uses_lets = (
                _compute_uses_lets_masks_dag(dag, dag_let_val_ids, dag_arg_ids)
                if dag_let_val_ids is not None
                else None
            )
            cb = _CtorBody(
                m, 0, uses_lets, target_decl,
                let_val_ids=dag_let_val_ids, arg_ids=dag_arg_ids,
            )
            cache.ctor_body = cb
            return cb
        tc2 = target_kind._cache
        if (tc2 is None or tc2.ctor_body is None) and max_depth < 6:
            cache.ctor_body = None
        return _NO_CTOR_BODY
    cache.ctor_body = _NO_CTOR_BODY
    return _NO_CTOR_BODY
