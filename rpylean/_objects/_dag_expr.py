"""
`FlatDAG <-> Expr` codec and bound-variable query mixin (`_FlatDAGExprMixin`)
for :class:`rpylean._objects._dag.FlatDAG`.

Mixed into `FlatDAG` via `import_from_mixin` so interning maps, materialization
caches, and slab pointers stay flat fields on `FlatDAG` with zero overhead.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline, r_dict, specialize

from rpylean._objects._dag_tags import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_FORALL,
    DAG_LAM,
    DAG_LBR_SHIFT,
    DAG_LET,
    DAG_LIT,
    DAG_PROJ,
    DAG_SHARED_BIT,
    DAG_SORT,
    DAG_SUB_MASK,
    DAG_SUB_SHIFT,
    DAG_TAG_MASK,
)
from rpylean._objects._exprs import (
    App,
    Binder,
    BVar,
    Const,
    ForAll,
    FunBase,
    FVar,
    Lambda,
    Let,
    LitNat,
    LitStr,
    Proj,
    Sort,
    _mk_bvar,
    _mk_const1,
    _mk_const2,
    expr_id_dict,
)
from rpylean._objects._levels import LEVEL_ZERO
from rpylean._objects._names import Name, name_dict
from rpylean._rlib.rraw import s32 as _s32, u32 as _u32


def _lvl_id_eq(a, b):
    return a is b


def _lvl_id_hash(lvl):
    return lvl.hash()


def _mat_get(cache, local, cid):
    res = cache.get(cid, None)
    if res is None:
        return local[cid]
    return res


class _FlatDAGExprMixin(object):
    """`Expr` interning, `materialize`, and `has_bvar_lt` methods for `FlatDAG`."""

    @dont_inline
    def _has_bvar_lt_iter(self, nid, limit, depth):
        nodes = self.nodes
        stack = [(nid, depth)]
        seen = None
        steps = 0
        while stack:
            cur, d = stack.pop()
            base = cur * 3
            hdr = _s32(nodes[base])
            if (hdr >> DAG_LBR_SHIFT) <= d:
                continue
            if d > 256:
                return True
            tag = hdr & DAG_TAG_MASK
            if tag == DAG_BVAR:
                bid = _s32(nodes[base + 1])
                if d <= bid < d + limit:
                    return True
                continue
            steps += 1
            if steps > 8:
                if seen is None:
                    seen = {}
                key = (cur, d)
                if key in seen:
                    continue
                if len(seen) >= 8192:
                    return True
                seen[key] = True
            if tag == DAG_APP:
                stack.append((_s32(nodes[base + 2]), d))
                stack.append((_s32(nodes[base + 1]), d))
            elif tag == DAG_LAM or tag == DAG_FORALL:
                stack.append((_s32(nodes[base + 2]), d + 1))
                stack.append((_s32(nodes[base + 1]), d))
            elif tag == DAG_LET:
                pidx = _s32(nodes[base + 2])
                lpairs = self.let_pairs
                stack.append((_s32(lpairs[(pidx << 1) + 1]), d + 1))
                stack.append((_s32(lpairs[pidx << 1]), d))
                stack.append((_s32(nodes[base + 1]), d))
            elif tag == DAG_PROJ:
                stack.append((_s32(nodes[base + 1]), d))
        return False

    def has_bvar_lt(self, root_id, limit, depth=0):
        """Whether node ``root_id`` contains a bound variable referring to
        indices ``[depth, depth + limit)`` (conservatively `True` on deep or
        very large DAGs)."""
        if limit <= 0:
            return False
        nodes = self.nodes
        nid = root_id
        hdr = _s32(nodes[nid * 3])
        if (hdr >> DAG_LBR_SHIFT) <= depth:
            return False
        while (hdr & DAG_TAG_MASK) == DAG_PROJ:
            nid = _s32(nodes[nid * 3 + 1])
            hdr = _s32(nodes[nid * 3])
            if (hdr >> DAG_LBR_SHIFT) <= depth:
                return False
        tag = hdr & DAG_TAG_MASK
        if tag == DAG_BVAR:
            bid = _s32(nodes[nid * 3 + 1])
            return depth <= bid < depth + limit
        if tag == DAG_APP:
            fn = _s32(nodes[nid * 3 + 1])
            arg = _s32(nodes[nid * 3 + 2])
            fhdr = _s32(nodes[fn * 3])
            ahdr = _s32(nodes[arg * 3])
            if (fhdr >> DAG_LBR_SHIFT) <= depth:
                if (ahdr & DAG_TAG_MASK) == DAG_BVAR:
                    bid = _s32(nodes[arg * 3 + 1])
                    return depth <= bid < depth + limit
            elif (ahdr >> DAG_LBR_SHIFT) <= depth and (fhdr & DAG_TAG_MASK) == DAG_BVAR:
                bid = _s32(nodes[fn * 3 + 1])
                return depth <= bid < depth + limit
        return self._has_bvar_lt_iter(nid, limit, depth)

    def lookup_interned_expr(self, expr):
        emap = self._intern_expr_map
        if emap is None:
            return -1
        return emap.get(expr, -1)

    def get_intern_mark_binder_nid(self):
        return self._intern_mark_binder_nid

    def clear_intern_maps(self):
        """Release temporary interning hash tables after bulk loading."""
        self._intern_name_map = None
        self._intern_level_map = None
        self._intern_expr_map = None
        self._intern_binder_fvar_ids = None

    def clear_mat_cache(self):
        if self._mat_cache:
            self._mat_cache = {}
        self.clear_intern_maps()
        self.fvars = None

    @always_inline
    def alloc_intern_slot(self):
        """Reserve and return the next node index for AST/arena interning."""
        nid = self._intern_next
        self._intern_next = nid + 1
        return nid

    def intern_sort(self, level, sbit=0):
        """Intern a `DAG_SORT` node for ``level`` and return its node index."""
        nid = self.alloc_intern_slot()
        lidx = self._intern_level(level)
        self.set_sort(nid, lidx, level.has_param, sbit)
        return nid

    @specialize.call_location()
    def intern_const(self, name, levels, sbit=0):
        """Intern a `DAG_CONST` node for ``(name, levels)`` and return its node index."""
        nid = self.alloc_intern_slot()
        nidx = self._intern_name(name)
        nl = len(levels)
        if nl == 0:
            self.set_const0(nid, nidx, sbit)
        elif nl == 1:
            l0 = levels[0]
            self.set_const1(
                nid, nidx, self._intern_level(l0), l0.has_param, sbit,
            )
        elif nl == 2:
            l0 = levels[0]
            l1 = levels[1]
            self.set_const2(
                nid, nidx,
                self._intern_level(l0), self._intern_level(l1),
                l0.has_param or l1.has_param, sbit,
            )
        else:
            lidxs = [0] * nl
            has_lp = False
            for i in range(nl):
                lv = levels[i]
                lidxs[i] = self._intern_level(lv)
                if lv.has_param:
                    has_lp = True
            self.set_const_many(nid, nidx, lidxs, has_lp, sbit)
        return nid

    @dont_inline
    def _init_intern_name_map(self):
        nmap = name_dict()
        names = self.names
        for i in range(1, len(names)):
            nm = names[i]
            if nm is not Name.ANONYMOUS:
                nmap[nm] = i
        self._intern_name_map = nmap
        return nmap

    def _intern_name(self, name):
        if name is Name.ANONYMOUS:
            return 0
        nmap = self._intern_name_map
        if nmap is None:
            nmap = self._init_intern_name_map()
        idx = nmap.get(name, -1)
        if idx >= 0:
            return idx
        idx = len(self.names)
        self.names.append(name)
        nmap[name] = idx
        return idx

    @dont_inline
    def _init_intern_level_map(self):
        lmap = r_dict(_lvl_id_eq, _lvl_id_hash)
        levels = self.levels
        for i in range(1, len(levels)):
            lv = levels[i]
            if lv is not LEVEL_ZERO:
                lmap[lv] = i
        self._intern_level_map = lmap
        return lmap

    def _intern_level(self, lvl):
        if lvl is LEVEL_ZERO:
            return 0
        lmap = self._intern_level_map
        if lmap is None:
            lmap = self._init_intern_level_map()
        idx = lmap.get(lvl, -1)
        if idx >= 0:
            return idx
        idx = len(self.levels)
        self.levels.append(lvl)
        lmap[lvl] = idx
        return idx

    def intern_expr(self, expr, allow_fvar=False, mark_binder=None):
        """Intern an `Expr` AST into this `FlatDAG` (preserving sharing) and
        return its node index, or ``-1`` if the expression cannot be
        represented (e.g. contains `FVar` when ``allow_fvar`` is False, or
        out-of-range indices)."""
        emap = self._intern_expr_map
        if emap is None:
            emap = expr_id_dict()
            self._intern_expr_map = emap
        existing = emap.get(expr, -2)
        if existing != -2:
            if existing >= 0:
                base = existing * 3
                self.nodes[base] = _u32(_s32(self.nodes[base]) | DAG_SHARED_BIT)
            return existing
        stack_e = [expr]
        stack_state = [0]
        while stack_e:
            e = stack_e.pop()
            st = stack_state.pop()
            if st == 0:
                got = emap.get(e, -2)
                if got != -2:
                    if got >= 0:
                        base = got * 3
                        self.nodes[base] = _u32(_s32(self.nodes[base]) | DAG_SHARED_BIT)
                    continue
                if isinstance(e, App):
                    stack_e.append(e)
                    stack_state.append(1)
                    stack_e.append(e.arg)
                    stack_state.append(0)
                    stack_e.append(e.fn)
                    stack_state.append(0)
                elif isinstance(e, Lambda) or isinstance(e, ForAll):
                    stack_e.append(e)
                    stack_state.append(1)
                    stack_e.append(e.body)
                    stack_state.append(0)
                    stack_e.append(e.type)
                    stack_state.append(0)
                elif isinstance(e, Let):
                    stack_e.append(e)
                    stack_state.append(1)
                    stack_e.append(e.body)
                    stack_state.append(0)
                    stack_e.append(e.value)
                    stack_state.append(0)
                    stack_e.append(e.type)
                    stack_state.append(0)
                elif isinstance(e, Proj):
                    stack_e.append(e)
                    stack_state.append(1)
                    stack_e.append(e.struct_expr)
                    stack_state.append(0)
                elif isinstance(e, BVar):
                    bid = e.id
                    if bid < 0 or bid >= (1 << 31):
                        emap[e] = -1
                    else:
                        nid = self.alloc_intern_slot()
                        self.set_bvar(nid, bid, 0)
                        emap[e] = nid
                elif isinstance(e, Sort):
                    emap[e] = self.intern_sort(e.level, 0)
                elif isinstance(e, Const):
                    emap[e] = self.intern_const(e.name, e.levels, 0)
                elif isinstance(e, LitNat) or isinstance(e, LitStr):
                    nid = self.alloc_intern_slot()
                    self.set_lit(nid, e, 0)
                    emap[e] = nid
                elif allow_fvar and isinstance(e, FVar):
                    b = e.binder
                    if b is not None and b.type is not None:
                        stack_e.append(e)
                        stack_state.append(1)
                        stack_e.append(b.type)
                        stack_state.append(0)
                    else:
                        nid = self.alloc_intern_slot()
                        self.set_fvar(nid, e, 0, 0)
                        emap[e] = nid
                else:
                    emap[e] = -1
            else:
                if e in emap:
                    continue
                if isinstance(e, App):
                    fid = emap[e.fn]
                    aid = emap[e.arg]
                    if fid < 0 or aid < 0:
                        emap[e] = -1
                    else:
                        nid = self.alloc_intern_slot()
                        self.set_app(nid, fid, aid, 0)
                        emap[e] = nid
                elif isinstance(e, FunBase):
                    tid = emap[e.type]
                    bid = emap[e.body]
                    if tid < 0 or bid < 0:
                        emap[e] = -1
                    else:
                        nid = self.alloc_intern_slot()
                        tag = DAG_LAM if isinstance(e, Lambda) else DAG_FORALL
                        bnidx = self._intern_name(e.name) if self.binder_names else 0
                        self.set_binder(nid, tag, e.binder_style(), bnidx, tid, bid, 0)
                        if allow_fvar or mark_binder is not None:
                            b = e.get_binder()
                            if allow_fvar:
                                fid = b.fvar_id()
                                if fid >= 0:
                                    fmap = self._intern_binder_fvar_ids
                                    if fmap is None:
                                        fmap = {}
                                        self._intern_binder_fvar_ids = fmap
                                    fmap[nid] = fid
                            if mark_binder is not None and b is mark_binder and self._intern_mark_binder_nid < 0:
                                self._intern_mark_binder_nid = nid
                        emap[e] = nid
                elif isinstance(e, Let):
                    tid = emap[e.type]
                    vid = emap[e.value]
                    bid = emap[e.body]
                    if tid < 0 or vid < 0 or bid < 0:
                        emap[e] = -1
                    else:
                        nid = self.alloc_intern_slot()
                        bnidx = self._intern_name(e.name) if self.binder_names else 0
                        self.set_let(nid, bnidx, tid, vid, bid, 0)
                        emap[e] = nid
                elif isinstance(e, Proj):
                    sid = emap[e.struct_expr]
                    fidx = e.field_index
                    if sid < 0 or fidx < 0 or fidx >= (1 << 31):
                        emap[e] = -1
                    else:
                        nid = self.alloc_intern_slot()
                        nidx = self._intern_name(e.struct_name)
                        self.set_proj(nid, nidx, fidx, sid, 0)
                        emap[e] = nid
                elif allow_fvar and isinstance(e, FVar):
                    b = e.binder
                    tid = emap[b.type] if (b is not None and b.type is not None) else 0
                    nid = self.alloc_intern_slot()
                    self.set_fvar(nid, e, tid if tid > 0 else 0, 0)
                    emap[e] = nid
        return emap[expr]

    def _materialize_leaf(self, eidx, hdr, base):
        nodes = self.nodes
        tag = hdr & DAG_TAG_MASK
        if tag == DAG_BVAR:
            return _mk_bvar(_s32(nodes[base + 1]))
        if tag == DAG_SORT:
            lidx = _s32(nodes[base + 1])
            lvl = self.levels[lidx] if lidx < len(self.levels) else LEVEL_ZERO
            return lvl.sort()
        if tag == DAG_CONST:
            nidx = _s32(nodes[base + 1])
            name = self.get_name(nidx)
            sub = (hdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
            if sub == 0:
                return name.const()
            levels = self.levels
            if sub == 1:
                return _mk_const1(name, levels[_s32(nodes[base + 2])])
            start = _s32(nodes[base + 2])
            lids = self.level_ids
            cnt = _s32(lids[start])
            if cnt == 2:
                return _mk_const2(
                    name,
                    levels[_s32(lids[start + 1])],
                    levels[_s32(lids[start + 2])],
                )
            lvls = [levels[_s32(lids[start + 1 + i])] for i in range(cnt)]
            return Const(name, lvls)
        if tag == DAG_LIT:
            return self.lits[_s32(nodes[base + 1])]
        raise AssertionError("invalid FlatDAG leaf tag %d at %d" % (tag, eidx))

    @dont_inline
    def materialize(self, root_id, cache_result=True):
        """Iteratively materialize `FlatDAG` subgraph ``root_id`` into `Expr`
        AST objects, preserving DAG sharing via `DAG_SHARED_BIT`."""
        cache = self._mat_cache
        cached = cache.get(root_id, None)
        if cached is not None:
            return cached
        nodes = self.nodes
        hdr = _s32(nodes[root_id * 3])
        tag = hdr & DAG_TAG_MASK
        if tag == DAG_BVAR or tag == DAG_SORT or tag == DAG_CONST or tag == DAG_LIT:
            res = self._materialize_leaf(root_id, hdr, root_id * 3)
            if cache_result and (hdr & DAG_SHARED_BIT) != 0:
                cache[root_id] = res
            return res

        # Iterative post-order traversal using an explicit work stack.
        # Positive entries are unvisited node IDs; negative entries `~nid`
        # mean all children of `nid` are now in `local`/`cache`.
        local = {}
        stack = [root_id]
        while stack:
            item = stack.pop()
            if item >= 0:
                nid = item
                if nid in local or nid in cache:
                    continue
                base = nid * 3
                nhdr = _s32(nodes[base])
                ntag = nhdr & DAG_TAG_MASK
                if (ntag == DAG_BVAR or ntag == DAG_SORT
                        or ntag == DAG_CONST or ntag == DAG_LIT):
                    res = self._materialize_leaf(nid, nhdr, base)
                    if cache_result and (nhdr & DAG_SHARED_BIT) != 0:
                        cache[nid] = res
                    else:
                        local[nid] = res
                    continue
                stack.append(~nid)
                if ntag == DAG_APP or ntag == DAG_LAM or ntag == DAG_FORALL:
                    c1 = _s32(nodes[base + 1])
                    c2 = _s32(nodes[base + 2])
                    if c2 not in local and c2 not in cache:
                        stack.append(c2)
                    if c1 not in local and c1 not in cache:
                        stack.append(c1)
                elif ntag == DAG_PROJ:
                    c1 = _s32(nodes[base + 1])
                    if c1 not in local and c1 not in cache:
                        stack.append(c1)
                elif ntag == DAG_LET:
                    c1 = _s32(nodes[base + 1])
                    pidx = _s32(nodes[base + 2])
                    lpairs = self.let_pairs
                    c2 = _s32(lpairs[pidx << 1])
                    c3 = _s32(lpairs[(pidx << 1) + 1])
                    if c3 not in local and c3 not in cache:
                        stack.append(c3)
                    if c2 not in local and c2 not in cache:
                        stack.append(c2)
                    if c1 not in local and c1 not in cache:
                        stack.append(c1)
                else:
                    raise AssertionError(
                        "invalid FlatDAG tag %d at %d" % (ntag, nid),
                    )
            else:
                nid = ~item
                if nid in local or nid in cache:
                    continue
                base = nid * 3
                nhdr = _s32(nodes[base])
                ntag = nhdr & DAG_TAG_MASK
                if ntag == DAG_APP:
                    c1 = _s32(nodes[base + 1])
                    c2 = _s32(nodes[base + 2])
                    res = App(
                        _mat_get(cache, local, c1),
                        _mat_get(cache, local, c2),
                    )
                elif ntag == DAG_LAM or ntag == DAG_FORALL:
                    c1 = _s32(nodes[base + 1])
                    c2 = _s32(nodes[base + 2])
                    style = (nhdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
                    ty_e = _mat_get(cache, local, c1)
                    body_e = _mat_get(cache, local, c2)
                    bname = self.binder_name(nid)
                    if ntag == DAG_LAM:
                        res = Lambda(Binder(bname, ty_e, style=style), body_e)
                    else:
                        res = ForAll(Binder(bname, ty_e, style=style), body_e)
                elif ntag == DAG_PROJ:
                    c1 = _s32(nodes[base + 1])
                    pidx = _s32(nodes[base + 2])
                    ppairs = self.proj_pairs
                    snidx = _s32(ppairs[pidx << 1])
                    fidx = _s32(ppairs[(pidx << 1) + 1])
                    res = Proj(
                        self.get_name(snidx), fidx, _mat_get(cache, local, c1),
                    )
                elif ntag == DAG_LET:
                    c1 = _s32(nodes[base + 1])
                    pidx = _s32(nodes[base + 2])
                    lpairs = self.let_pairs
                    c2 = _s32(lpairs[pidx << 1])
                    c3 = _s32(lpairs[(pidx << 1) + 1])
                    res = Let(
                        self.binder_name(nid),
                        _mat_get(cache, local, c1),
                        _mat_get(cache, local, c2),
                        _mat_get(cache, local, c3),
                    )
                else:
                    raise AssertionError(
                        "invalid FlatDAG tag %d at %d" % (ntag, nid),
                    )
                if cache_result and (nhdr & DAG_SHARED_BIT) != 0:
                    cache[nid] = res
                else:
                    local[nid] = res
        return _mat_get(cache, local, root_id)
