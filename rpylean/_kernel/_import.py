"""
AST import/export and `FlatDAG` export mixin for `ExprArena`.
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
)
from rpython.rlib.rstack import stack_almost_full

from rpylean._kernel._ll import (
    _ANON_BINDER,
    _ANON_FVAR,
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    _alloc_u32,
    _canonical_const,
    _canonical_sort,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
    rec_index,
)
from rpylean._objects._dag import (
    DAG_FORALL,
    DAG_LAM,
    DAG_SHARED_BIT,
)
from rpylean.exceptions import DeepRecursion
from rpylean.objects import (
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
    Name,
    Proj,
    Sort,
    expr_id_dict,
    syntactic_eq,
)


class _ImportMixin(object):
    """AST import/export and `FlatDAG` export boundary for `ExprArena`."""

    def sort_leaf(self, h):
        """The `Sort` a leaf handle names, or ``None``."""
        if not is_leaf(h):
            return None
        e = self.leaves[leaf_index(h)]
        if isinstance(e, Sort):
            return e
        return None

    # ---- boundary --------------------------------------------------------

    def node_of(self, h):
        """The `Expr` the record ``h`` was imported from or exported
        to, or ``None``."""
        if not self._rec_node_dirty:
            return None
        i = _s32(self.rec_node[rec_index(h)])
        if i == 0:
            return None
        return self.nodes[i - 1]

    def set_node(self, h, e):
        if not self.rec_node:
            self.rec_node = _alloc_u32(self.cap)
        ri = rec_index(h)
        if _s32(self.rec_node[ri]) != 0:
            return
        self._rec_node_dirty = True
        self.nodes.append(e)
        self.rec_node[ri] = _u32(len(self.nodes))

    def import_expr(self, e):
        """The handle for the term ``e``, memoised per arena epoch in
        `self._expr_cache`."""
        if isinstance(e, BVar):
            return self._bvar_leaf_fast(e)
        ec = self._expr_cache
        if ec is not None:
            h = ec.get(e, 0)
            if h != 0:
                return h
        return self._import_rec(e)

    def export_expr(self, h):
        """The `Expr` for ``h``, memoised per record."""
        if is_leaf(h):
            j = leaf_index(h)
            e = self.leaves[j]
            if e is _ANON_FVAR:
                e = FVar(_ANON_BINDER)
                self.leaves[j] = e
                self._fvar_uid.set(e._uid, h)
            return e
        cached = self.node_of(h)
        if cached is not None:
            return cached
        if stack_almost_full():
            raise DeepRecursion("export_expr")
        kind = self.kind(h)
        if kind == KIND_APP:
            head = App(
                self.export_expr(self.field_a(h)),
                self.export_expr(self.field_b(h)),
            )
            self.set_node(h, head)
            return head
        if kind == KIND_APPS:
            head = self.export_expr(self.field_a(h))
            off = self.field_b(h)
            n = self.info(h)
            i = n - 1
            while i >= 0:
                head = App(head, self.export_expr(_s32(self.app_args[off + i])))
                i -= 1
            self.set_node(h, head)
            return head
        if kind == KIND_LAMBDA or kind == KIND_FORALL:
            b = self.binder_of(h)
            ty = self.export_expr(self.field_a(h))
            if b is _ANON_BINDER:
                binder = Binder(Name.ANONYMOUS, ty)
            else:
                binder = b.with_type(ty)
            body = self.export_expr(self.field_b(h))
            if kind == KIND_LAMBDA:
                e = Lambda(binder, body)
            else:
                e = ForAll(binder, body)
        elif kind == KIND_PROJ:
            e = Proj(
                self.name_of(h), self.proj_index(h),
                self.export_expr(self.field_a(h)),
            )
        else:
            assert kind == KIND_LET
            pair = self.field_b(h)
            e = Let(
                self.name_of(h),
                self.export_expr(self.field_a(h)),
                self.export_expr(self.field_a(pair)),
                self.export_expr(self.field_b(pair)),
            )
        self.set_node(h, e)
        return e

    # ---- FlatDAG export --------------------------------------------------

    def _export_leaf_to_dag(self, h, dag, memo):
        bid = self.bvar_id(h)
        if bid >= 0:
            nid = dag._intern_next
            dag._intern_next = nid + 1
            dag.set_bvar(nid, bid, 0)
            memo[h] = nid
            return nid
        e = self.leaves[leaf_index(h)]
        nid = dag._intern_next
        dag._intern_next = nid + 1
        if isinstance(e, Const):
            nidx = dag._intern_name(e.name)
            lvls = e.levels
            nl = len(lvls)
            if nl == 0:
                dag.set_const0(nid, nidx, 0)
            elif nl == 1:
                l0 = lvls[0]
                dag.set_const1(
                    nid, nidx, dag._intern_level(l0), l0.has_param, 0,
                )
            elif nl == 2:
                l0 = lvls[0]
                l1 = lvls[1]
                dag.set_const2(
                    nid, nidx,
                    dag._intern_level(l0), dag._intern_level(l1),
                    l0.has_param or l1.has_param, 0,
                )
            else:
                lidxs = [dag._intern_level(lv) for lv in lvls]
                dag.set_const_many(nid, nidx, lidxs, e.has_level_param(), 0)
        elif isinstance(e, Sort):
            lvl = e.level
            dag.set_sort(nid, dag._intern_level(lvl), lvl.has_param, 0)
        elif isinstance(e, LitNat) or isinstance(e, LitStr):
            dag.set_lit(nid, e, 0)
        else:
            raise AssertionError("cannot export non-closed arena leaf to FlatDAG")  # noqa: TRY004
        memo[h] = nid
        return nid

    def export_to_dag(self, root_h, dag, memo):
        """Iteratively export closed arena handle ``root_h`` into ``dag`` in
        post-order, preserving DAG sharing via ``memo`` and stamping
        `DAG_SHARED_BIT` on shared hits."""
        existing = memo.get(root_h, -1)
        if existing >= 0:
            base = existing * 3
            dag.nodes[base] = _u32(_s32(dag.nodes[base]) | DAG_SHARED_BIT)
            return existing
        if is_leaf(root_h):
            return self._export_leaf_to_dag(root_h, dag, memo)
        stack = [root_h]
        while stack:
            item = stack.pop()
            if item >= 0:
                h = item
                got = memo.get(h, -1)
                if got >= 0:
                    base = got * 3
                    dag.nodes[base] = _u32(_s32(dag.nodes[base]) | DAG_SHARED_BIT)
                    continue
                if is_leaf(h):
                    self._export_leaf_to_dag(h, dag, memo)
                    continue
                stack.append(~h)
                kind = self.kind(h)
                if kind == KIND_APP or kind == KIND_LAMBDA or kind == KIND_FORALL:
                    stack.append(self.field_b(h))
                    stack.append(self.field_a(h))
                elif kind == KIND_APPS:
                    off = self.field_b(h)
                    n = self.info(h)
                    i = 0
                    while i < n:
                        stack.append(_s32(self.app_args[off + i]))
                        i += 1
                    stack.append(self.field_a(h))
                elif kind == KIND_PROJ:
                    stack.append(self.field_a(h))
                elif kind == KIND_LET:
                    pair = self.field_b(h)
                    stack.append(self.field_b(pair))
                    stack.append(self.field_a(pair))
                    stack.append(self.field_a(h))
                else:
                    raise AssertionError("invalid arena record kind %d" % kind)
            else:
                h = ~item
                if h in memo:
                    continue
                kind = self.kind(h)
                if kind == KIND_APP:
                    fid = memo[self.field_a(h)]
                    aid = memo[self.field_b(h)]
                    nid = dag._intern_next
                    dag._intern_next = nid + 1
                    dag.set_app(nid, fid, aid, 0)
                    memo[h] = nid
                elif kind == KIND_APPS:
                    cur_id = memo[self.field_a(h)]
                    off = self.field_b(h)
                    n = self.info(h)
                    i = n - 1
                    while i >= 0:
                        arg_id = memo[_s32(self.app_args[off + i])]
                        nid = dag._intern_next
                        dag._intern_next = nid + 1
                        dag.set_app(nid, cur_id, arg_id, 0)
                        cur_id = nid
                        i -= 1
                    memo[h] = cur_id
                elif kind == KIND_LAMBDA or kind == KIND_FORALL:
                    tid = memo[self.field_a(h)]
                    bid = memo[self.field_b(h)]
                    b = self.binder_of(h)
                    nid = dag._intern_next
                    dag._intern_next = nid + 1
                    tag = DAG_LAM if kind == KIND_LAMBDA else DAG_FORALL
                    bnidx = dag._intern_name(b.name) if dag.binder_names else 0
                    dag.set_binder(nid, tag, b.style(), bnidx, tid, bid, 0)
                    memo[h] = nid
                elif kind == KIND_PROJ:
                    sid = memo[self.field_a(h)]
                    nid = dag._intern_next
                    dag._intern_next = nid + 1
                    nidx = dag._intern_name(self.name_of(h))
                    dag.set_proj(nid, nidx, self.proj_index(h), sid, 0)
                    memo[h] = nid
                elif kind == KIND_LET:
                    pair = self.field_b(h)
                    tid = memo[self.field_a(h)]
                    vid = memo[self.field_a(pair)]
                    bid = memo[self.field_b(pair)]
                    nid = dag._intern_next
                    dag._intern_next = nid + 1
                    bnidx = (
                        dag._intern_name(self.name_of(h))
                        if dag.binder_names else 0
                    )
                    dag.set_let(nid, bnidx, tid, vid, bid, 0)
                    memo[h] = nid
                else:
                    raise AssertionError("invalid arena record kind %d" % kind)
        return memo[root_h]

    # ---- AST import (cold path for programmatic Expr trees) ----------------

    @always_inline
    def _ec_get(self, e):
        ec = self._expr_cache
        if ec is not None:
            return ec.get(e, 0)
        return 0

    @always_inline
    def _ec_put(self, e, h):
        ec = self._expr_cache
        if ec is None:
            ec = self._expr_cache = expr_id_dict()
        ec[e] = h

    @dont_inline
    def _leaf_for_miss(self, e):
        if isinstance(e, FVar):
            uid_key = e._uid
            h = self._fvar_uid.get(uid_key, 0)
            if h == 0:
                h = self._new_leaf(e)
                self._fvar_uid.set(uid_key, h)
            return h
        if isinstance(e, Const):
            e = _canonical_const(e)
        elif isinstance(e, Sort):
            e = _canonical_sort(e)
        h31 = e.hash() & 0x7FFFFFFF
        key = h31 if h31 != 0 else 1
        head = self._content_head.get(key, 0)
        cur = head
        while cur != 0:
            j = leaf_index(cur)
            if syntactic_eq(self.leaves[j], e):
                return cur
            cur = _s32(self.leaf_next[j])
        h = self._new_leaf(e)
        self.leaf_next[leaf_index(h)] = _u32(head)
        self._content_head.set(key, h)
        return h

    def _import_rec(self, e):
        if isinstance(e, BVar):
            return self._bvar_leaf_fast(e)
        h = self._ec_get(e)
        if h != 0:
            return h
        if isinstance(e, App):
            spine = [e]
            cur = e.fn
            while isinstance(cur, App):
                head = self._ec_get(cur)
                if head != 0:
                    break
                spine.append(cur)
                cur = cur.fn
            else:
                head = self._import_rec(cur)
            n = len(spine)
            if n == 1:
                arg_h = self._import_rec(e.arg)
                head = self._cons_app_fast(head, arg_h)
            else:
                smark = self._spine_top
                self.ensure_spine_room(n)
                self._spine_top = smark + n
                try:
                    i = n - 1
                    while i >= 0:
                        arg_h = self._import_rec(spine[i].arg)
                        self._spine_buf[smark + i] = _u32(arg_h)
                        i -= 1
                    head = self.cons_apps_buf(head, self._spine_buf, smark, n)
                finally:
                    self._spine_top = smark
            self._ec_put(e, head)
            if self.record_nodes:
                self.set_node(head, e)
            return head
        if isinstance(e, Const):
            return self.leaf_for(e)
        if isinstance(e, FunBase):
            type_h = self._import_rec(e.type)
            body_h = self._import_rec(e.body)
            if isinstance(e, Lambda):
                h = self.lam(e, type_h, body_h)
            else:
                h = self.forall(e, type_h, body_h)
        elif isinstance(e, Proj):
            h = self.proj(
                e.struct_name, e.field_index, self._import_rec(e.struct_expr),
            )
        elif isinstance(e, Let):
            h = self.let(
                e.name,
                self._import_rec(e.type),
                self._import_rec(e.value),
                self._import_rec(e.body),
            )
        else:
            return self.leaf_for(e)
        self._ec_put(e, h)
        if self.record_nodes:
            self.set_node(h, e)
        return h
