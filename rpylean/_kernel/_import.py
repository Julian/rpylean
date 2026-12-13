"""
AST import/export mixin for `ExprArena`.
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
)
from rpython.rlib.rstack import stack_almost_full

from rpylean.exceptions import DeepRecursion
from rpylean._objects._names import _next_cache_gen
from rpylean.objects import (
    App,
    BVar,
    Binder,
    Const,
    FVar,
    ForAll,
    FunBase,
    Lambda,
    Let,
    LevelParam,
    Name,
    Proj,
    Sort,
    expr_id_dict,
    syntactic_eq,
)

from rpylean._kernel._ll import (
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    _ANON_BINDER,
    _ANON_FVAR,
    _LGEN_MASK,
    _alloc_u32,
    _canonical_const,
    _canonical_sort,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
    rec_index,
)


@always_inline
def _is_identity_levels(params, clevels, n):
    """Whether `clevels` is the identity instantiation `[LevelParam(p) for p in params]`
    without allocating or mutating `_LEVEL_PARAM_CACHE` on shared COW pages."""
    i = 0
    while i < n:
        cl = clevels[i]
        if not isinstance(cl, LevelParam) or cl.name is not params[i]:
            return False
        i += 1
    return True


class _ImportMixin(object):
    """AST import/export and depth-generation caches for `ExprArena`."""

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
        `self._expr_cache` without mutating `Expr`."""
        if isinstance(e, BVar):
            return self._bvar_leaf_fast(e)
        ec = self._expr_cache
        if ec is not None:
            h = ec.get(e, 0)
            if h != 0:
                return h
        return self._import_rec(e)

    @dont_inline
    def _depth_gen_for_depth(self, gens, depth):
        while depth >= len(gens):
            gens.append(0)
        g = gens[depth]
        if g == 0:
            g = _next_cache_gen()
            gens[depth] = g
        return g

    def _clear_depth_gens(self, gens, n):
        i = 0
        while i < n:
            gens[i] = 0
            i += 1

    def clear_fvar_gens(self):
        n = self._fvar_gens_len
        if n > 0:
            self._clear_depth_gens(self._fvar_gens, n)
            self._fvar_gens_len = 0
        self._fvar_base_gen = 0

    def _fvar_gen_for_depth(self, depth):
        gens = self._fvar_gens
        if depth < len(gens):
            g = gens[depth]
            if g != 0:
                return g
        g = self._depth_gen_for_depth(gens, depth)
        if depth + 1 > self._fvar_gens_len:
            self._fvar_gens_len = depth + 1
        return g

    def _level_cache_gen(self, params, clevels):
        """Return (and lazily allocate) the persistent per-epoch cache
        generation for universe-level substitution ``params -> clevels``."""
        n = len(params)
        if n == 1:
            p0 = params[0]
            l0 = clevels[0]
            slot = ((p0.hash() * 1000003) ^ l0.hash()) & _LGEN_MASK
            if self._lgen1_p[slot] is p0 and self._lgen1_l[slot] is l0:
                return self._lgen1_g[slot]
            lgen = _next_cache_gen()
            if lgen > 0:
                self._lgen1_p[slot] = p0
                self._lgen1_l[slot] = l0
                self._lgen1_g[slot] = lgen
                self._lgen1_dirty = True
            return lgen
        if n == 2:
            p0 = params[0]
            p1 = params[1]
            l0 = clevels[0]
            l1 = clevels[1]
            hh = ((p0.hash() * 1000003) ^ p1.hash()) * 1000003
            hh = ((hh ^ l0.hash()) * 1000003) ^ l1.hash()
            slot = hh & _LGEN_MASK
            if (self._lgen2_p0[slot] is p0
                    and self._lgen2_p1[slot] is p1
                    and self._lgen2_l0[slot] is l0
                    and self._lgen2_l1[slot] is l1):
                return self._lgen2_g[slot]
            lgen = _next_cache_gen()
            if lgen > 0:
                self._lgen2_p0[slot] = p0
                self._lgen2_p1[slot] = p1
                self._lgen2_l0[slot] = l0
                self._lgen2_l1[slot] = l1
                self._lgen2_g[slot] = lgen
                self._lgen2_dirty = True
            return lgen
        hh = n
        i = 0
        while i < n:
            hh = ((hh * 1000003) ^ params[i].hash()) * 1000003 ^ clevels[i].hash()
            i += 1
        slot = hh & _LGEN_MASK
        cp = self._lgenN_p[slot]
        cl = self._lgenN_l[slot]
        hit = False
        if cp is not None and cl is not None and len(cp) == n:
            hit = True
            i = 0
            while i < n:
                if cp[i] is not params[i] or cl[i] is not clevels[i]:
                    hit = False
                    break
                i += 1
        if hit:
            return self._lgenN_g[slot]
        lgen = _next_cache_gen()
        if lgen > 0:
            self._lgenN_p[slot] = params
            self._lgenN_l[slot] = clevels
            self._lgenN_g[slot] = lgen
            self._lgenN_dirty = True
        return lgen

    def _clear_cs_state(self):
        n = self._cs_gens_len
        if n > 0:
            self._clear_depth_gens(self._cs_gens, n)
            self._cs_gens_len = 0
        if self._cs_has_lp:
            self._cs_params = None
            self._cs_clevels = None
            self._cs_has_lp = False

    def _cs_gen_for_depth(self, depth):
        gens = self._cs_gens
        if depth < len(gens):
            g = gens[depth]
            if g != 0:
                return g
        g = self._depth_gen_for_depth(gens, depth)
        if depth + 1 > self._cs_gens_len:
            self._cs_gens_len = depth + 1
        return g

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
