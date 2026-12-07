"""
AST import/export mixin for `ExprArena`.
"""

from rpython.rlib.debug import make_sure_not_resized
from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    we_are_translated,
)
from rpython.rlib.rstack import stack_almost_full

from rpylean.exceptions import DeepRecursion, IncorrectLevelCount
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
    _LP_BIT,
    _mk_forall,
    _mk_lambda,
    _next_cache_gen,
    syntactic_eq,
)

from rpylean._kernel._ll import (
    KIND_APP,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    _ANON_BINDER,
    _ANON_FVAR,
    _LGEN_MASK,
    _TABLE_SLOT_MASK,
    _alloc_u32,
    _canonical_const,
    _canonical_sort,
    _s32,
    _subst_lvl_inline,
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

    @dont_inline
    def _grow_import_spine(self, top, e):
        old = self._import_spine
        new_cap = len(old) * 2
        if new_cap <= top:
            new_cap = top + 64
        new_spine = [None] * new_cap
        make_sure_not_resized(new_spine)
        i = 0
        while i < top:
            new_spine[i] = old[i]
            i += 1
        new_spine[top] = e
        self._import_spine = new_spine
        return new_spine

    @dont_inline
    def _grow_import_spine2(self, top, e, fn):
        old = self._import_spine
        new_cap = len(old) * 2
        if new_cap <= top + 1:
            new_cap = top + 64
        new_spine = [None] * new_cap
        make_sure_not_resized(new_spine)
        i = 0
        while i < top:
            new_spine[i] = old[i]
            i += 1
        new_spine[top] = e
        new_spine[top + 1] = fn
        self._import_spine = new_spine
        return new_spine

    @dont_inline
    def _clear_import_spine(self, mark):
        spine = self._import_spine
        top = self._import_spine_len
        while top > mark:
            top -= 1
            spine[top] = None
        self._import_spine_len = mark

    def import_expr(self, e):
        """The handle for the term ``e``, memoised intrusively on `Expr._cache`
        (or in `self._cow_p` when COW mode is active)."""
        gen = self._arena_gen
        if self._cow_mode:
            if isinstance(e, BVar):
                return self._bvar_leaf_fast(e)
            cow_p = self._cow_p
            assert cow_p is not None
            h = cow_p.get(e, gen, gen)
            if h != 0:
                return h
        else:
            c = e._cache
            if (c >> 32) == gen:
                return c & _TABLE_SLOT_MASK
        mark = self._import_spine_len
        try:
            return self._import_rec(e, gen)
        finally:
            if self._import_spine_len > mark:
                self._clear_import_spine(mark)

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

    def import_expr_fvars(self, e, fvars, nf, fgen):
        """Import ``e`` while substituting outer telescope bound variables
        ``BVar(k) -> fvars[nf - 1 - k]`` (all closed `FVar` leaves) directly
        on the AST, avoiding allocating throwaway `BVar`-bearing records."""
        if nf == 0 or e.loose_bvar_range() == 0:
            return self.import_expr(e)
        if isinstance(e, BVar):
            bid = e.id
            return fvars[nf - 1 - bid] if bid < nf else self.bvar(bid - nf)
        buf = self._fvar_buf
        if nf > self._fvar_buf_cap:
            buf = self._grow_fvar_buf(nf)
        i = 0
        while i < nf:
            buf[i] = _u32(fvars[i])
            i += 1
        return self.import_expr_fvars_buf(e, nf, fgen)

    def import_expr_fvars_buf(self, e, nf, fgen):
        """Import ``e`` substituting outer telescope bound variables from
        ``self._fvar_buf[0..nf-1]``."""
        if nf == 0 or e.loose_bvar_range() == 0:
            return self.import_expr(e)
        if isinstance(e, BVar):
            bid = e.id
            if bid < nf:
                return _s32(self._fvar_buf[nf - 1 - bid])
            return self.bvar(bid - nf)
        h = self.import_expr(e)
        mark = self._spine_top
        i = nf - 1
        while i >= 0:
            self.spine_push(_s32(self._fvar_buf[i]))
            i -= 1
        try:
            return self.instantiate_multi_buf(h, mark, nf, 0)
        finally:
            self.unapp_pop(mark)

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

    def _import_expr_levels(self, target, params, clevels):
        """Import ``target`` instantiated with ``params -> clevels``."""
        n = len(params)
        if n == 0 or not target.has_level_param():
            return self.import_expr(target)
        # Identity instantiation (e.g. polymorphic decl referring to another
        # at the same universe params): reuse `_arena_gen` directly.
        if _is_identity_levels(params, clevels, n):
            return self.import_expr(target)
        lgen = self._level_cache_gen(params, clevels)
        mark = self._import_spine_len
        try:
            return self._import_with_levels(target, params, clevels, lgen)
        finally:
            if self._import_spine_len > mark:
                self._clear_import_spine(mark)

    def import_const_expr(self, const, decl, target):
        """Import ``target`` (a declaration's type, body, or recursor rule)
        instantiated with ``const.levels`` directly into record handles,
        avoiding intermediate `Expr` tree allocation."""
        params = decl.levels
        n = len(params)
        clevels = const.levels
        if len(clevels) != n:
            raise IncorrectLevelCount(const.name, n, len(clevels))
        return self._import_expr_levels(target, params, clevels)

    def _clear_cs_state(self):
        n = self._cs_gens_len
        if n > 0:
            self._clear_depth_gens(self._cs_gens, n)
            self._cs_gens_len = 0
        self._cs_base_gen = 0
        if self._cs_has_lp:
            self._cs_params = None
            self._cs_clevels = None
            self._cs_has_lp = False
            self._cs_lgen = 0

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

    @dont_inline
    def import_const_subst_buf(self, const, decl, target, arg_base, m):
        """Import ``target`` instantiated with ``const.levels`` and substitute
        ``BVar(k) -> _spine_buf[arg_base + k]`` (``0 <= k < m``)."""
        h = self.import_const_expr(const, decl, target)
        if m == 0 or target.loose_bvar_range() == 0:
            return h
        return self.instantiate_multi_buf(h, arg_base, m, 0)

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
            args = []
            cur = h
            head = None
            while True:
                if self.kind(cur) != KIND_APP:
                    head = self.export_expr(cur)
                    break
                cached = self.node_of(cur)
                if cached is not None:
                    head = cached
                    break
                args.append(cur)
                cur = self.field_a(cur)
            assert head is not None
            i = len(args) - 1
            while i >= 0:
                app = args[i]
                head = App(head, self.export_expr(self.field_b(app)))
                self.set_node(app, head)
                i -= 1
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
                e = _mk_lambda(binder, body)
            else:
                e = _mk_forall(binder, body)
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

    # ---- AST import family (unified intrusive / COW-safe) ------------------

    @always_inline
    def _p_get(self, e, gen, sgen):
        if self._cow_mode:
            cow_p = self._cow_p
            assert cow_p is not None
            return cow_p.get(e, gen, sgen)
        c = e._cache
        if (c >> 32) == gen:
            return c & _TABLE_SLOT_MASK
        return 0

    @always_inline
    def _p_put(self, e, gen, sgen, h):
        if self._cow_mode:
            cow_p = self._cow_p
            assert cow_p is not None
            cow_p.put(e, gen, sgen, h)
        elif gen > 0:
            e._cache = (gen << 32) | h

    @dont_inline
    def _leaf_for_miss(self, e):
        gen = self._arena_gen
        if self._cow_mode:
            cow_p = self._cow_p
            assert cow_p is not None
            h = cow_p.get(e, gen, gen)
            if h != 0:
                return h
        if isinstance(e, FVar):
            uid_key = e._uid
            h = self._fvar_uid.get(uid_key, 0)
            if h == 0:
                h = self._new_leaf(e)
                self._fvar_uid.set(uid_key, h)
            self._p_put(e, gen, gen, h)
            return h
        orig = e
        if isinstance(e, Const):
            e = _canonical_const(e)
        elif isinstance(e, Sort):
            e = _canonical_sort(e)
        if e is not orig:
            h = self._p_get(e, gen, gen)
            if h != 0:
                self._p_put(orig, gen, gen, h)
                return h
        h31 = e.hash() & 0x7FFFFFFF
        key = h31 if h31 != 0 else 1
        head = self._content_head.get(key, 0)
        cur = head
        while cur != 0:
            j = leaf_index(cur)
            if syntactic_eq(self.leaves[j], e):
                self._p_put(orig, gen, gen, cur)
                if e is not orig:
                    self._p_put(e, gen, gen, cur)
                return cur
            cur = _s32(self.leaf_next[j])
        h = self._new_leaf(e)
        self.leaf_next[leaf_index(h)] = _u32(head)
        self._content_head.set(key, h)
        self._p_put(orig, gen, gen, h)
        if e is not orig:
            self._p_put(e, gen, gen, h)
        return h

    @dont_inline
    def _import_const_levels_many(self, e, lvls, nlvls, params, clevels, np):
        if nlvls == 3:
            l0 = lvls[0]
            l1 = lvls[1]
            l2 = lvls[2]
            nl0 = _subst_lvl_inline(l0, params, clevels, np)
            nl1 = _subst_lvl_inline(l1, params, clevels, np)
            nl2 = _subst_lvl_inline(l2, params, clevels, np)
            if nl0 is not l0 or nl1 is not l1 or nl2 is not l2:
                return self._const_leaf3(e.name, nl0, nl1, nl2)
            return 0
        if nlvls == 4:
            l0 = lvls[0]
            l1 = lvls[1]
            l2 = lvls[2]
            l3 = lvls[3]
            nl0 = _subst_lvl_inline(l0, params, clevels, np)
            nl1 = _subst_lvl_inline(l1, params, clevels, np)
            nl2 = _subst_lvl_inline(l2, params, clevels, np)
            nl3 = _subst_lvl_inline(l3, params, clevels, np)
            if nl0 is not l0 or nl1 is not l1 or nl2 is not l2 or nl3 is not l3:
                return self._const_leaf4(e.name, nl0, nl1, nl2, nl3)
            return 0
        return self._const_leaf_many(e, params, clevels)

    @dont_inline
    def _import_const_levels(self, e, params, clevels, lgen):
        sgen = self._arena_gen
        lvls = e.levels
        nlvls = len(lvls)
        np = len(params)
        h = 0
        if nlvls == 1:
            l0 = lvls[0]
            nl0 = _subst_lvl_inline(l0, params, clevels, np)
            if nl0 is not l0:
                h = self._const_leaf1(e.name, nl0)
        elif nlvls == 2:
            l0 = lvls[0]
            l1 = lvls[1]
            nl0 = _subst_lvl_inline(l0, params, clevels, np)
            nl1 = _subst_lvl_inline(l1, params, clevels, np)
            if nl0 is not l0 or nl1 is not l1:
                h = self._const_leaf2(e.name, nl0, nl1)
        elif nlvls >= 3:
            h = self._import_const_levels_many(e, lvls, nlvls, params, clevels, np)
        if h == 0:
            h = self._p_get(e, sgen, sgen)
            if h == 0:
                h = self._leaf_for_miss(e)
        self._p_put(e, lgen, sgen, h)
        return h

    @dont_inline
    def _import_sort_levels(self, e, params, clevels, lgen):
        sgen = self._arena_gen
        leaf_e = e
        lvl = e.level
        if lvl.has_param:
            nl = _subst_lvl_inline(lvl, params, clevels, len(params))
            if nl is not lvl:
                leaf_e = nl.sort()
        h = self._p_get(leaf_e, sgen, sgen)
        if h == 0:
            h = self._leaf_for_miss(leaf_e)
        self._p_put(e, lgen, sgen, h)
        return h

    @dont_inline
    def _import_closed_miss(self, ch, sgen, save_top):
        """Cold miss path for a closed child (handles `BVar` and `Const`)."""
        if isinstance(ch, BVar):
            return self._bvar_leaf_fast(ch)
        if isinstance(ch, Const):
            return self._leaf_for_miss(ch)
        if save_top >= 0:
            self._import_spine_len = save_top
        return self._import_rec(ch, sgen)

    @dont_inline
    def _import_lp_miss(self, ch, params, clevels, lgen, save_top):
        """Cold miss path for a closed child with `has_level_param()`."""
        if isinstance(ch, Const):
            return self._import_const_levels(ch, params, clevels, lgen)
        if save_top >= 0:
            self._import_spine_len = save_top
        return self._import_with_levels(ch, params, clevels, lgen)

    @always_inline
    def _import_closed_child(self, ch, sgen, save_top):
        """Fast inline cache-hit for a closed child."""
        if self._cow_mode and isinstance(ch, BVar):
            return self._bvar_leaf_fast(ch)
        h = self._p_get(ch, sgen, sgen)
        if h != 0:
            return h
        if not we_are_translated() and isinstance(ch, App):
            if save_top >= 0:
                self._import_spine_len = save_top
            return self._import_rec(ch, sgen)
        return self._import_closed_miss(ch, sgen, save_top)

    @always_inline
    def _import_wl_child(self, ch, params, clevels, sgen, lgen, save_top):
        """Unified cache-hit for a child in `_import_with_levels`, using a
        single cache probe for both level-polymorphic and monomorphic subtrees."""
        if self._cow_mode and isinstance(ch, BVar):
            return self._bvar_leaf_fast(ch)
        use_lp = (ch._packed & _LP_BIT) != 0
        cgen = lgen if use_lp else sgen
        h = self._p_get(ch, cgen, sgen)
        if h != 0:
            return h
        if use_lp:
            return self._import_lp_miss(ch, params, clevels, lgen, save_top)
        return self._import_closed_miss(ch, sgen, save_top)

    @dont_inline
    def _import_rec_non_app(self, e, gen):
        if isinstance(e, BVar):
            return self._bvar_leaf_fast(e)
        if isinstance(e, Const):
            return self._leaf_for_miss(e)
        if isinstance(e, FunBase):
            type_h = self._import_closed_child(e.type, gen, -1)
            body_h = self._import_rec(e.body, gen)
            if isinstance(e, Lambda):
                h = self.lam(e, type_h, body_h)
            else:
                h = self.forall(e, type_h, body_h)
        elif isinstance(e, Proj):
            h = self.proj(
                e.struct_name, e.field_index, self._import_rec(e.struct_expr, gen),
            )
        elif isinstance(e, Let):
            h = self.let(
                e.name,
                self._import_rec(e.type, gen),
                self._import_rec(e.value, gen),
                self._import_rec(e.body, gen),
            )
        else:
            return self._leaf_for_miss(e)
        self._p_put(e, gen, gen, h)
        if self.record_nodes:
            self.set_node(h, e)
        return h

    def _import_rec(self, e, gen):
        if self._cow_mode and isinstance(e, BVar):
            return self._bvar_leaf_fast(e)
        h = self._p_get(e, gen, gen)
        if h != 0:
            return h
        if not isinstance(e, App):
            return self._import_rec_non_app(e, gen)
        fn = e.fn
        if isinstance(fn, App):
            fn_h = self._p_get(fn, gen, gen)
            if fn_h == 0:
                spine = self._import_spine
                mark = self._import_spine_len
                top = mark
                assert top >= 0
                if top + 1 < len(spine):
                    spine[top] = e
                    spine[top + 1] = fn
                else:
                    spine = self._grow_import_spine2(top, e, fn)
                top += 2
                cur = fn.fn
                head = 0
                while True:
                    if not isinstance(cur, App):
                        head = self._import_closed_child(cur, gen, top)
                        break
                    head = self._p_get(cur, gen, gen)
                    if head != 0:
                        break
                    assert top >= 0
                    if top < len(spine):
                        spine[top] = cur
                    else:
                        spine = self._grow_import_spine(top, cur)
                    top += 1
                    cur = cur.fn
                while top > mark:
                    top -= 1
                    assert top >= 0
                    spine = self._import_spine
                    app = spine[top]
                    spine[top] = None
                    arg_h = self._import_closed_child(app.arg, gen, top)
                    head = self._cons_app_fast(head, arg_h)
                    self._p_put(app, gen, gen, head)
                    if self.record_nodes:
                        self.set_node(head, app)
                self._import_spine_len = mark
                return head
        else:
            if self._cow_mode and isinstance(fn, BVar):
                fn_h = self._bvar_leaf_fast(fn)
            else:
                fn_h = self._p_get(fn, gen, gen)
                if fn_h == 0:
                    fn_h = (
                        self._leaf_for_miss(fn)
                        if isinstance(fn, Const)
                        else self._import_rec_non_app(fn, gen)
                    )
        arg_h = self._import_closed_child(e.arg, gen, -1)
        head = self._cons_app_fast(fn_h, arg_h)
        self._p_put(e, gen, gen, head)
        if self.record_nodes:
            self.set_node(head, e)
        return head

    @dont_inline
    def _import_with_levels_non_app(self, e, params, clevels, lgen):
        if isinstance(e, Const):
            return self._import_const_levels(e, params, clevels, lgen)
        if isinstance(e, Sort):
            return self._import_sort_levels(e, params, clevels, lgen)
        sgen = self._arena_gen
        if isinstance(e, FunBase):
            type_h = self._import_wl_child(e.type, params, clevels, sgen, lgen, -1)
            body_h = self._import_wl_child(e.body, params, clevels, sgen, lgen, -1)
            if isinstance(e, Lambda):
                h = self.lam(e, type_h, body_h)
            else:
                h = self.forall(e, type_h, body_h)
        elif isinstance(e, Proj):
            h = self.proj(
                e.struct_name, e.field_index,
                self._import_with_levels(e.struct_expr, params, clevels, lgen),
            )
        elif isinstance(e, Let):
            h = self.let(
                e.name,
                self._import_with_levels(e.type, params, clevels, lgen),
                self._import_with_levels(e.value, params, clevels, lgen),
                self._import_with_levels(e.body, params, clevels, lgen),
            )
        else:
            h = self._leaf_for_miss(e)
        self._p_put(e, lgen, sgen, h)
        return h

    def _import_with_levels(self, e, params, clevels, lgen):
        sgen = self._arena_gen
        if (e._packed & _LP_BIT) == 0:
            return self._import_closed_child(e, sgen, -1)
        h = self._p_get(e, lgen, sgen)
        if h != 0:
            return h
        if not isinstance(e, App):
            return self._import_with_levels_non_app(e, params, clevels, lgen)
        fn = e.fn
        if (fn._packed & _LP_BIT) == 0:
            fn_h = self._import_closed_child(fn, sgen, -1)
        elif isinstance(fn, App):
            fn_h = self._p_get(fn, lgen, sgen)
            if fn_h == 0:
                spine = self._import_spine
                mark = self._import_spine_len
                top = mark
                assert top >= 0
                if top + 1 < len(spine):
                    spine[top] = e
                    spine[top + 1] = fn
                else:
                    spine = self._grow_import_spine2(top, e, fn)
                top += 2
                cur = fn.fn
                head = 0
                while True:
                    if (cur._packed & _LP_BIT) == 0:
                        head = self._import_closed_child(cur, sgen, top)
                        break
                    if not isinstance(cur, App):
                        head = self._p_get(cur, lgen, sgen)
                        if head == 0:
                            head = self._import_lp_miss(cur, params, clevels, lgen, top)
                        break
                    head = self._p_get(cur, lgen, sgen)
                    if head != 0:
                        break
                    assert top >= 0
                    if top < len(spine):
                        spine[top] = cur
                    else:
                        spine = self._grow_import_spine(top, cur)
                    top += 1
                    cur = cur.fn
                while top > mark:
                    top -= 1
                    assert top >= 0
                    spine = self._import_spine
                    app = spine[top]
                    spine[top] = None
                    arg_h = self._import_wl_child(
                        app.arg, params, clevels, sgen, lgen, top,
                    )
                    head = self._cons_app_fast(head, arg_h)
                    self._p_put(app, lgen, sgen, head)
                self._import_spine_len = mark
                return head
        else:
            fn_h = self._p_get(fn, lgen, sgen)
            if fn_h == 0:
                fn_h = (
                    self._import_const_levels(fn, params, clevels, lgen)
                    if isinstance(fn, Const)
                    else self._import_with_levels_non_app(fn, params, clevels, lgen)
                )
        arg_h = self._import_wl_child(e.arg, params, clevels, sgen, lgen, -1)
        head = self._cons_app_fast(fn_h, arg_h)
        self._p_put(e, lgen, sgen, head)
        return head
