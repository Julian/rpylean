"""
AST import/export mixin and COW/non-COW import factory for `ExprArena`.
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    r_dict,
    we_are_translated,
)
from rpython.rlib.rstack import stack_almost_full

from rpylean.exceptions import IncorrectLevelCount, DeepRecursion
from rpylean.objects import (
    App,
    BVar,
    Const,
    FVar,
    ForAll,
    Lambda,
    Let,
    LevelParam,
    Proj,
    Sort,
    _SHARED_BIT,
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
    _check_stack_arena,
    _expr_id_hash,
    _expr_is,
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
        spine = self._import_spine
        new_cap = len(spine) * 2
        if new_cap <= top:
            new_cap = top + 64
        spine.extend([None] * (new_cap - len(spine)))
        spine[top] = e

    @dont_inline
    def _clear_import_spine(self, mark):
        spine = self._import_spine
        top = self._import_spine_len
        while top > mark:
            top -= 1
            spine[top] = None
        self._import_spine_len = mark

    def import_expr(self, e):
        """The handle for the term ``e``, memoised intrusively on `Expr._cache`."""
        gen = self._arena_gen
        c = e._cache
        if (c >> 32) == gen:
            return c & _TABLE_SLOT_MASK
        if self._cow_mode:
            return self._import_expr_cow(e)
        mark = self._import_spine_len
        try:
            return self._import_rec(e, gen, 0)
        finally:
            if self._import_spine_len > mark:
                self._clear_import_spine(mark)

    @dont_inline
    def _import_expr_cow(self, e):
        if e.__class__ is BVar:
            return self._bvar_leaf_fast(e)
        gen = self._arena_gen
        cow_p = self._cow_p
        assert cow_p is not None
        h = cow_p.get(e, gen, gen)
        if h != 0:
            return h
        mark = self._import_spine_len
        try:
            return self._import_rec_cow(e, gen, 0)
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

    @dont_inline
    def _depth_multi_put(self, mm, e, depth, h):
        if mm is None:
            n = depth + 1 if depth >= 16 else 16
            mm = [None] * n
        else:
            while depth >= len(mm):
                mm.append(None)
        dm = mm[depth]
        if dm is None:
            # In translated RPython a plain `{}` already keys object instances
            # by identity (`ll_identityhash` + pointer compare) without indirect
            # callback overhead; untranslated Python 2.7 needs `r_dict` to
            # bypass `Expr.__eq__`.
            dm = mm[depth] = (
                {} if we_are_translated()
                else r_dict(_expr_is, _expr_id_hash)
            )
        dm[e] = h
        return mm

    @dont_inline
    def _depth_multi_get(self, mm, e, depth):
        if mm is not None and depth < len(mm):
            dm = mm[depth]
            if dm is not None:
                return dm.get(e, 0)
        return 0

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
        if self._fvar_multi is not None:
            self._fvar_multi = None
        if self._cow_t is not None and self._cow_t.ovf is not None:
            self._cow_t.ovf = None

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

    @dont_inline
    def _fvar_cache_put(self, e, depth, dgen, h):
        if dgen > 0:
            base = self._fvar_base_gen
            if base > 0 and (e._cache >> 32) >= base and (e._cache >> 32) != dgen:
                self._fvar_multi = self._depth_multi_put(self._fvar_multi, e, depth, h)
                return
            e._cache = (dgen << 32) | h

    @dont_inline
    def _fvar_multi_get(self, e, depth):
        return self._depth_multi_get(self._fvar_multi, e, depth)

    def import_expr_fvars(self, e, fvars, nf, fgen):
        """Import ``e`` while substituting outer telescope bound variables
        ``BVar(k) -> fvars[nf - 1 - k]`` (all closed `FVar` leaves) directly
        on the AST, avoiding allocating throwaway `BVar`-bearing records."""
        if nf == 0 or e.loose_bvar_range() == 0:
            return self.import_expr(e)
        if e.__class__ is BVar:
            assert isinstance(e, BVar)
            bid = e.id
            return fvars[nf - 1 - bid] if bid < nf else self.bvar(bid - nf)
        if self._cow_mode:
            return self._import_expr_fvars_cow(e, fvars, nf, fgen)
        if fgen > 0:
            if (e._packed & _SHARED_BIT) != 0:
                c = e._cache
                if (c >> 32) == fgen:
                    return c & _TABLE_SLOT_MASK
            if self._fvar_base_gen == 0:
                self._fvar_base_gen = fgen
        mark = self._import_spine_len
        try:
            return self._import_fvars_rec(e, fvars, nf, 0, fgen, 0)
        finally:
            if self._import_spine_len > mark:
                self._clear_import_spine(mark)

    @dont_inline
    def _import_expr_fvars_cow(self, e, fvars, nf, fgen):
        if fgen > 0:
            if self._fvar_base_gen == 0:
                self._fvar_base_gen = fgen
            if (e._packed & _SHARED_BIT) != 0:
                cow_t = self._cow_t
                assert cow_t is not None
                floor = self._fvar_base_gen
                h = cow_t.get(e, fgen, floor if floor > 0 else fgen)
                if h != 0:
                    return h
        mark = self._import_spine_len
        try:
            return self._import_fvars_rec_cow(e, fvars, nf, 0, fgen, 0)
        finally:
            if self._import_spine_len > mark:
                self._clear_import_spine(mark)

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

    def import_const_expr(self, const, decl, target):
        """Import ``target`` (a declaration's type, body, or recursor rule)
        instantiated with ``const.levels`` directly into record handles,
        avoiding intermediate `Expr` tree allocation."""
        params = decl.levels
        n = len(params)
        clevels = const.levels
        if len(clevels) != n:
            raise IncorrectLevelCount(const.name, n, len(clevels))
        if n == 0 or not target.has_level_param():
            return self.import_expr(target)
        # Identity instantiation (e.g. polymorphic decl referring to another
        # at the same universe params): reuse `_arena_gen` directly.
        if _is_identity_levels(params, clevels, n):
            return self.import_expr(target)
        lgen = self._level_cache_gen(params, clevels)
        mark = self._import_spine_len
        try:
            if self._cow_mode:
                return self._import_with_levels_cow(target, params, clevels, lgen, 0)
            return self._import_with_levels(target, params, clevels, lgen, 0)
        finally:
            if self._import_spine_len > mark:
                self._clear_import_spine(mark)

    def _clear_cs_state(self):
        n = self._cs_gens_len
        if n > 0:
            self._clear_depth_gens(self._cs_gens, n)
            self._cs_gens_len = 0
        self._cs_base_gen = 0
        if self._cs_multi is not None:
            self._cs_multi = None
        if (self._cow_t is not None and self._cow_t.ovf is not None
                and self._fvar_base_gen == 0):
            self._cow_t.ovf = None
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
    def _cs_cache_put(self, e, depth, dgen, h):
        if dgen > 0:
            base = self._cs_base_gen
            if base > 0 and (e._cache >> 32) >= base and (e._cache >> 32) != dgen:
                self._cs_multi = self._depth_multi_put(self._cs_multi, e, depth, h)
                return
            e._cache = (dgen << 32) | h

    @dont_inline
    def _cs_multi_get(self, e, depth):
        return self._depth_multi_get(self._cs_multi, e, depth)

    @dont_inline
    def import_const_subst_buf(self, const, decl, target, arg_base, m):
        """Import ``target`` instantiated with ``const.levels`` while
        simultaneously substituting ``BVar(k) -> _spine_buf[arg_base + k]``
        (``0 <= k < m``) in a single AST pass, avoiding throwaway `BVar`
        records and a second `instantiate_multi_buf` traversal while
        preserving persistent `_lgen` caches on all closed polymorphic
        subtrees."""
        params = decl.levels
        np = len(params)
        clevels = const.levels
        if len(clevels) != np:
            raise IncorrectLevelCount(const.name, np, len(clevels))
        if m == 0 or target.loose_bvar_range() == 0:
            return self.import_const_expr(const, decl, target)
        if target.__class__ is BVar:
            assert isinstance(target, BVar)
            bid = target.id
            return self.spine_arg(arg_base + bid) if bid < m else self.bvar(bid - m)
        has_lp = False
        lgen = 0
        if np > 0 and target.has_level_param():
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
        self._cs_base = arg_base
        self._cs_m = m
        self._cs_base_gen = fgen
        mark = self._import_spine_len
        try:
            if self._cow_mode:
                return self._import_const_subst_rec_cow(target, 0, fgen, 0)
            return self._import_const_subst_rec(target, 0, fgen, 0)
        finally:
            if self._import_spine_len > mark:
                self._clear_import_spine(mark)
            self._clear_cs_state()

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
            binder = self.binder_of(h).with_type(
                self.export_expr(self.field_a(h)),
            )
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


def _install_import_family(arena_cls, cow):
    """Import-time factory installing either the intrusive-`_cache` (`cow=False`)
    or COW-free worker-private (`cow=True`) AST import family onto `ExprArena`.
    Because `cow` is a compile-time closure constant, RPython flowspace strips
    every opposite-mode branch before annotation, producing identical monomorphic
    C code for both modes without hand-duplicating ~1,350 lines."""
    suffix = "_cow" if cow else ""

    @always_inline
    def _p_get(self, e, gen):
        if cow:
            cow_p = self._cow_p
            assert cow_p is not None
            return cow_p.get(e, gen, self._arena_gen)
        c = e._cache
        if (c >> 32) == gen:
            return c & _TABLE_SLOT_MASK
        return 0

    @always_inline
    def _p_put(self, e, gen, h):
        if cow:
            cow_p = self._cow_p
            assert cow_p is not None
            cow_p.put(e, gen, self._arena_gen, h)
        elif gen > 0:
            e._cache = (gen << 32) | h

    @always_inline
    def _fvar_get_fast(self, e, dgen):
        if dgen <= 0 or (e._packed & _SHARED_BIT) == 0:
            return 0
        if cow:
            cow_t = self._cow_t
            assert cow_t is not None
            floor = self._fvar_base_gen
            return cow_t.get(e, dgen, floor if floor > 0 else dgen)
        c = e._cache
        if (c >> 32) == dgen:
            return c & _TABLE_SLOT_MASK
        return 0

    @always_inline
    def _fvar_get_full(self, e, depth, dgen):
        if dgen <= 0 or (e._packed & _SHARED_BIT) == 0:
            return 0
        if cow:
            cow_t = self._cow_t
            assert cow_t is not None
            floor = self._fvar_base_gen
            return cow_t.get(e, dgen, floor if floor > 0 else dgen)
        c = e._cache
        if (c >> 32) == dgen:
            return c & _TABLE_SLOT_MASK
        if self._fvar_multi is not None:
            return self._fvar_multi_get(e, depth)
        return 0

    @always_inline
    def _fvar_put(self, e, depth, dgen, h):
        if dgen > 0 and (e._packed & _SHARED_BIT) != 0:
            if cow:
                cow_t = self._cow_t
                assert cow_t is not None
                floor = self._fvar_base_gen
                cow_t.put(e, dgen, floor if floor > 0 else dgen, h)
            elif self._fvar_gens_len == 0:
                e._cache = (dgen << 32) | h
            else:
                ec = e._cache >> 32
                if self._fvar_base_gen > 0 and ec >= self._fvar_base_gen and ec != dgen:
                    self._fvar_cache_put(e, depth, dgen, h)
                else:
                    e._cache = (dgen << 32) | h

    @always_inline
    def _cs_get_fast(self, e, dgen):
        if dgen <= 0 or (e._packed & _SHARED_BIT) == 0:
            return 0
        if cow:
            cow_t = self._cow_t
            assert cow_t is not None
            fb = self._fvar_base_gen
            floor = fb if fb > 0 else self._cs_base_gen
            return cow_t.get(e, dgen, floor if floor > 0 else dgen)
        c = e._cache
        if (c >> 32) == dgen:
            return c & _TABLE_SLOT_MASK
        return 0

    @always_inline
    def _cs_get_full(self, e, depth, dgen):
        if dgen <= 0 or (e._packed & _SHARED_BIT) == 0:
            return 0
        if cow:
            cow_t = self._cow_t
            assert cow_t is not None
            fb = self._fvar_base_gen
            floor = fb if fb > 0 else self._cs_base_gen
            return cow_t.get(e, dgen, floor if floor > 0 else dgen)
        c = e._cache
        if (c >> 32) == dgen:
            return c & _TABLE_SLOT_MASK
        if self._cs_multi is not None:
            return self._cs_multi_get(e, depth)
        return 0

    @always_inline
    def _cs_put(self, e, depth, dgen, h):
        if dgen > 0 and (e._packed & _SHARED_BIT) != 0:
            if cow:
                cow_t = self._cow_t
                assert cow_t is not None
                fb = self._fvar_base_gen
                floor = fb if fb > 0 else self._cs_base_gen
                cow_t.put(e, dgen, floor if floor > 0 else dgen, h)
            elif self._cs_gens_len == 0:
                e._cache = (dgen << 32) | h
            else:
                ec = e._cache >> 32
                if self._cs_base_gen > 0 and ec >= self._cs_base_gen and ec != dgen:
                    self._cs_cache_put(e, depth, dgen, h)
                else:
                    e._cache = (dgen << 32) | h

    def _leaf_miss(self, e):
        gen = self._arena_gen
        if cow:
            cow_p = self._cow_p
            assert cow_p is not None
            h = cow_p.get(e, gen, gen)
            if h != 0:
                return h
        cls = e.__class__
        if cls is FVar:
            assert isinstance(e, FVar)
            uid_key = e._uid
            h = self._fvar_uid.get(uid_key, 0)
            if h == 0:
                h = self._new_leaf(e)
                self._fvar_uid.set(uid_key, h)
            _p_put(self, e, gen, h)
            return h
        orig = e
        if cls is Const:
            assert isinstance(e, Const)
            e = _canonical_const(e)
        elif cls is Sort:
            assert isinstance(e, Sort)
            e = _canonical_sort(e)
        if e is not orig:
            h = _p_get(self, e, gen)
            if h != 0:
                _p_put(self, orig, gen, h)
                return h
        h31 = e.hash() & 0x7FFFFFFF
        key = h31 if h31 != 0 else 1
        head = self._content_head.get(key, 0)
        cur = head
        while cur != 0:
            j = leaf_index(cur)
            if syntactic_eq(self.leaves[j], e):
                _p_put(self, orig, gen, cur)
                if e is not orig:
                    _p_put(self, e, gen, cur)
                return cur
            cur = _s32(self.leaf_next[j])
        h = self._new_leaf(e)
        self.leaf_next[leaf_index(h)] = _u32(head)
        self._content_head.set(key, h)
        _p_put(self, orig, gen, h)
        if e is not orig:
            _p_put(self, e, gen, h)
        return h
    if cow:
        _leaf_miss = dont_inline(_leaf_miss)

    @dont_inline
    def _import_const_levels_many(self, e, lvls, nlvls, params, clevels, np):
        assert isinstance(e, Const)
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
        assert isinstance(e, Const)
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
        elif nlvls == 3:
            l0 = lvls[0]
            l1 = lvls[1]
            l2 = lvls[2]
            nl0 = _subst_lvl_inline(l0, params, clevels, np)
            nl1 = _subst_lvl_inline(l1, params, clevels, np)
            nl2 = _subst_lvl_inline(l2, params, clevels, np)
            if nl0 is not l0 or nl1 is not l1 or nl2 is not l2:
                h = self._const_leaf3(e.name, nl0, nl1, nl2)
        elif nlvls >= 4:
            h = _import_const_levels_many(self, e, lvls, nlvls, params, clevels, np)
        if h == 0:
            h = _p_get(self, e, self._arena_gen)
            if h == 0:
                h = _leaf_miss(self, e)
        _p_put(self, e, lgen, h)
        return h

    @dont_inline
    def _import_sort_levels(self, e, params, clevels, lgen):
        assert isinstance(e, Sort)
        leaf_e = e
        lvl = e.level
        if lvl.has_param:
            nl = _subst_lvl_inline(lvl, params, clevels, len(params))
            if nl is not lvl:
                leaf_e = nl.sort()
        h = _p_get(self, leaf_e, self._arena_gen)
        if h == 0:
            h = _leaf_miss(self, leaf_e)
        _p_put(self, e, lgen, h)
        return h

    @dont_inline
    def _import_closed_miss(self, ch, sgen, nr, save_top):
        """Cold miss path for a closed child (handles `BVar` and `Const`)."""
        ccls = ch.__class__
        if not cow and ccls is BVar:
            return self._bvar_leaf_fast(ch)
        if ccls is Const:
            return _leaf_miss(self, ch)
        if save_top >= 0:
            self._import_spine_len = save_top
        return _import_rec(self, ch, sgen, nr)

    @dont_inline
    def _import_lp_miss(self, ch, params, clevels, lgen, nr, save_top):
        """Cold miss path for a closed child with `has_level_param()`."""
        if ch.__class__ is Const:
            return _import_const_levels(self, ch, params, clevels, lgen)
        if save_top >= 0:
            self._import_spine_len = save_top
        return _import_with_levels(self, ch, params, clevels, lgen, nr)

    @dont_inline
    def _import_cs_lp_miss(self, ch, lgen, nr, save_top):
        """Cold miss path for a level-polymorphic closed child inside
        `_import_const_subst_*`, keeping `self._cs_params`/`_cs_clevels`
        loads and assertions out of the hot spine loops."""
        params = self._cs_params
        clevels = self._cs_clevels
        assert params is not None and clevels is not None
        if ch.__class__ is Const:
            return _import_const_levels(self, ch, params, clevels, lgen)
        if save_top >= 0:
            self._import_spine_len = save_top
        return _import_with_levels(self, ch, params, clevels, lgen, nr)

    @always_inline
    def _import_closed_child(self, ch, sgen, nr, save_top):
        """Fast inline cache-hit for a closed child (may be a `BVar`)."""
        if cow and ch.__class__ is BVar:
            return self._bvar_leaf_fast(ch)
        h = _p_get(self, ch, sgen)
        if h != 0:
            return h
        return _import_closed_miss(self, ch, sgen, nr, save_top)

    @always_inline
    def _import_lp_child(self, ch, params, clevels, lgen, nr, save_top):
        """Fast inline cache-hit for a closed child with `has_level_param()`."""
        h = _p_get(self, ch, lgen)
        if h != 0:
            return h
        return _import_lp_miss(self, ch, params, clevels, lgen, nr, save_top)

    @always_inline
    def _import_bvar_cs(self, e, buf, cs_base, cs_m, depth):
        assert isinstance(e, BVar)
        rel = e.id - depth
        if rel < cs_m:
            sub = _s32(buf[cs_base + rel])
            if depth > 0 and self.loose_bvar_range(sub) > 0:
                return self.shift(sub, depth, 0)
            return sub
        return self.bvar(e.id - cs_m)

    @dont_inline
    def _import_let_rec(self, e, gen, nr):
        assert isinstance(e, Let)
        h = self.let(
            e.name,
            _import_rec(self, e.type, gen, nr),
            _import_rec(self, e.value, gen, nr),
            _import_rec(self, e.body, gen, nr),
        )
        _p_put(self, e, gen, h)
        if self.record_nodes:
            self.set_node(h, e)
        return h

    def _import_rec(self, e, gen, rdepth):
        if cow and e.__class__ is BVar:
            return self._bvar_leaf_fast(e)
        h = _p_get(self, e, gen)
        if h != 0:
            return h
        cls = e.__class__
        if not cow and cls is BVar:
            return self._bvar_leaf_fast(e)
        if cls is Const:
            return _leaf_miss(self, e)
        if (rdepth & 31) == 31:
            _check_stack_arena("import_expr")
        nr = rdepth + 1
        if cls is App:
            assert isinstance(e, App)
            fn = e.fn
            if cow and fn.__class__ is BVar:
                fn_h = self._bvar_leaf_fast(fn)
            else:
                fn_h = _p_get(self, fn, gen)
                if fn_h == 0 and not isinstance(fn, App):
                    fn_h = (
                        _leaf_miss(self, fn)
                        if fn.__class__ is Const
                        else _import_rec(self, fn, gen, nr)
                    )
            if fn_h != 0:
                arg_h = _import_closed_child(self, e.arg, gen, nr, -1)
                head = self.cons_app(fn_h, arg_h)
                _p_put(self, e, gen, head)
                if self.record_nodes:
                    self.set_node(head, e)
                return head
            assert isinstance(fn, App)
            spine = self._import_spine
            mark = self._import_spine_len
            top = mark
            assert top >= 0
            if top + 1 < len(spine):
                spine[top] = e
                spine[top + 1] = fn
            else:
                self._grow_import_spine(top, e)
                spine[top + 1] = fn
            top += 2
            cur = fn.fn
            head = 0
            while True:
                if not isinstance(cur, App):
                    head = _import_closed_child(self, cur, gen, nr, top)
                    break
                head = _p_get(self, cur, gen)
                if head != 0:
                    break
                assert top >= 0
                if top < len(spine):
                    spine[top] = cur
                else:
                    self._grow_import_spine(top, cur)
                top += 1
                cur = cur.fn
            while top > mark:
                top -= 1
                assert top >= 0
                app = spine[top]
                spine[top] = None
                arg_h = _import_closed_child(self, app.arg, gen, nr, top)
                head = self.cons_app(head, arg_h)
                _p_put(self, app, gen, head)
                if self.record_nodes:
                    self.set_node(head, app)
            self._import_spine_len = mark
            return head
        if cls is Lambda or cls is ForAll:
            assert isinstance(e, Lambda) or isinstance(e, ForAll)
            btype = e.type
            if cow and btype.__class__ is BVar:
                type_h = self._bvar_leaf_fast(btype)
            else:
                type_h = _p_get(self, btype, gen)
                if type_h == 0:
                    type_h = _import_rec(self, btype, gen, nr)
            ebody = e.body
            if cow and ebody.__class__ is BVar:
                body_h = self._bvar_leaf_fast(ebody)
            else:
                body_h = _p_get(self, ebody, gen)
                if body_h == 0:
                    body_h = _import_rec(self, ebody, gen, nr)
            if cls is Lambda:
                h = self.lam(e, type_h, body_h)
            else:
                h = self.forall(e, type_h, body_h)
        elif cls is Proj:
            assert isinstance(e, Proj)
            h = self.proj(
                e.struct_name, e.field_index, _import_rec(self, e.struct_expr, gen, nr),
            )
        elif cls is Let:
            return _import_let_rec(self, e, gen, nr)
        else:
            return _leaf_miss(self, e)
        _p_put(self, e, gen, h)
        if self.record_nodes:
            self.set_node(h, e)
        return h

    @dont_inline
    def _import_let_fvars(self, e, fvars, nf, depth, dgen, nr):
        assert isinstance(e, Let)
        sgen = self._arena_gen
        et = e.type
        if et.loose_bvar_range() <= depth:
            th = _import_closed_child(self, et, sgen, nr, -1)
        else:
            th = _import_fvars_rec(self, et, fvars, nf, depth, dgen, nr)
        ev = e.value
        if ev.loose_bvar_range() <= depth:
            vh = _import_closed_child(self, ev, sgen, nr, -1)
        else:
            vh = _import_fvars_rec(self, ev, fvars, nf, depth, dgen, nr)
        eb = e.body
        ndepth = depth + 1
        if eb.loose_bvar_range() <= ndepth:
            bh = _import_closed_child(self, eb, sgen, nr, -1)
        else:
            ndgen = self._fvar_gen_for_depth(ndepth)
            if cow and self._fvar_base_gen == 0 and ndgen > 0:
                self._fvar_base_gen = ndgen
            bh = _import_fvars_rec(self, eb, fvars, nf, ndepth, ndgen, nr)
        h = self.let(e.name, th, vh, bh)
        _fvar_put(self, e, depth, dgen, h)
        return h

    def _import_fvars_rec(self, e, fvars, nf, depth, dgen, rdepth):
        sgen = self._arena_gen
        if e.loose_bvar_range() <= depth:
            return _import_closed_child(self, e, sgen, rdepth, -1)
        if cow and e.__class__ is BVar:
            assert isinstance(e, BVar)
            rel = e.id - depth
            return fvars[nf - 1 - rel] if rel < nf else self.bvar(e.id - nf)
        if dgen > 0 and (e._packed & _SHARED_BIT) != 0:
            if not cow:
                c = e._cache
                if (c >> 32) == dgen:
                    return c & _TABLE_SLOT_MASK
                if self._fvar_multi is not None:
                    h = self._fvar_multi_get(e, depth)
                    if h != 0:
                        return h
            else:
                cow_t = self._cow_t
                assert cow_t is not None
                floor = self._fvar_base_gen
                h = cow_t.get(e, dgen, floor if floor > 0 else dgen)
                if h != 0:
                    return h
        if (rdepth & 31) == 31:
            _check_stack_arena("import_expr")
        cls = e.__class__
        nr = rdepth + 1
        if not cow and cls is BVar:
            assert isinstance(e, BVar)
            rel = e.id - depth
            return fvars[nf - 1 - rel] if rel < nf else self.bvar(e.id - nf)
        if cls is App:
            assert isinstance(e, App)
            fn = e.fn
            fn_h = 0
            if fn.loose_bvar_range() <= depth:
                fn_h = _import_closed_child(self, fn, sgen, nr, -1)
            elif cow and fn.__class__ is BVar:
                assert isinstance(fn, BVar)
                rel = fn.id - depth
                fn_h = fvars[nf - 1 - rel] if rel < nf else self.bvar(fn.id - nf)
            else:
                fn_h = _fvar_get_full(self, fn, depth, dgen)
                if fn_h == 0 and not isinstance(fn, App):
                    if not cow and fn.__class__ is BVar:
                        assert isinstance(fn, BVar)
                        rel = fn.id - depth
                        fn_h = fvars[nf - 1 - rel] if rel < nf else self.bvar(fn.id - nf)
                    else:
                        fn_h = _import_fvars_rec(self, fn, fvars, nf, depth, dgen, nr)
            if fn_h != 0:
                arg = e.arg
                if arg.loose_bvar_range() <= depth:
                    arg_h = _import_closed_child(self, arg, sgen, nr, -1)
                elif arg.__class__ is BVar:
                    assert isinstance(arg, BVar)
                    rel = arg.id - depth
                    arg_h = fvars[nf - 1 - rel] if rel < nf else self.bvar(arg.id - nf)
                else:
                    arg_h = _fvar_get_fast(self, arg, dgen)
                    if arg_h == 0:
                        arg_h = _import_fvars_rec(self, arg, fvars, nf, depth, dgen, nr)
                head = self.cons_app(fn_h, arg_h)
                _fvar_put(self, e, depth, dgen, head)
                return head
            assert isinstance(fn, App)
            spine = self._import_spine
            mark = self._import_spine_len
            top = mark
            assert top >= 0
            if top + 1 < len(spine):
                spine[top] = e
                spine[top + 1] = fn
            else:
                self._grow_import_spine(top, e)
                spine[top + 1] = fn
            top += 2
            cur = fn.fn
            head = 0
            while True:
                if cur.loose_bvar_range() <= depth:
                    head = _import_closed_child(self, cur, sgen, nr, top)
                    break
                if cow and cur.__class__ is BVar:
                    assert isinstance(cur, BVar)
                    rel = cur.id - depth
                    head = fvars[nf - 1 - rel] if rel < nf else self.bvar(cur.id - nf)
                    break
                head = _fvar_get_full(self, cur, depth, dgen)
                if head != 0:
                    break
                if not isinstance(cur, App):
                    if not cow and cur.__class__ is BVar:
                        assert isinstance(cur, BVar)
                        rel = cur.id - depth
                        head = fvars[nf - 1 - rel] if rel < nf else self.bvar(cur.id - nf)
                    else:
                        self._import_spine_len = top
                        head = _import_fvars_rec(self, cur, fvars, nf, depth, dgen, nr)
                    break
                assert top >= 0
                if top < len(spine):
                    spine[top] = cur
                else:
                    self._grow_import_spine(top, cur)
                top += 1
                cur = cur.fn
            while top > mark:
                top -= 1
                assert top >= 0
                app = spine[top]
                spine[top] = None
                arg = app.arg
                if arg.loose_bvar_range() <= depth:
                    arg_h = _import_closed_child(self, arg, sgen, nr, top)
                elif arg.__class__ is BVar:
                    assert isinstance(arg, BVar)
                    rel = arg.id - depth
                    arg_h = fvars[nf - 1 - rel] if rel < nf else self.bvar(arg.id - nf)
                else:
                    arg_h = _fvar_get_fast(self, arg, dgen)
                    if arg_h == 0:
                        self._import_spine_len = top
                        arg_h = _import_fvars_rec(self, arg, fvars, nf, depth, dgen, nr)
                head = self.cons_app(head, arg_h)
                _fvar_put(self, app, depth, dgen, head)
            self._import_spine_len = mark
            return head
        if cls is Lambda or cls is ForAll:
            assert isinstance(e, Lambda) or isinstance(e, ForAll)
            btype = e.type
            if btype.loose_bvar_range() <= depth:
                type_h = _import_closed_child(self, btype, sgen, nr, -1)
            else:
                type_h = _import_fvars_rec(self, btype, fvars, nf, depth, dgen, nr)
            ebody = e.body
            ndepth = depth + 1
            if ebody.loose_bvar_range() <= ndepth:
                body_h = _import_closed_child(self, ebody, sgen, nr, -1)
            else:
                ndgen = self._fvar_gen_for_depth(ndepth)
                if cow and self._fvar_base_gen == 0 and ndgen > 0:
                    self._fvar_base_gen = ndgen
                body_h = _import_fvars_rec(self, ebody, fvars, nf, ndepth, ndgen, nr)
            if cls is Lambda:
                h = self.lam(e, type_h, body_h)
            else:
                h = self.forall(e, type_h, body_h)
        elif cls is Proj:
            assert isinstance(e, Proj)
            h = self.proj(
                e.struct_name, e.field_index,
                _import_fvars_rec(self, e.struct_expr, fvars, nf, depth, dgen, nr),
            )
        elif cls is Let:
            return _import_let_fvars(self, e, fvars, nf, depth, dgen, nr)
        else:
            return _leaf_miss(self, e)
        _fvar_put(self, e, depth, dgen, h)
        return h

    @dont_inline
    def _import_let_levels(self, e, params, clevels, lgen, nr):
        assert isinstance(e, Let)
        h = self.let(
            e.name,
            _import_with_levels(self, e.type, params, clevels, lgen, nr),
            _import_with_levels(self, e.value, params, clevels, lgen, nr),
            _import_with_levels(self, e.body, params, clevels, lgen, nr),
        )
        _p_put(self, e, lgen, h)
        return h

    def _import_with_levels(self, e, params, clevels, lgen, rdepth):
        sgen = self._arena_gen
        if not e.has_level_param():
            h = _p_get(self, e, sgen)
            if h != 0:
                return h
            if e.__class__ is Const:
                return _leaf_miss(self, e)
            return _import_rec(self, e, sgen, rdepth)
        h = _p_get(self, e, lgen)
        if h != 0:
            return h
        cls = e.__class__
        if cls is Const:
            return _import_const_levels(self, e, params, clevels, lgen)
        if cls is Sort:
            return _import_sort_levels(self, e, params, clevels, lgen)
        if (rdepth & 31) == 31:
            _check_stack_arena("import_expr")
        nr = rdepth + 1
        if cls is App:
            assert isinstance(e, App)
            fn = e.fn
            fn_h = 0
            if fn.has_level_param():
                fn_h = _p_get(self, fn, lgen)
                if fn_h == 0 and not isinstance(fn, App):
                    fn_h = (
                        _import_const_levels(self, fn, params, clevels, lgen)
                        if fn.__class__ is Const
                        else _import_with_levels(self, fn, params, clevels, lgen, nr)
                    )
            else:
                fn_h = _import_closed_child(self, fn, sgen, nr, -1)
            if fn_h != 0:
                arg = e.arg
                if arg.has_level_param():
                    arg_h = _import_lp_child(self, arg, params, clevels, lgen, nr, -1)
                else:
                    arg_h = _import_closed_child(self, arg, sgen, nr, -1)
                head = self.cons_app(fn_h, arg_h)
                _p_put(self, e, lgen, head)
                return head
            assert isinstance(fn, App)
            spine = self._import_spine
            mark = self._import_spine_len
            top = mark
            assert top >= 0
            if top + 1 < len(spine):
                spine[top] = e
                spine[top + 1] = fn
            else:
                self._grow_import_spine(top, e)
                spine[top + 1] = fn
            top += 2
            cur = fn.fn
            head = 0
            while True:
                if not cur.has_level_param():
                    head = _import_closed_child(self, cur, sgen, nr, top)
                    break
                if not isinstance(cur, App):
                    head = _import_lp_child(self, cur, params, clevels, lgen, nr, top)
                    break
                head = _p_get(self, cur, lgen)
                if head != 0:
                    break
                assert top >= 0
                if top < len(spine):
                    spine[top] = cur
                else:
                    self._grow_import_spine(top, cur)
                top += 1
                cur = cur.fn
            while top > mark:
                top -= 1
                assert top >= 0
                app = spine[top]
                spine[top] = None
                arg = app.arg
                if arg.has_level_param():
                    arg_h = _import_lp_child(self, arg, params, clevels, lgen, nr, top)
                else:
                    arg_h = _import_closed_child(self, arg, sgen, nr, top)
                head = self.cons_app(head, arg_h)
                _p_put(self, app, lgen, head)
            self._import_spine_len = mark
            return head
        if cls is Lambda or cls is ForAll:
            assert isinstance(e, Lambda) or isinstance(e, ForAll)
            btype = e.type
            if btype.has_level_param():
                type_h = _p_get(self, btype, lgen)
                if type_h == 0:
                    type_h = _import_with_levels(self, btype, params, clevels, lgen, nr)
            else:
                type_h = _p_get(self, btype, sgen)
                if type_h == 0:
                    type_h = _import_rec(self, btype, sgen, nr)
            ebody = e.body
            if ebody.has_level_param():
                body_h = _p_get(self, ebody, lgen)
                if body_h == 0:
                    body_h = _import_with_levels(self, ebody, params, clevels, lgen, nr)
            else:
                body_h = _p_get(self, ebody, sgen)
                if body_h == 0:
                    body_h = _import_rec(self, ebody, sgen, nr)
            if cls is Lambda:
                h = self.lam(e, type_h, body_h)
            else:
                h = self.forall(e, type_h, body_h)
        elif cls is Proj:
            assert isinstance(e, Proj)
            h = self.proj(
                e.struct_name, e.field_index,
                _import_with_levels(self, e.struct_expr, params, clevels, lgen, nr),
            )
        elif cls is Let:
            return _import_let_levels(self, e, params, clevels, lgen, nr)
        else:
            h = _leaf_miss(self, e)
        _p_put(self, e, lgen, h)
        return h

    @always_inline
    def _import_cs_closed(self, ch, sgen, has_lp, lgen, nr, save_top):
        """Fast inline cache-hit for a child with `loose_bvar_range <= depth`
        inside `_import_const_subst_rec` / `_import_let_cs`."""
        if has_lp and ch.has_level_param():
            h = _p_get(self, ch, lgen)
            if h != 0:
                return h
            return _import_cs_lp_miss(self, ch, lgen, nr, save_top)
        return _import_closed_child(self, ch, sgen, nr, save_top)

    @dont_inline
    def _import_let_cs(self, e, depth, dgen, nr):
        assert isinstance(e, Let)
        sgen = self._arena_gen
        has_lp = self._cs_has_lp
        lgen = self._cs_lgen
        et = e.type
        if et.loose_bvar_range() <= depth:
            th = _import_cs_closed(self, et, sgen, has_lp, lgen, nr, -1)
        else:
            th = _import_const_subst_rec(self, et, depth, dgen, nr)
        ev = e.value
        if ev.loose_bvar_range() <= depth:
            vh = _import_cs_closed(self, ev, sgen, has_lp, lgen, nr, -1)
        else:
            vh = _import_const_subst_rec(self, ev, depth, dgen, nr)
        eb = e.body
        ndepth = depth + 1
        if eb.loose_bvar_range() <= ndepth:
            bh = _import_cs_closed(self, eb, sgen, has_lp, lgen, nr, -1)
        else:
            ndgen = self._cs_gen_for_depth(ndepth)
            bh = _import_const_subst_rec(self, eb, ndepth, ndgen, nr)
        h = self.let(e.name, th, vh, bh)
        _cs_put(self, e, depth, dgen, h)
        return h

    def _import_const_subst_rec(self, e, depth, dgen, rdepth):
        sgen = self._arena_gen
        has_lp = self._cs_has_lp
        lgen = self._cs_lgen
        if e.loose_bvar_range() <= depth:
            return _import_cs_closed(self, e, sgen, has_lp, lgen, rdepth, -1)
        buf = self._spine_buf
        cs_base = self._cs_base
        cs_m = self._cs_m
        if cow and e.__class__ is BVar:
            return _import_bvar_cs(self, e, buf, cs_base, cs_m, depth)
        if dgen > 0 and (e._packed & _SHARED_BIT) != 0:
            if not cow:
                c = e._cache
                if (c >> 32) == dgen:
                    return c & _TABLE_SLOT_MASK
                if self._cs_multi is not None:
                    h = self._cs_multi_get(e, depth)
                    if h != 0:
                        return h
            else:
                cow_t = self._cow_t
                assert cow_t is not None
                fb = self._fvar_base_gen
                floor = fb if fb > 0 else self._cs_base_gen
                h = cow_t.get(e, dgen, floor if floor > 0 else dgen)
                if h != 0:
                    return h
        if (rdepth & 31) == 31:
            _check_stack_arena("import_expr")
        cls = e.__class__
        nr = rdepth + 1
        if not cow and cls is BVar:
            return _import_bvar_cs(self, e, buf, cs_base, cs_m, depth)
        if cls is App:
            assert isinstance(e, App)
            fn = e.fn
            fn_h = 0
            if fn.loose_bvar_range() <= depth:
                fn_h = _import_cs_closed(self, fn, sgen, has_lp, lgen, nr, -1)
            elif cow and fn.__class__ is BVar:
                fn_h = _import_bvar_cs(self, fn, buf, cs_base, cs_m, depth)
            else:
                fn_h = _cs_get_full(self, fn, depth, dgen)
                if fn_h == 0 and not isinstance(fn, App):
                    if not cow and fn.__class__ is BVar:
                        fn_h = _import_bvar_cs(self, fn, buf, cs_base, cs_m, depth)
                    else:
                        fn_h = _import_const_subst_rec(self, fn, depth, dgen, nr)
            if fn_h != 0:
                arg = e.arg
                if arg.loose_bvar_range() <= depth:
                    arg_h = _import_cs_closed(self, arg, sgen, has_lp, lgen, nr, -1)
                elif arg.__class__ is BVar:
                    arg_h = _import_bvar_cs(self, arg, buf, cs_base, cs_m, depth)
                else:
                    arg_h = _cs_get_fast(self, arg, dgen)
                    if arg_h == 0:
                        arg_h = _import_const_subst_rec(self, arg, depth, dgen, nr)
                head = self.cons_app(fn_h, arg_h)
                _cs_put(self, e, depth, dgen, head)
                return head
            assert isinstance(fn, App)
            spine = self._import_spine
            mark = self._import_spine_len
            top = mark
            assert top >= 0
            if top + 1 < len(spine):
                spine[top] = e
                spine[top + 1] = fn
            else:
                self._grow_import_spine(top, e)
                spine[top + 1] = fn
            top += 2
            cur = fn.fn
            head = 0
            while True:
                if cur.loose_bvar_range() <= depth:
                    head = _import_cs_closed(self, cur, sgen, has_lp, lgen, nr, top)
                    break
                if cow and cur.__class__ is BVar:
                    head = _import_bvar_cs(self, cur, buf, cs_base, cs_m, depth)
                    break
                head = _cs_get_full(self, cur, depth, dgen)
                if head != 0:
                    break
                if not isinstance(cur, App):
                    if not cow and cur.__class__ is BVar:
                        head = _import_bvar_cs(self, cur, buf, cs_base, cs_m, depth)
                    else:
                        self._import_spine_len = top
                        head = _import_const_subst_rec(self, cur, depth, dgen, nr)
                    break
                assert top >= 0
                if top < len(spine):
                    spine[top] = cur
                else:
                    self._grow_import_spine(top, cur)
                top += 1
                cur = cur.fn
            while top > mark:
                top -= 1
                assert top >= 0
                app = spine[top]
                spine[top] = None
                arg = app.arg
                if arg.loose_bvar_range() <= depth:
                    arg_h = _import_cs_closed(self, arg, sgen, has_lp, lgen, nr, top)
                elif arg.__class__ is BVar:
                    arg_h = _import_bvar_cs(self, arg, buf, cs_base, cs_m, depth)
                else:
                    arg_h = _cs_get_fast(self, arg, dgen)
                    if arg_h == 0:
                        self._import_spine_len = top
                        arg_h = _import_const_subst_rec(self, arg, depth, dgen, nr)
                head = self.cons_app(head, arg_h)
                _cs_put(self, app, depth, dgen, head)
            self._import_spine_len = mark
            return head
        if cls is Lambda or cls is ForAll:
            assert isinstance(e, Lambda) or isinstance(e, ForAll)
            btype = e.type
            if btype.loose_bvar_range() <= depth:
                type_h = _import_cs_closed(self, btype, sgen, has_lp, lgen, nr, -1)
            else:
                type_h = _import_const_subst_rec(self, btype, depth, dgen, nr)
            ebody = e.body
            ndepth = depth + 1
            if ebody.loose_bvar_range() <= ndepth:
                body_h = _import_cs_closed(self, ebody, sgen, has_lp, lgen, nr, -1)
            else:
                ndgen = self._cs_gen_for_depth(ndepth)
                body_h = _import_const_subst_rec(self, ebody, ndepth, ndgen, nr)
            if cls is Lambda:
                h = self.lam(e, type_h, body_h)
            else:
                h = self.forall(e, type_h, body_h)
        elif cls is Proj:
            assert isinstance(e, Proj)
            h = self.proj(
                e.struct_name, e.field_index,
                _import_const_subst_rec(self, e.struct_expr, depth, dgen, nr),
            )
        elif cls is Let:
            return _import_let_cs(self, e, depth, dgen, nr)
        else:
            return _leaf_miss(self, e)
        _cs_put(self, e, depth, dgen, h)
        return h

    _import_const_levels_many.__name__ = "_import_const_levels_many" + suffix
    _import_closed_miss.__name__ = "_import_closed_miss" + suffix
    _import_lp_miss.__name__ = "_import_lp_miss" + suffix
    _import_cs_lp_miss.__name__ = "_import_cs_lp_miss" + suffix

    methods = [
        ("_leaf_for_cow" if cow else "_leaf_for_miss", _leaf_miss),
        ("_import_const_levels" + suffix, _import_const_levels),
        ("_import_sort_levels" + suffix, _import_sort_levels),
        ("_import_let_rec" + suffix, _import_let_rec),
        ("_import_rec" + suffix, _import_rec),
        ("_import_let_fvars" + suffix, _import_let_fvars),
        ("_import_fvars_rec" + suffix, _import_fvars_rec),
        ("_import_let_levels" + suffix, _import_let_levels),
        ("_import_with_levels" + suffix, _import_with_levels),
        ("_import_let_cs" + suffix, _import_let_cs),
        ("_import_const_subst_rec" + suffix, _import_const_subst_rec),
    ]
    for name, fn in methods:
        fn.__name__ = name
        setattr(arena_cls, name, fn)
