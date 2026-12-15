"""
Direct `FlatDAG` -> `ExprArena` import and generation-cache mixin.
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    specialize,
    try_inline,
)
from rpython.rlib.rarithmetic import intmask

from rpylean._kernel._ll import (
    _ANON_BINDER,
    _LGEN_MASK,
    _LGEN_SIZE,
    _alloc_u32_uninit,
    _alloc_words,
    _grow_u32_uninit,
    _next_cache_gen,
    _s32,
    _subst_lvl_inline,
    _u32,
    _zero_words,
)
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
from rpylean.exceptions import IncorrectLevelCount
from rpylean.objects import (
    Const,
    LevelParam,
    Name,
)

_DAG_P_BITS = 14
_DAG_P_SETS = 1 << _DAG_P_BITS
_DAG_P_WORDS = _DAG_P_SETS << 2
_DAG_P_BASE_MASK = (_DAG_P_SETS - 1) << 2
_DAG_P_SHIFT = 30 - _DAG_P_BITS

_DAG_T_BITS = 13
_DAG_T_SETS = 1 << _DAG_T_BITS
_DAG_T_WORDS = _DAG_T_SETS << 2
_DAG_T_BASE_MASK = (_DAG_T_SETS - 1) << 2
_DAG_T_SHIFT = 30 - _DAG_T_BITS


@specialize.call_location()
def _clear_fixed_list(lst, size):
    i = 0
    while i < size:
        lst[i] = None
        i += 1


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


@always_inline
def _import_dag_closed_child(
    self, dag, nodes, nid, nhdr, sgen, save_spine, save_top,
):
    """Fast inline dispatch for a closed monomorphic `FlatDAG` child."""
    if (nhdr & DAG_TAG_MASK) == DAG_BVAR:
        return self.bvar(_s32(nodes[nid * 3 + 1]))
    h = self._dag_p_get(nid, sgen) if (nhdr & DAG_SHARED_BIT) != 0 else 0
    if h != 0:
        return h
    if save_spine:
        self._dag_spine_len = save_top
    if (nhdr & DAG_TAG_MASK) != DAG_APP:
        return self._import_dag_non_app(dag, nid, nhdr, sgen)
    return self._import_dag_app(dag, nid, nhdr, sgen)


@always_inline
def _import_dag_lvl_child(
    self, dag, nid, nhdr, params, clevels, lgen, save_spine, save_top,
):
    """Fast inline dispatch for a level-polymorphic `FlatDAG` child."""
    h = self._dag_p_get(nid, lgen) if (nhdr & DAG_SHARED_BIT) != 0 else 0
    if h != 0:
        return h
    if save_spine:
        self._dag_spine_len = save_top
    if (nhdr & DAG_TAG_MASK) != DAG_APP:
        return self._import_dag_with_levels_non_app(
            dag, nid, nhdr, params, clevels, lgen,
        )
    return self._import_dag_with_levels_app(dag, nid, nhdr, params, clevels, lgen)


class _ImportDagMixin(object):
    """Direct `FlatDAG` import, level-instantiation, generation caches, and
    fused substitution methods for `ExprArena`."""

    # ---- depth & level generation caches ----------------------------------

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

    def _clear_lgen_caches(self):
        if self._lgen1_dirty:
            _clear_fixed_list(self._lgen1_p, _LGEN_SIZE)
            _clear_fixed_list(self._lgen1_l, _LGEN_SIZE)
            self._lgen1_dirty = False
        if self._lgen2_dirty:
            _clear_fixed_list(self._lgen2_p0, _LGEN_SIZE)
            _clear_fixed_list(self._lgen2_p1, _LGEN_SIZE)
            _clear_fixed_list(self._lgen2_l0, _LGEN_SIZE)
            _clear_fixed_list(self._lgen2_l1, _LGEN_SIZE)
            self._lgen2_dirty = False
        if self._lgenN_dirty:
            _clear_fixed_list(self._lgenN_p, _LGEN_SIZE)
            _clear_fixed_list(self._lgenN_l, _LGEN_SIZE)
            self._lgenN_dirty = False

    def _clear_cs_state(self):
        n = self._cs_gens_len
        if n > 0:
            self._clear_depth_gens(self._cs_gens, n)
            self._cs_gens_len = 0
        if self._cs_params is not None:
            self._cs_params = None
            self._cs_clevels = None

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

    # ---- FlatDAG direct import --------------------------------------------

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
        base = (intmask(eidx * 2654435761) >> _DAG_P_SHIFT) & _DAG_P_BASE_MASK
        p = self._dag_p
        if p[base] == key:
            return p[base + 1]
        if p[base + 2] == key:
            return p[base + 3]
        return 0

    @always_inline
    def _dag_p_put(self, eidx, gen, h):
        key = (gen << 32) | eidx
        base = (intmask(eidx * 2654435761) >> _DAG_P_SHIFT) & _DAG_P_BASE_MASK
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
        base = (
            intmask((eidx + (dgen << 13)) * 2654435761) >> _DAG_T_SHIFT
        ) & _DAG_T_BASE_MASK
        t = self._dag_t
        if t[base] == key:
            return t[base + 1]
        if t[base + 2] == key:
            return t[base + 3]
        return 0

    @always_inline
    def _dag_t_put(self, eidx, dgen, h):
        if dgen <= 0:
            return
        key = (dgen << 32) | eidx
        base = (
            intmask((eidx + (dgen << 13)) * 2654435761) >> _DAG_T_SHIFT
        ) & _DAG_T_BASE_MASK
        t = self._dag_t
        base_gen = self._dag_t_base_gen
        k0 = t[base]
        if (k0 >> 32) < base_gen or k0 == key:
            t[base] = key
            t[base + 1] = h
            return
        k1 = t[base + 2]
        if (k1 >> 32) < base_gen or k1 == key:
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
            h = self.sort_for(dag.levels[_s32(nodes[base + 1])])
        elif tag == DAG_CONST:
            name = dag.get_name(_s32(nodes[base + 1]))
            sub = (hdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
            if sub == 0:
                h = self.const0_for(name)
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
            h = self.lit_for(dag.lits[_s32(nodes[base + 1])])
        else:
            raise AssertionError("invalid FlatDAG leaf tag %d" % tag)
        if (hdr & DAG_SHARED_BIT) != 0:
            self._dag_p_put(eidx, sgen, h)
        return h

    @try_inline
    def import_dag(self, dag, eidx):
        """Import closed `FlatDAG` node ``eidx`` directly into this arena."""
        if not self._dag_p:
            self._ensure_dag_caches()
        sgen = self._arena_gen
        if sgen <= 0:
            return self.import_dag_isolated(dag, eidx, 0)
        mark = self._dag_spine_len
        try:
            return self._import_dag_rec(dag, eidx, sgen)
        finally:
            self._dag_spine_len = mark

    @try_inline
    def import_dag_levels(self, dag, root_id, params, clevels):
        """Import ``root_id`` from `env.dag`, substituting ``params`` ->
        ``clevels`` (which must have equal length) without allocating a
        throwaway `Const`."""
        if not self._dag_p:
            self._ensure_dag_caches()
        n = len(params)
        if n == 0 or not dag.has_level_param(root_id):
            return self.import_dag(dag, root_id)
        if _is_identity_levels(params, clevels, n):
            return self.import_dag(dag, root_id)
        lgen = self._level_cache_gen(params, clevels)
        if lgen <= 0 or self._arena_gen <= 0:
            return self.import_dag_isolated(dag, root_id, 0, params, clevels, 0)
        mark = self._dag_spine_len
        try:
            return self._import_dag_with_levels(
                dag, root_id, params, clevels, lgen,
            )
        finally:
            self._dag_spine_len = mark

    def import_const_dag(self, const, decl, dag, root_id):
        """Import ``root_id`` from `FlatDAG`, substituting ``decl.levels`` ->
        ``const.levels``."""
        params = decl.levels
        clevels = const.levels
        if len(clevels) != len(params):
            raise IncorrectLevelCount(const.name, len(params), len(clevels))
        return self.import_dag_levels(dag, root_id, params, clevels)

    @dont_inline
    def import_dag_isolated(
        self, dag, root_id, sgen, params=None, clevels=None, lgen=0,
    ):
        """Import ``root_id`` from an auxiliary `FlatDAG` (such as a cached
        recursor spec DAG) using caller-owned cache generation ``sgen`` (and
        ``lgen`` when ``params is not None``) so node IDs cannot alias
        `env.dag` entries in `_dag_p`."""
        if not self._dag_p:
            self._ensure_dag_caches()
        use_levels = (
            params is not None
            and clevels is not None
            and len(params) > 0
            and dag.has_level_param(root_id)
            and not _is_identity_levels(params, clevels, len(params))
        )
        if sgen == 0:
            sgen = _next_cache_gen()
        if use_levels and lgen == 0:
            lgen = _next_cache_gen()
        exhausted = sgen < 0 or (use_levels and lgen < 0)
        if exhausted:
            # Extremely cold path (>2^30 generations): clear `_dag_p` around the
            # isolated import so temporary gens 1/2 never alias `env.dag` or
            # other auxiliary DAGs without adding branches to hot `_dag_p_put`.
            _zero_words(self._dag_p, _DAG_P_WORDS)
            sgen = 1
            lgen = 2
        saved_gen = self._arena_gen
        self._arena_gen = sgen
        mark = self._dag_spine_len
        try:
            if not use_levels:
                return self._import_dag_rec(dag, root_id, sgen)
            return self._import_dag_with_levels(
                dag, root_id, params, clevels, lgen,
            )
        finally:
            self._dag_spine_len = mark
            self._arena_gen = saved_gen
            if exhausted:
                _zero_words(self._dag_p, _DAG_P_WORDS)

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
            fgen = _next_cache_gen()
        exhausted_p = self._arena_gen <= 0
        saved_gen = self._arena_gen
        if exhausted_p:
            _zero_words(self._dag_p, _DAG_P_WORDS)
            self._arena_gen = 1
        prev_base = self._dag_t_base_gen
        self._dag_t_base_gen = fgen
        mark = self._dag_spine_len
        try:
            return self._import_dag_fvars_d0_rec(dag, eidx, fgen)
        finally:
            self._dag_spine_len = mark
            self._dag_t_base_gen = prev_base
            if exhausted_p:
                self._arena_gen = saved_gen
                _zero_words(self._dag_p, _DAG_P_WORDS)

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
        if (np > 0 and (hdr & DAG_LP_BIT) != 0
                and not _is_identity_levels(params, clevels, np)):
            has_lp = True
            lgen = self._level_cache_gen(params, clevels)
        fgen = _next_cache_gen()
        exhausted_p = self._arena_gen <= 0 or (has_lp and lgen <= 0)
        saved_gen = self._arena_gen
        if exhausted_p:
            _zero_words(self._dag_p, _DAG_P_WORDS)
            self._arena_gen = 1
            if has_lp:
                lgen = 2
        if has_lp:
            self._cs_params = params
            self._cs_clevels = clevels
        self._cs_base = arg_base
        self._cs_m = m
        prev_base = self._dag_t_base_gen
        self._dag_t_base_gen = fgen
        mark = self._dag_spine_len
        try:
            return self._import_dag_const_subst_d0_rec(dag, root_id, fgen, lgen)
        finally:
            self._dag_spine_len = mark
            self._dag_t_base_gen = prev_base
            self._clear_cs_state()
            if exhausted_p:
                self._arena_gen = saved_gen
                _zero_words(self._dag_p, _DAG_P_WORDS)


def _install_import_dag_subst(arena_cls):
    """Import-time factory installing all specialized `FlatDAG -> ExprArena`
    recursive walkers onto `ExprArena` with zero runtime mode branches:
    plain (`_import_dag_*`), level-subst (`_import_dag_with_levels*`), and
    fused bvar+level substitution (`_import_dag_{fvars,const_subst}_{d0,depth}_*`)."""

    def _make_dag_walker(mode, is_d0=True, depth_rec=None):
        is_plain = (mode == 'plain')
        is_levels = (mode == 'levels')
        is_fvars = (mode == 'fvars')
        is_cs = (mode == 'const_subst')
        is_subst = is_fvars or is_cs
        _non_app = None
        _app = None
        _rec = None

        @always_inline
        def _cache_get(self, eidx, gen):
            return self._dag_t_get(eidx, gen) if is_subst else self._dag_p_get(eidx, gen)

        @always_inline
        def _cache_put(self, eidx, gen, h):
            if is_subst:
                self._dag_t_put(eidx, gen, h)
            else:
                self._dag_p_put(eidx, gen, h)

        @always_inline
        def _is_escaped(hdr, depth):
            if is_levels:
                return (hdr & DAG_LP_BIT) == 0
            if is_d0:
                return (hdr >> DAG_LBR_SHIFT) == 0
            return (hdr >> DAG_LBR_SHIFT) <= depth

        @always_inline
        def _escape_child(
            self, dag, nodes, nid, nhdr, sgen, cs_lgen, save_spine, save_top,
        ):
            if is_cs:
                if (nhdr & DAG_TAG_MASK) == DAG_BVAR:
                    return self.bvar(_s32(nodes[nid * 3 + 1]))
                if cs_lgen != 0 and (nhdr & DAG_LP_BIT) != 0:
                    return _import_dag_lvl_child(
                        self, dag, nid, nhdr, self._cs_params, self._cs_clevels,
                        cs_lgen, save_spine, save_top,
                    )
            return _import_dag_closed_child(
                self, dag, nodes, nid, nhdr, sgen, save_spine, save_top,
            )

        @always_inline
        def _bvar_val(self, bid, depth):
            if is_plain:
                return self.bvar(bid)
            rel = bid if is_d0 else (bid - depth)
            if is_fvars:
                nf = self._fvar_nf
                if rel < nf:
                    return _s32(self._fvar_buf[nf - 1 - rel])
                return self.bvar(bid - nf)
            m = self._cs_m
            if rel < m:
                sub = _s32(self._spine_buf[self._cs_base + rel])
                if not is_d0 and self.loose_bvar_range(sub) > 0:
                    return self.shift(sub, depth, 0)
                return sub
            return self.bvar(bid - m)

        @always_inline
        def _call_rec(self, dag, nid, params, clevels, gen, depth, cs_lgen):
            if is_plain:
                return self._import_dag_rec(dag, nid, gen)
            if is_levels:
                return self._import_dag_with_levels(dag, nid, params, clevels, gen)
            if is_fvars:
                return _rec(self, dag, nid, gen) if is_d0 else _rec(self, dag, nid, depth, gen)
            return (
                _rec(self, dag, nid, gen, cs_lgen)
                if is_d0 else _rec(self, dag, nid, depth, gen, cs_lgen)
            )

        @always_inline
        def _call_non_app(self, dag, nid, nhdr, params, clevels, gen, depth, cs_lgen):
            if is_plain:
                return self._import_dag_non_app(dag, nid, nhdr, gen)
            if is_levels:
                return self._import_dag_with_levels_non_app(
                    dag, nid, nhdr, params, clevels, gen,
                )
            if is_fvars:
                return (
                    _non_app(self, dag, nid, nhdr, gen)
                    if is_d0 else _non_app(self, dag, nid, nhdr, depth, gen)
                )
            return (
                _non_app(self, dag, nid, nhdr, gen, cs_lgen)
                if is_d0 else _non_app(self, dag, nid, nhdr, depth, gen, cs_lgen)
            )

        @always_inline
        def _call_app(self, dag, nid, nhdr, params, clevels, gen, depth, cs_lgen):
            if is_plain:
                return self._import_dag_app(dag, nid, nhdr, gen)
            if is_levels:
                return self._import_dag_with_levels_app(
                    dag, nid, nhdr, params, clevels, gen,
                )
            if is_fvars:
                return (
                    _app(self, dag, nid, nhdr, gen)
                    if is_d0 else _app(self, dag, nid, nhdr, depth, gen)
                )
            return (
                _app(self, dag, nid, nhdr, gen, cs_lgen)
                if is_d0 else _app(self, dag, nid, nhdr, depth, gen, cs_lgen)
            )

        @always_inline
        def _import_binder_body(
            self, dag, nodes, body_id, params, clevels, gen, depth, cs_lgen,
        ):
            if not is_subst:
                return _call_rec(self, dag, body_id, params, clevels, gen, depth, cs_lgen)
            bhdr = _s32(nodes[body_id * 3])
            ndepth = 1 if is_d0 else depth + 1
            if (bhdr >> DAG_LBR_SHIFT) <= ndepth:
                if is_cs and cs_lgen != 0 and (bhdr & DAG_LP_BIT) != 0:
                    return self._import_dag_with_levels(
                        dag, body_id, self._cs_params, self._cs_clevels, cs_lgen,
                    )
                return self._import_dag_rec(dag, body_id, self._arena_gen)
            ndgen = (
                self._fvar_gen_for_depth(ndepth)
                if is_fvars else self._cs_gen_for_depth(ndepth)
            )
            if is_fvars:
                return (
                    depth_rec(self, dag, body_id, 1, ndgen)
                    if is_d0 else _rec(self, dag, body_id, ndepth, ndgen)
                )
            return (
                depth_rec(self, dag, body_id, 1, ndgen, cs_lgen)
                if is_d0 else _rec(self, dag, body_id, ndepth, ndgen, cs_lgen)
            )

        @always_inline
        def _import_non_app_child(
            self, dag, nodes, nid, nhdr, params, clevels, gen, depth, cs_lgen,
        ):
            if not is_levels and (nhdr & DAG_TAG_MASK) == DAG_BVAR:
                return _bvar_val(self, _s32(nodes[nid * 3 + 1]), depth)
            h = _cache_get(self, nid, gen) if (nhdr & DAG_SHARED_BIT) != 0 else 0
            if h != 0:
                return h
            return _call_non_app(self, dag, nid, nhdr, params, clevels, gen, depth, cs_lgen)

        @always_inline
        def _import_child(
            self, dag, nodes, nid, nhdr, params, clevels,
            sgen, gen, depth, cs_lgen, save_spine, save_top,
        ):
            if not is_plain and _is_escaped(nhdr, depth):
                return _escape_child(
                    self, dag, nodes, nid, nhdr, sgen, cs_lgen, save_spine, save_top,
                )
            if not is_levels and (nhdr & DAG_TAG_MASK) == DAG_BVAR:
                return _bvar_val(self, _s32(nodes[nid * 3 + 1]), depth)
            h = _cache_get(self, nid, gen) if (nhdr & DAG_SHARED_BIT) != 0 else 0
            if h != 0:
                return h
            if save_spine:
                self._dag_spine_len = save_top
            if (nhdr & DAG_TAG_MASK) != DAG_APP:
                return _call_non_app(
                    self, dag, nid, nhdr, params, clevels, gen, depth, cs_lgen,
                )
            return _call_app(self, dag, nid, nhdr, params, clevels, gen, depth, cs_lgen)

        @always_inline
        def _non_app_core(self, dag, eidx, hdr, params, clevels, gen, depth, cs_lgen):
            base = eidx * 3
            tag = hdr & DAG_TAG_MASK
            if is_plain and (tag == DAG_BVAR or tag == DAG_SORT
                    or tag == DAG_CONST or tag == DAG_LIT):
                return self._import_dag_leaf(dag, eidx, hdr, base)
            nodes = dag.nodes
            if is_subst and tag == DAG_BVAR:
                bid = _s32(nodes[base + 1])
                if not is_d0 and bid < depth:
                    return self.bvar(bid)
                return _bvar_val(self, bid, depth)
            if is_levels and tag == DAG_CONST:
                np = len(params)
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
            elif is_levels and tag == DAG_SORT:
                lvl = _subst_lvl_inline(
                    dag.levels[_s32(nodes[base + 1])], params, clevels, len(params),
                )
                h = self.sort_for(lvl)
            elif tag == DAG_LAM or tag == DAG_FORALL:
                ty_h = _call_rec(
                    self, dag, _s32(nodes[base + 1]),
                    params, clevels, gen, depth, cs_lgen,
                )
                body_h = _import_binder_body(
                    self, dag, nodes, _s32(nodes[base + 2]),
                    params, clevels, gen, depth, cs_lgen,
                )
                h = (
                    self.lam(_ANON_BINDER, ty_h, body_h)
                    if tag == DAG_LAM else self.forall(_ANON_BINDER, ty_h, body_h)
                )
            elif tag == DAG_PROJ:
                sh = _call_rec(
                    self, dag, _s32(nodes[base + 1]),
                    params, clevels, gen, depth, cs_lgen,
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
                th = _call_rec(
                    self, dag, _s32(nodes[base + 1]),
                    params, clevels, gen, depth, cs_lgen,
                )
                vh = _call_rec(
                    self, dag, _s32(lpairs[pidx << 1]),
                    params, clevels, gen, depth, cs_lgen,
                )
                bh = _import_binder_body(
                    self, dag, nodes, _s32(lpairs[(pidx << 1) + 1]),
                    params, clevels, gen, depth, cs_lgen,
                )
                h = self.let(Name.ANONYMOUS, th, vh, bh)
            else:
                if is_plain:
                    raise AssertionError("invalid FlatDAG tag %d" % tag)
                return self._import_dag_leaf(dag, eidx, hdr, base)
            if (hdr & DAG_SHARED_BIT) != 0:
                _cache_put(self, eidx, gen, h)
            return h

        @always_inline
        def _app_core(self, dag, eidx, hdr, params, clevels, gen, depth, cs_lgen):
            nodes = dag.nodes
            sgen = gen if is_plain else self._arena_gen
            ebase = eidx * 3
            fn_id = _s32(nodes[ebase + 1])
            fbase = fn_id * 3
            fn_hdr = _s32(nodes[fbase])
            if not is_plain and _is_escaped(fn_hdr, depth):
                fn_h = _escape_child(
                    self, dag, nodes, fn_id, fn_hdr, sgen, cs_lgen, False, 0,
                )
            elif (fn_hdr & DAG_TAG_MASK) == DAG_APP:
                fn_h = (
                    _cache_get(self, fn_id, gen)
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
                        if not is_plain and _is_escaped(chdr, depth):
                            head = _escape_child(
                                self, dag, nodes, cur, chdr, sgen, cs_lgen, True, top,
                            )
                            break
                        if (chdr & DAG_SHARED_BIT) != 0:
                            head = _cache_get(self, cur, gen)
                            if head != 0:
                                break
                        ctag = chdr & DAG_TAG_MASK
                        if ctag != DAG_APP:
                            if not is_levels and ctag == DAG_BVAR:
                                head = _bvar_val(self, _s32(nodes[cbase + 1]), depth)
                            else:
                                self._dag_spine_len = top
                                head = _call_non_app(
                                    self, dag, cur, chdr,
                                    params, clevels, gen, depth, cs_lgen,
                                )
                            break
                        if top >= self._dag_spine_cap:
                            spine = self._grow_dag_spine(top + 1)
                        spine[top] = _u32(cur)
                        top += 1
                        cur = _s32(nodes[cbase + 1])
                    self._dag_spine_len = top
                    k = top - 1
                    while k >= mark:
                        app_id = _s32(self._dag_spine[k])
                        arg_id = _s32(nodes[app_id * 3 + 2])
                        arghdr = _s32(nodes[arg_id * 3])
                        arg_h = _import_child(
                            self, dag, nodes, arg_id, arghdr,
                            params, clevels, sgen, gen, depth, cs_lgen, True, top,
                        )
                        self._dag_spine[k] = _u32(arg_h)
                        k -= 1
                    head = self.cons_apps_buf(head, self._dag_spine, mark, top - mark)
                    if (hdr & DAG_SHARED_BIT) != 0:
                        _cache_put(self, eidx, gen, head)
                    self._dag_spine_len = mark
                    return head
            else:
                fn_h = _import_non_app_child(
                    self, dag, nodes, fn_id, fn_hdr,
                    params, clevels, gen, depth, cs_lgen,
                )
            arg_id = _s32(nodes[ebase + 2])
            arghdr = _s32(nodes[arg_id * 3])
            arg_h = _import_child(
                self, dag, nodes, arg_id, arghdr,
                params, clevels, sgen, gen, depth, cs_lgen, False, 0,
            )
            head = self._cons_app_fast(fn_h, arg_h)
            if (hdr & DAG_SHARED_BIT) != 0:
                _cache_put(self, eidx, gen, head)
            return head

        @always_inline
        def _rec_core(self, dag, eidx, params, clevels, gen, depth, cs_lgen):
            hdr = _s32(dag.nodes[eidx * 3])
            if not is_plain and _is_escaped(hdr, depth):
                if is_cs and cs_lgen != 0 and (hdr & DAG_LP_BIT) != 0:
                    return self._import_dag_with_levels(
                        dag, eidx, self._cs_params, self._cs_clevels, cs_lgen,
                    )
                return self._import_dag_rec(dag, eidx, self._arena_gen)
            if (hdr & DAG_SHARED_BIT) != 0:
                h = _cache_get(self, eidx, gen)
                if h != 0:
                    return h
            if (hdr & DAG_TAG_MASK) != DAG_APP:
                return _call_non_app(
                    self, dag, eidx, hdr, params, clevels, gen, depth, cs_lgen,
                )
            return _call_app(self, dag, eidx, hdr, params, clevels, gen, depth, cs_lgen)

        if is_plain:
            @dont_inline
            def _non_app(self, dag, eidx, hdr, sgen):
                return _non_app_core(self, dag, eidx, hdr, None, None, sgen, 0, 0)
            def _app(self, dag, eidx, hdr, sgen):
                return _app_core(self, dag, eidx, hdr, None, None, sgen, 0, 0)
            def _rec(self, dag, eidx, sgen):
                return _rec_core(self, dag, eidx, None, None, sgen, 0, 0)
            _non_app.__name__ = "_import_dag_non_app"
            _app.__name__ = "_import_dag_app"
            _rec.__name__ = "_import_dag_rec"
        elif is_levels:
            @dont_inline
            def _non_app(self, dag, eidx, hdr, params, clevels, lgen):
                return _non_app_core(self, dag, eidx, hdr, params, clevels, lgen, 0, 0)
            def _app(self, dag, eidx, hdr, params, clevels, lgen):
                return _app_core(self, dag, eidx, hdr, params, clevels, lgen, 0, 0)
            def _rec(self, dag, eidx, params, clevels, lgen):
                return _rec_core(self, dag, eidx, params, clevels, lgen, 0, 0)
            _non_app.__name__ = "_import_dag_with_levels_non_app"
            _app.__name__ = "_import_dag_with_levels_app"
            _rec.__name__ = "_import_dag_with_levels"
        elif is_fvars and is_d0:
            @dont_inline
            def _non_app(self, dag, eidx, hdr, dgen):
                return _non_app_core(self, dag, eidx, hdr, None, None, dgen, 0, 0)
            def _app(self, dag, eidx, hdr, dgen):
                return _app_core(self, dag, eidx, hdr, None, None, dgen, 0, 0)
            def _rec(self, dag, eidx, dgen):
                return _rec_core(self, dag, eidx, None, None, dgen, 0, 0)
        elif is_fvars:
            @dont_inline
            def _non_app(self, dag, eidx, hdr, depth, dgen):
                return _non_app_core(self, dag, eidx, hdr, None, None, dgen, depth, 0)
            def _app(self, dag, eidx, hdr, depth, dgen):
                return _app_core(self, dag, eidx, hdr, None, None, dgen, depth, 0)
            def _rec(self, dag, eidx, depth, dgen):
                return _rec_core(self, dag, eidx, None, None, dgen, depth, 0)
        elif is_d0:
            @dont_inline
            def _non_app(self, dag, eidx, hdr, dgen, lgen):
                return _non_app_core(self, dag, eidx, hdr, None, None, dgen, 0, lgen)
            def _app(self, dag, eidx, hdr, dgen, lgen):
                return _app_core(self, dag, eidx, hdr, None, None, dgen, 0, lgen)
            def _rec(self, dag, eidx, dgen, lgen):
                return _rec_core(self, dag, eidx, None, None, dgen, 0, lgen)
        else:
            @dont_inline
            def _non_app(self, dag, eidx, hdr, depth, dgen, lgen):
                return _non_app_core(self, dag, eidx, hdr, None, None, dgen, depth, lgen)
            def _app(self, dag, eidx, hdr, depth, dgen, lgen):
                return _app_core(self, dag, eidx, hdr, None, None, dgen, depth, lgen)
            def _rec(self, dag, eidx, depth, dgen, lgen):
                return _rec_core(self, dag, eidx, None, None, dgen, depth, lgen)
        if is_subst:
            prefix = "_import_dag_%s_%s" % (mode, "d0" if is_d0 else "depth")
            _non_app.__name__ = prefix + "_non_app"
            _app.__name__ = prefix + "_app"
            _rec.__name__ = prefix + "_rec"
        return _non_app, _app, _rec

    plain_na, plain_app, plain_rec = _make_dag_walker('plain')
    arena_cls._import_dag_non_app = plain_na
    arena_cls._import_dag_app = plain_app
    arena_cls._import_dag_rec = plain_rec

    lvl_na, lvl_app, lvl_rec = _make_dag_walker('levels')
    arena_cls._import_dag_with_levels_non_app = lvl_na
    arena_cls._import_dag_with_levels_app = lvl_app
    arena_cls._import_dag_with_levels = lvl_rec

    _, _, fvars_depth_rec = _make_dag_walker('fvars', False)
    _, _, fvars_d0_rec = _make_dag_walker('fvars', True, fvars_depth_rec)

    def _import_dag_fvars_d0_entry(self, dag, eidx, dgen):
        return fvars_d0_rec(self, dag, eidx, dgen)

    arena_cls._import_dag_fvars_d0_rec = _import_dag_fvars_d0_entry

    _, _, cs_depth_rec = _make_dag_walker('const_subst', False)
    _, _, cs_d0_rec = _make_dag_walker('const_subst', True, cs_depth_rec)

    def _import_dag_const_subst_d0_entry(self, dag, eidx, dgen, lgen):
        return cs_d0_rec(self, dag, eidx, dgen, lgen)

    arena_cls._import_dag_const_subst_d0_rec = _import_dag_const_subst_d0_entry
