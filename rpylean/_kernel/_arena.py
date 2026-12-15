"""
`ExprArena`: packed raw-memory `Expr` scratchpad, hash-consing tables, leaf
table, parallel SoA memo arrays, and `Expr <-> ExprId` boundary mixins.
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    import_from_mixin,
)
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import lltype

from rpylean._kernel._cons import _ConsMixin
from rpylean._kernel._import import _ImportMixin
from rpylean._kernel._import_dag import (
    _ImportDagMixin,
    _install_import_dag_subst,
)
from rpylean._kernel._leaves import (
    _C0_CACHE_SIZE,
    _C1_CACHE_SIZE,
    _C2_CACHE_SIZE,
    _LIT_CACHE_SIZE,
    _SORT_CACHE_SIZE,
    _grow_fixed_list,
    _install_const_leaf_probes,
    _LeavesMixin,
    _new_fixed_list,
)
from rpylean._kernel._ll import (
    _ANON_BINDER,
    _APP_PACK_LIMIT,
    _ARENA_KEEP_CAP,
    _BVAR_ARR_LEN,
    _CACHE_GEN_LIMIT,
    _HEAVY_ENC,
    _I32_ARRAY,
    _INFO_MASK,
    _KIND_MASK,
    _LGEN_SIZE,
    _OTHER_PACK_LIMIT,
    _PROJ_MASK,
    _PROJ_OVF_BASE,
    _SIGNED_ARRAY,
    _SIZE_SHIFT,
    _U32_ARRAY,
    F_A,
    F_B,
    F_INFO,
    KIND_APP,
    KIND_APPS,
    M_EQV,
    MEMO_SLOTS,
    IntMap,
    SubstMemo,
    U32Map,
    _alloc_u32,
    _alloc_u32_uninit,
    _alloc_words,
    _free_u32,
    _free_words,
    _grow_u32,
    _grow_u32_uninit,
    _grow_words,
    _next_cache_gen,
    _s32,
    _u32,
    _zero_u32,
    _zero_words,
    is_leaf,
    leaf_index,
    rec_index,
)
from rpylean._kernel._pateq import (
    _install_inst_eq_family,
    _PatEqMixin,
)
from rpylean._kernel._subst import (
    _install_bind_fvar_family,
    _install_inst_family,
    _SubstMixin,
)
from rpylean.objects import (
    PROP,
    Name,
    name_dict,
)


class ExprArena(object):
    """
    The record arena for one declaration's check: records, the consing
    table over them, the leaf table, and the memoised boundary to and
    from `Expr` in both directions.
    """

    _attrs_ = [
        # Core arena records & hash-consing tables (ExprArena / _ConsMixin)
        'recs', 'memos', 'nrecs', 'cap',
        'app_table', 'app_mask', 'napps', '_app_limit',
        'app_args', 'app_args_len', 'app_args_cap',
        'apps_table', 'apps_mask', 'napps_multi',
        'table', 'tmask', 'nother', '_other_limit',
        'call_slot', '_call_epoch',
        '_spine_buf', '_spine_cap', '_spine_top',
        'leaves', 'leaf_decl', 'leaf_meta', 'leaf_whnf', 'leaf_infer',
        'leaf_checked', 'leaf_delta', 'leaf_delta_body',
        'leaf_next', 'leaf_eqv', 'leaf_head_kind', 'leaf_prop_mask',
        'nleaves', 'leaf_cap',
        'infos', 'ninfos', 'names', 'nnames', '_name_ids', '_proj_overflow',
        '_bvar_arr', '_bvar_max', '_bvar_leaves', '_fvar_uid', '_content_head',
        '_sort_lvl', '_sort_val', '_c0_name', '_c0_val',
        '_c1_name', '_c1_l0', '_c1_val',
        '_c2_name', '_c2_l0', '_c2_l1', '_c2_val',
        '_lit_obj', '_lit_val',
        '_arena_gen', '_leaf_gen', '_freed', 'initial_cap',
        # Substitution & binder shifting (_SubstMixin)
        '_subst_stack', '_subst_cap', '_subst_top',
        '_inst_memo', '_shift_memo', '_bind_memo', '_multi_memo',
        '_ctx_gens', '_last_ctx_chain', '_last_ctx_gen',
        '_call_memo', '_bind_lo', '_bind_span', '_inst_all_closed',
        # Pattern equality matching (_PatEqMixin)
        '_pe_params', '_pe_clevels',
        # AST import/export & depth/level generation caches (_ImportMixin)
        '_fvar_buf', '_fvar_buf_cap', '_fvar_nf',
        '_fvar_gens', '_fvar_gens_len',
        '_cs_gens', '_cs_gens_len',
        '_cs_params', '_cs_clevels',
        '_cs_base', '_cs_m',
        '_lgen1_p', '_lgen1_l', '_lgen1_g', '_lgen1_dirty',
        '_lgen2_p0', '_lgen2_p1', '_lgen2_l0', '_lgen2_l1', '_lgen2_g', '_lgen2_dirty',
        '_lgenN_p', '_lgenN_l', '_lgenN_g', '_lgenN_dirty',
        'rec_node', '_rec_node_dirty', 'nodes', 'record_nodes',
        '_expr_cache',
        # Direct FlatDAG import caches & spine (_ImportDagMixin)
        '_dag_p', '_dag_t', '_dag_t_base_gen',
        '_dag_spine', '_dag_spine_cap', '_dag_spine_len',
    ]

    import_from_mixin(_ConsMixin)
    import_from_mixin(_LeavesMixin)
    import_from_mixin(_SubstMixin)
    import_from_mixin(_PatEqMixin)
    import_from_mixin(_ImportMixin)
    import_from_mixin(_ImportDagMixin)

    def __init__(self, capacity=1 << 14):
        cap = 1
        while cap < capacity:
            cap <<= 1
        self.initial_cap = cap
        self._call_epoch = 1
        self._alloc_records(cap)
        self._spine_cap = 4096
        self._spine_buf = _alloc_u32_uninit(self._spine_cap)
        self._spine_top = 0
        self._subst_cap = 4096
        self._subst_stack = _alloc_u32_uninit(self._subst_cap)
        self._subst_top = 0
        self._bind_lo = 0
        self._bind_span = r_uint(0)
        self._inst_all_closed = -1
        self.leaf_cap = 0
        self.leaf_meta = lltype.nullptr(_U32_ARRAY)
        self.leaf_whnf = lltype.nullptr(_U32_ARRAY)
        self.leaf_infer = lltype.nullptr(_U32_ARRAY)
        self.leaf_checked = lltype.nullptr(_U32_ARRAY)
        self.leaf_delta = lltype.nullptr(_I32_ARRAY)
        self.leaf_delta_body = lltype.nullptr(_SIGNED_ARRAY)
        self.leaf_next = lltype.nullptr(_U32_ARRAY)
        self.leaf_eqv = lltype.nullptr(_U32_ARRAY)
        self.leaf_head_kind = lltype.nullptr(_U32_ARRAY)
        self.leaf_prop_mask = lltype.nullptr(_SIGNED_ARRAY)
        self._alloc_leaves(1 << 10)
        #: Flat array for small bound-variable leaf handles (`id < 256`).
        self._bvar_arr = _alloc_words(_BVAR_ARR_LEN)
        self._bvar_max = 0
        #: Per-arena `FVar._uid -> leaf handle` map (preserves FVar identity
        #: even when multiple `ExprArena`s coexist).
        self._fvar_uid = U32Map(1 << 8, keep_cap=1 << 12)
        #: `(e.hash() & 0x7FFFFFFF or 1) -> first canonical leaf handle`.
        self._content_head = U32Map(1 << 11, keep_cap=1 << 15)
        #: Unique generation tag stamping `FlatDAG` import caches for this
        #: arena epoch.
        self._arena_gen = _next_cache_gen()
        #: Monotonic per-arena epoch stamping the 5 direct-mapped leaf caches
        #: (`_sort_val`, `_c0_val`, `_c1_val`, `_c2_val`, `_lit_val`),
        #: decoupled from `_CACHE_GEN` and `import_dag_isolated`.
        self._leaf_gen = 1
        self._fvar_buf_cap = 64
        self._fvar_buf = _alloc_u32_uninit(self._fvar_buf_cap)
        self._fvar_nf = 0
        self._fvar_gens = [0] * 64
        self._fvar_gens_len = 0
        self._cs_gens = [0] * 64
        self._cs_gens_len = 0
        self._cs_params = None
        self._cs_clevels = None
        self._cs_base = 0
        self._cs_m = 0
        self._pe_params = None
        self._pe_clevels = None
        #: Direct-mapped per-epoch level-substitution generation caches so
        #: polymorphic `FlatDAG` subterms shared across declarations at the
        #: same concrete universe levels reuse `_dag_p`/`_dag_t` cache hits.
        self._lgen1_p = _new_fixed_list(_LGEN_SIZE, None)
        self._lgen1_l = _new_fixed_list(_LGEN_SIZE, None)
        self._lgen1_g = _alloc_words(_LGEN_SIZE)
        self._lgen1_dirty = False
        self._lgen2_p0 = _new_fixed_list(_LGEN_SIZE, None)
        self._lgen2_p1 = _new_fixed_list(_LGEN_SIZE, None)
        self._lgen2_l0 = _new_fixed_list(_LGEN_SIZE, None)
        self._lgen2_l1 = _new_fixed_list(_LGEN_SIZE, None)
        self._lgen2_g = _alloc_words(_LGEN_SIZE)
        self._lgen2_dirty = False
        self._lgenN_p = _new_fixed_list(_LGEN_SIZE, None)
        self._lgenN_l = _new_fixed_list(_LGEN_SIZE, None)
        self._lgenN_g = _alloc_words(_LGEN_SIZE)
        self._lgenN_dirty = False
        self.record_nodes = True
        self._inst_memo = SubstMemo(1 << 12)
        self._shift_memo = SubstMemo(1 << 10)
        self._bind_memo = SubstMemo(1 << 10)
        self._multi_memo = SubstMemo(1 << 11)
        #: Lazy `chain -> call_epoch` map so repeated `instantiate_multi_ctx`
        #: calls under the same open context reuse `call_slot` entries across
        #: shared subDAGs instead of re-walking them every call.
        self._ctx_gens = None
        self._last_ctx_chain = 0
        self._last_ctx_gen = 0
        #: Scratch memo for rare multi-depth collisions in one-shot substitutions.
        self._call_memo = IntMap(1 << 11, keep_cap=1 << 14)
        self._freed = False
        self.nrecs = 0
        self.napps = 0
        self.napps_multi = 0
        self.app_args_len = 0
        self.nother = 0
        self.nleaves = 0
        self.leaves = _new_fixed_list(self.leaf_cap, PROP)
        self.leaf_decl = _new_fixed_list(self.leaf_cap, None)
        #: Binder infos (`Binder`s, for the name and style) and
        #: `Name`s (for projections and lets), by `F_INFO` index.
        self.infos = _new_fixed_list(1024, None)
        self.ninfos = 0
        self.names = _new_fixed_list(64, Name.ANONYMOUS)
        # Slot 0 is reserved for `Name.ANONYMOUS` so warm-mode `KIND_LET`
        # records can store `info=0` without consuming fast `_PROJ_OVF_NAME` IDs.
        self.nnames = 1
        self._name_ids = name_dict()
        self._proj_overflow = []
        self._bvar_leaves = {}
        self.nodes = []
        self._expr_cache = None
        self._sort_lvl = _new_fixed_list(_SORT_CACHE_SIZE, None)
        self._sort_val = _alloc_words(_SORT_CACHE_SIZE)
        self._c0_name = _new_fixed_list(_C0_CACHE_SIZE, None)
        self._c0_val = _alloc_words(_C0_CACHE_SIZE)
        self._c1_name = _new_fixed_list(_C1_CACHE_SIZE, None)
        self._c1_l0 = _new_fixed_list(_C1_CACHE_SIZE, None)
        self._c1_val = _alloc_words(_C1_CACHE_SIZE)
        self._c2_name = _new_fixed_list(_C2_CACHE_SIZE, None)
        self._c2_l0 = _new_fixed_list(_C2_CACHE_SIZE, None)
        self._c2_l1 = _new_fixed_list(_C2_CACHE_SIZE, None)
        self._c2_val = _alloc_words(_C2_CACHE_SIZE)
        self._lit_obj = _new_fixed_list(_LIT_CACHE_SIZE, None)
        self._lit_val = _alloc_words(_LIT_CACHE_SIZE)
        self._dag_p = lltype.nullptr(_SIGNED_ARRAY)
        self._dag_t = lltype.nullptr(_SIGNED_ARRAY)
        self._dag_t_base_gen = 0
        self._dag_spine = lltype.nullptr(_U32_ARRAY)
        self._dag_spine_cap = 0
        self._dag_spine_len = 0

    def _alloc_records(self, cap):
        self.cap = cap
        self.recs = _alloc_u32_uninit(cap << 2)
        self.memos = _alloc_u32(cap * MEMO_SLOTS)
        #: record index -> 1 + its index in `nodes`, or 0: lazily allocated
        #: only when `record_nodes` or `export_expr` actually records a node.
        self.rec_node = lltype.nullptr(_U32_ARRAY)
        self._rec_node_dirty = False
        #: Single-word generation-stamped scratch memo for one-shot
        #: substitutions: `(((epoch << 8) | depth) << 32) | handle`.
        self.call_slot = _alloc_words(cap)
        #: Dedicated single-word `(fn:21 | arg:21 | slot:21)` hash table for
        #: `KIND_APP` records (8 bytes/slot, zero `recs[]` loads on hit),
        #: promoted into `table` in tag+`recs[]` mode if handles exceed 2^21.
        app_cap = cap >> 1
        if app_cap < 64:
            app_cap = 64
        self.app_table = _alloc_words(app_cap)
        self.app_mask = app_cap - 1
        self._app_limit = _APP_PACK_LIMIT
        #: Flat reversed argument pool and hash table for multi-arg `KIND_APPS`
        #: records (`n >= 2`), eliminating intermediate binary `App` conses.
        args_cap = cap * 2
        self.app_args = _alloc_u32_uninit(args_cap)
        self.app_args_len = 0
        self.app_args_cap = args_cap
        apps_cap = cap
        if apps_cap < 64:
            apps_cap = 64
        self.apps_table = _alloc_words(apps_cap)
        self.apps_mask = apps_cap - 1
        self.napps_multi = 0
        #: Hash table for non-`KIND_APP` records (lambda/forall/proj/let/pair),
        #: single-word packed `(kind:3 | a:20 | b:20 | slot:20)` below 2^20.
        other_cap = cap >> 1
        if other_cap < 64:
            other_cap = 64
        self.table = _alloc_words(other_cap)
        self.tmask = other_cap - 1
        self._other_limit = _OTHER_PACK_LIMIT

    def _free_records(self):
        if self.recs:
            _free_u32(self.recs)
            self.recs = lltype.nullptr(_U32_ARRAY)
        if self.rec_node:
            _free_u32(self.rec_node)
            self.rec_node = lltype.nullptr(_U32_ARRAY)
        self._rec_node_dirty = False
        if self.memos:
            _free_u32(self.memos)
            self.memos = lltype.nullptr(_U32_ARRAY)
        if self.call_slot:
            _free_words(self.call_slot)
            self.call_slot = lltype.nullptr(_SIGNED_ARRAY)
        if self.app_table:
            _free_words(self.app_table)
            self.app_table = lltype.nullptr(_SIGNED_ARRAY)
        if self.app_args:
            _free_u32(self.app_args)
            self.app_args = lltype.nullptr(_U32_ARRAY)
        if self.apps_table:
            _free_words(self.apps_table)
            self.apps_table = lltype.nullptr(_SIGNED_ARRAY)
        if self.table:
            _free_words(self.table)
            self.table = lltype.nullptr(_SIGNED_ARRAY)

    def _grow_records(self):
        n = self.nrecs
        cap = self.cap * 2
        self.recs = _grow_u32_uninit(self.recs, n << 2, cap << 2)
        if self.rec_node:
            if self._rec_node_dirty:
                self.rec_node = _grow_u32(self.rec_node, n, cap)
            else:
                _free_u32(self.rec_node)
                self.rec_node = lltype.nullptr(_U32_ARRAY)
        self.memos = _grow_u32(self.memos, n * MEMO_SLOTS, cap * MEMO_SLOTS)
        self.call_slot = _grow_words(self.call_slot, n, cap)
        self.cap = cap

    def _forget(self):
        """Clear used slots in GC-managed side tables in place, avoiding
        re-allocating `leaves`/`leaf_decl`/`infos`/`names` on every epoch reset."""
        leaves = self.leaves
        leaf_decl = self.leaf_decl
        nleaves = self.nleaves
        i = 0
        while i < nleaves:
            leaves[i] = PROP
            leaf_decl[i] = None
            i += 1
        infos = self.infos
        ninfos = self.ninfos
        if len(infos) > 16384 and ninfos * 8 < len(infos):
            self.infos = _new_fixed_list(2048, None)
        else:
            i = 0
            while i < ninfos:
                infos[i] = None
                i += 1
        self.ninfos = 0
        nnames = self.nnames
        if nnames > 1:
            names = self.names
            if len(names) > 4096 and nnames * 8 < len(names):
                self.names = _new_fixed_list(256, Name.ANONYMOUS)
            else:
                i = 1
                while i < nnames:
                    names[i] = Name.ANONYMOUS
                    i += 1
            self.nnames = 1
            self._name_ids.clear()
        if self._proj_overflow:
            self._proj_overflow = []
        if self._bvar_leaves:
            self._bvar_leaves.clear()
        if self.nodes:
            self.nodes = []
        self._pe_params = None
        self._pe_clevels = None
        self.nrecs = 0
        self.napps = 0
        self.napps_multi = 0
        self.app_args_len = 0
        self.nother = 0
        self.nleaves = 0

    def reset(self):
        """
        Empty the arena for another declaration, keeping its memory:
        nearly every declaration is small, and allocating and growing
        an arena for each costs more than checking most of them does.
        What is cleared is what was used, not what there is room for.
        """
        n = self.nrecs
        keep_cap = _ARENA_KEEP_CAP if _ARENA_KEEP_CAP >= self.initial_cap else self.initial_cap
        if (self._app_limit == 0
                or self._other_limit == 0
                or self.cap > keep_cap
                or self.app_mask + 1 > keep_cap * 2
                or self.apps_mask + 1 > keep_cap * 2
                or self.app_args_cap > keep_cap * 4):
            self._free_records()
            self._alloc_records(keep_cap)
            self._call_epoch = 1
        else:
            self._clear_app_table(n)
            self._clear_apps_table(n)
            self._clear_table(n)
            _zero_u32(self.memos, n * MEMO_SLOTS)
            if self._rec_node_dirty:
                _zero_u32(self.rec_node, n)
                self._rec_node_dirty = False
            if self._call_epoch >= (1 << 22):
                _zero_words(self.call_slot, self.cap)
                self._call_epoch = 1
            else:
                self._call_epoch += 1
        if self._spine_cap > 16384:
            _free_u32(self._spine_buf)
            self._spine_buf = lltype.nullptr(_U32_ARRAY)
            self._spine_cap = 4096
            self._spine_buf = _alloc_u32_uninit(4096)
        self._spine_top = 0
        if self._subst_cap > 16384:
            _free_u32(self._subst_stack)
            self._subst_stack = lltype.nullptr(_U32_ARRAY)
            self._subst_cap = 4096
            self._subst_stack = _alloc_u32_uninit(4096)
        self._subst_top = 0
        self._reset_leaves()
        if self._bvar_max > 0:
            _zero_words(self._bvar_arr, self._bvar_max)
            self._bvar_max = 0
        self._fvar_uid.clear()
        self._content_head.clear()
        self._arena_gen = _next_cache_gen()
        if self._leaf_gen >= _CACHE_GEN_LIMIT:
            _zero_words(self._sort_val, _SORT_CACHE_SIZE)
            _zero_words(self._c0_val, _C0_CACHE_SIZE)
            _zero_words(self._c1_val, _C1_CACHE_SIZE)
            _zero_words(self._c2_val, _C2_CACHE_SIZE)
            _zero_words(self._lit_val, _LIT_CACHE_SIZE)
            self._leaf_gen = 1
        else:
            self._leaf_gen += 1
        self.clear_fvar_gens()
        self._clear_cs_state()
        self._dag_t_base_gen = 0
        self._clear_lgen_caches()
        self._inst_memo.clear()
        self._shift_memo.clear()
        self._bind_memo.clear()
        self._multi_memo.clear()
        if self._ctx_gens is not None:
            self._ctx_gens.clear()
        self._last_ctx_chain = 0
        self._last_ctx_gen = 0
        self._call_memo.clear()
        if self._expr_cache is not None:
            self._expr_cache.clear()
        self._forget()

    # ---- lifecycle -------------------------------------------------------

    def free(self):
        if self._freed:
            return
        self._freed = True
        self._free_records()
        if self._spine_buf:
            _free_u32(self._spine_buf)
            self._spine_buf = lltype.nullptr(_U32_ARRAY)
        if self._subst_stack:
            _free_u32(self._subst_stack)
            self._subst_stack = lltype.nullptr(_U32_ARRAY)
        if self._fvar_buf:
            _free_u32(self._fvar_buf)
            self._fvar_buf = lltype.nullptr(_U32_ARRAY)
        self._free_leaves()
        _free_words(self._bvar_arr)
        _free_words(self._lgen1_g)
        _free_words(self._lgen2_g)
        _free_words(self._lgenN_g)
        self._fvar_uid.free()
        self._content_head.free()
        self._inst_memo.free()
        self._shift_memo.free()
        self._bind_memo.free()
        self._multi_memo.free()
        if self._ctx_gens is not None:
            self._ctx_gens.free()
            self._ctx_gens = None
        self._last_ctx_chain = 0
        self._last_ctx_gen = 0
        self._call_memo.free()
        _free_words(self._sort_val)
        _free_words(self._c0_val)
        _free_words(self._c1_val)
        _free_words(self._c2_val)
        _free_words(self._lit_val)
        if self._dag_p:
            _free_words(self._dag_p)
            self._dag_p = lltype.nullptr(_SIGNED_ARRAY)
        if self._dag_t:
            _free_words(self._dag_t)
            self._dag_t = lltype.nullptr(_SIGNED_ARRAY)
        if self._dag_spine:
            _free_u32(self._dag_spine)
            self._dag_spine = lltype.nullptr(_U32_ARRAY)

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.free()

    # ---- record access ---------------------------------------------------

    @always_inline
    def kind(self, h):
        if is_leaf(h):
            return 0
        return _s32(self.recs[rec_index(h) << 2]) & _KIND_MASK

    @always_inline
    def field_a(self, h):
        return _s32(self.recs[(rec_index(h) << 2) + F_A])

    @always_inline
    def field_b(self, h):
        return _s32(self.recs[(rec_index(h) << 2) + F_B])

    @always_inline
    def proj_index(self, h):
        packed = _s32(self.recs[(rec_index(h) << 2) + F_B])
        if packed >= _PROJ_OVF_BASE:
            return self._proj_overflow[packed - _PROJ_OVF_BASE][1]
        return packed & _PROJ_MASK

    @always_inline
    def proj_index_from_packed(self, packed):
        if packed >= _PROJ_OVF_BASE:
            return self._proj_overflow[packed - _PROJ_OVF_BASE][1]
        return packed & _PROJ_MASK

    @always_inline
    def meta(self, h):
        if is_leaf(h):
            return _s32(self.leaf_meta[leaf_index(h)])
        return _s32(self.recs[rec_index(h) << 2]) >> 3

    @always_inline
    def loose_bvar_range(self, h):
        return self.meta(h) >> 1

    @always_inline
    def has_fvar(self, h):
        return (self.meta(h) & 1) != 0

    @always_inline
    def is_app(self, h):
        return (
            not is_leaf(h)
            and (_s32(self.recs[rec_index(h) << 2]) & _KIND_MASK) <= KIND_APPS
        )

    @always_inline
    def app_arity(self, h):
        if is_leaf(h):
            return 0
        base = rec_index(h) << 2
        k = _s32(self.recs[base]) & _KIND_MASK
        if k == KIND_APP:
            return 1
        if k == KIND_APPS:
            return _s32(self.recs[base + F_INFO]) & _INFO_MASK
        return 0

    @always_inline
    def info(self, h):
        return _s32(self.recs[(rec_index(h) << 2) + F_INFO]) & _INFO_MASK

    @always_inline
    def is_heavy(self, h):
        return (
            not is_leaf(h)
            and (_s32(self.recs[(rec_index(h) << 2) + F_INFO]) >> _SIZE_SHIFT) == _HEAVY_ENC
        )

    @always_inline
    def memo(self, h, slot):
        return _s32(self.memos[rec_index(h) * MEMO_SLOTS + slot])

    @always_inline
    def set_memo(self, h, slot, value):
        self.memos[rec_index(h) * MEMO_SLOTS + slot] = _u32(value)

    @always_inline
    def eqv_get(self, h):
        if is_leaf(h):
            return _s32(self.leaf_eqv[leaf_index(h)])
        return _s32(self.memos[rec_index(h) * MEMO_SLOTS + M_EQV])

    @always_inline
    def eqv_set(self, h, parent):
        if is_leaf(h):
            self.leaf_eqv[leaf_index(h)] = _u32(parent)
        else:
            self.memos[rec_index(h) * MEMO_SLOTS + M_EQV] = _u32(parent)

    def binder_of(self, h):
        """The `Binder` recorded for a lambda or forall record."""
        idx = self.info(h)
        if idx <= 0 or idx > self.ninfos:
            return _ANON_BINDER
        info = self.infos[idx - 1]
        return _ANON_BINDER if info is None else info.get_binder()

    def name_of(self, h):
        """The `Name` recorded for a projection or let record."""
        return self.names[self.info(h)]

    def leaf(self, h):
        """The `Expr` a leaf handle names."""
        return self.leaves[leaf_index(h)]

    @always_inline
    def bvar_id(self, h):
        """The de Bruijn index of a bound-variable leaf, else -1."""
        if not is_leaf(h):
            return -1
        m = _s32(self.leaf_meta[leaf_index(h)])
        return (m >> 1) - 1 if m > 1 else -1

    @dont_inline
    def _grow_fvar_buf(self, need):
        old_cap = self._fvar_buf_cap
        cap = old_cap * 2
        while cap < need:
            cap *= 2
        self._fvar_buf = _grow_u32_uninit(self._fvar_buf, old_cap, cap)
        self._fvar_buf_cap = cap
        return self._fvar_buf

    def _info_index(self, binder):
        i = self.ninfos
        if i == len(self.infos):
            self.infos = _grow_fixed_list(self.infos, i, None)
        self.infos[i] = binder
        self.ninfos = i + 1
        # 1-based so `0` unambiguously means `_NO_INFO` (anonymous binder).
        return i + 1

    def _name_index(self, name):
        if name.is_anonymous():
            return 0
        i = self._name_ids.get(name, -1)
        if i >= 0:
            return i
        i = self.nnames
        if i == len(self.names):
            self.names = _grow_fixed_list(self.names, i, Name.ANONYMOUS)
        self.names[i] = name
        self.nnames = i + 1
        self._name_ids[name] = i
        return i


_install_const_leaf_probes(ExprArena)
_install_inst_eq_family(ExprArena)
_install_import_dag_subst(ExprArena)
_install_inst_family(ExprArena)
_install_bind_fvar_family(ExprArena)
