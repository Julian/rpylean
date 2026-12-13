"""
`ExprArena`: packed raw-memory `Expr` scratchpad, hash-consing tables, leaf
table, parallel SoA memo arrays, and `Expr <-> ExprId` boundary mixins.
"""

from rpython.rlib.debug import make_sure_not_resized
from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    try_inline,
    import_from_mixin,
)
from rpython.rlib.rarithmetic import intmask, r_uint
from rpython.rtyper.lltypesystem import lltype

from rpylean._objects._names import _next_cache_gen
from rpylean.objects import (
    Name,
    PROP,
    name_dict,
)

from rpylean._kernel._import import _ImportMixin
from rpylean._kernel._import_dag import (
    _ImportDagMixin,
    _install_import_dag_subst,
)
from rpylean._kernel._ll import (
    F_A,
    F_B,
    F_INFO,
    IntMap,
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PAIR,
    KIND_PROJ,
    MEMO_SLOTS,
    M_EQV,
    SubstMemo,
    U32Map,
    _ANON_BINDER,
    _APP_PACK_LIMIT,
    _APP_SLOT_MASK,
    _BVAR_ARR_LEN,
    _HEAVY_ENC,
    _I32_ARRAY,
    _INFO_MASK,
    _KIND_MASK,
    _LGEN_SIZE,
    _NO_INFO,
    _OTHER_PACK_LIMIT,
    _OTHER_SLOT_MASK,
    _PROJ_MASK,
    _PROJ_OVF_BASE,
    _PROJ_OVF_NAME,
    _PROJ_SHIFT,
    _SIGNED_ARRAY,
    _SIZE_SHIFT,
    _ARENA_KEEP_CAP,
    _TABLE_SLOT_MASK,
    _TABLE_TAG_MASK,
    _U32_ARRAY,
    _WARM_MAX_LEAVES,
    _alloc_i32,
    _alloc_u32,
    _alloc_u32_uninit,
    _alloc_words,
    _free_i32,
    _free_u32,
    _free_words,
    _grow_u32,
    _grow_u32_uninit,
    _grow_words,
    _hash_rec,
    _s32,
    _spread,
    _u32,
    _zero_i32,
    _zero_u32,
    _zero_words,
    is_leaf,
    leaf_index,
    rec_id,
    rec_index,
)
from rpylean._kernel._leaves import (
    _C0_CACHE_SIZE,
    _C1_CACHE_SIZE,
    _C2_CACHE_SIZE,
    _LIT_CACHE_SIZE,
    _SORT_CACHE_SIZE,
    _LeavesMixin,
    _install_const_leaf_probes,
)
from rpylean._kernel._pateq import (
    _PatEqMixin,
    _install_inst_eq_family,
)
from rpylean._kernel._subst import (
    _SubstMixin,
    _install_bind_fvar_family,
    _install_inst_family,
)


@always_inline
def _spread_app(k):
    """Single-multiply hash for 42-bit packed `(fn << 21) | arg` keys."""
    x = r_uint(k) * r_uint(0xbf58476d1ce4e5b9)
    return intmask(x ^ (x >> 27))


@always_inline
def _hash_apps(head, buf, start, n):
    """64-bit hash for a flat-spine `KIND_APPS(head, buf[start:start+n])`."""
    if n == 2:
        x = (r_uint(head) * r_uint(0x9e3779b97f4a7c15)) ^ (
            (r_uint(_s32(buf[start])) << 32) | r_uint(_s32(buf[start + 1]))
        )
        x *= r_uint(0xbf58476d1ce4e5b9)
    elif n == 3:
        x = (r_uint(head) * r_uint(0x9e3779b97f4a7c15)) ^ (
            (r_uint(_s32(buf[start])) << 32) | r_uint(_s32(buf[start + 1]))
        )
        x = (x * r_uint(0xbf58476d1ce4e5b9)) ^ r_uint(_s32(buf[start + 2]))
        x *= r_uint(0x94d049bb133111eb)
    else:
        x = (r_uint(head) * r_uint(0x9e3779b97f4a7c15)) ^ r_uint(n)
        k = 0
        limit = n - 1
        while k < limit:
            pair = (
                (r_uint(_s32(buf[start + k])) << 32)
                | r_uint(_s32(buf[start + k + 1]))
            )
            x = (x ^ pair) * r_uint(0xbf58476d1ce4e5b9)
            k += 2
        if k < n:
            x = (x ^ r_uint(_s32(buf[start + k]))) * r_uint(0x94d049bb133111eb)
    x ^= x >> 32
    return intmask(x)


class ExprArena(object):
    """
    The record arena for one declaration's check: records, the consing
    table over them, the leaf table, and the memoised boundary to and
    from `Expr` in both directions.
    """

    _attrs_ = [
        # Core arena records & hash-consing tables (ExprArena)
        'recs', 'memos', 'nrecs', 'cap',
        'app_table', 'app_mask', 'napps', '_app_limit', 'app_wide', 'app_wide_mask',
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
        '_arena_gen', '_freed', 'initial_cap',
        # Substitution & binder shifting (_SubstMixin)
        '_subst_stack', '_subst_cap', '_subst_top',
        '_inst_memo', '_shift_memo', '_bind_memo', '_multi_memo',
        '_call_memo', '_bind_lo', '_bind_span', '_inst_all_closed',
        # Pattern equality matching (_PatEqMixin)
        '_pe_params', '_pe_clevels',
        # AST import/export & COW caches (_ImportMixin)
        '_fvar_buf', '_fvar_buf_cap', '_fvar_nf',
        '_fvar_gens', '_fvar_gens_len', '_fvar_base_gen',
        '_cs_gens', '_cs_gens_len',
        '_cs_params', '_cs_clevels', '_cs_has_lp',
        '_cs_base', '_cs_m',
        '_lgen1_p', '_lgen1_l', '_lgen1_g', '_lgen1_dirty',
        '_lgen2_p0', '_lgen2_p1', '_lgen2_l0', '_lgen2_l1', '_lgen2_g', '_lgen2_dirty',
        '_lgenN_p', '_lgenN_l', '_lgenN_g', '_lgenN_dirty',
        'rec_node', '_rec_node_dirty', 'nodes', 'record_nodes',
        '_expr_cache',
        # Direct FlatDAG import caches & spine (_ImportDagMixin)
        '_dag_p', '_dag_t',
        '_dag_spine', '_dag_spine_cap', '_dag_spine_len',
    ]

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
        #: Unique generation tag stamping `Expr._cache` for this arena epoch.
        self._arena_gen = _next_cache_gen()
        self._fvar_buf_cap = 64
        self._fvar_buf = _alloc_u32_uninit(self._fvar_buf_cap)
        self._fvar_nf = 0
        self._fvar_gens = [0] * 64
        self._fvar_gens_len = 0
        self._fvar_base_gen = 0
        self._cs_gens = [0] * 64
        self._cs_gens_len = 0
        self._cs_params = None
        self._cs_clevels = None
        self._cs_has_lp = False
        self._cs_base = 0
        self._cs_m = 0
        self._pe_params = None
        self._pe_clevels = None
        #: Direct-mapped per-epoch level-substitution generation caches so
        #: polymorphic DAG subterms shared across declarations at the same
        #: concrete universe levels reuse `Expr._cache` hits.
        lgen1_p = [None] * _LGEN_SIZE
        lgen1_l = [None] * _LGEN_SIZE
        make_sure_not_resized(lgen1_p)
        make_sure_not_resized(lgen1_l)
        self._lgen1_p = lgen1_p
        self._lgen1_l = lgen1_l
        self._lgen1_g = _alloc_words(_LGEN_SIZE)
        self._lgen1_dirty = False
        lgen2_p0 = [None] * _LGEN_SIZE
        lgen2_p1 = [None] * _LGEN_SIZE
        lgen2_l0 = [None] * _LGEN_SIZE
        lgen2_l1 = [None] * _LGEN_SIZE
        make_sure_not_resized(lgen2_p0)
        make_sure_not_resized(lgen2_p1)
        make_sure_not_resized(lgen2_l0)
        make_sure_not_resized(lgen2_l1)
        self._lgen2_p0 = lgen2_p0
        self._lgen2_p1 = lgen2_p1
        self._lgen2_l0 = lgen2_l0
        self._lgen2_l1 = lgen2_l1
        self._lgen2_g = _alloc_words(_LGEN_SIZE)
        self._lgen2_dirty = False
        lgenN_p = [None] * _LGEN_SIZE
        lgenN_l = [None] * _LGEN_SIZE
        make_sure_not_resized(lgenN_p)
        make_sure_not_resized(lgenN_l)
        self._lgenN_p = lgenN_p
        self._lgenN_l = lgenN_l
        self._lgenN_g = _alloc_words(_LGEN_SIZE)
        self._lgenN_dirty = False
        self.record_nodes = True
        self._inst_memo = SubstMemo(1 << 12)
        self._shift_memo = SubstMemo(1 << 10)
        self._bind_memo = SubstMemo(1 << 10)
        self._multi_memo = SubstMemo(1 << 11)
        #: Scratch memo for rare multi-depth collisions in one-shot substitutions.
        self._call_memo = IntMap(1 << 11, keep_cap=1 << 14)
        self._freed = False
        self.nrecs = 0
        self.napps = 0
        self.napps_multi = 0
        self.app_args_len = 0
        self.nother = 0
        self.nleaves = 0
        leaves = [PROP] * self.leaf_cap
        leaf_decl = [None] * self.leaf_cap
        make_sure_not_resized(leaves)
        make_sure_not_resized(leaf_decl)
        self.leaves = leaves
        self.leaf_decl = leaf_decl
        #: Binder infos (`Binder`s, for the name and style) and
        #: `Name`s (for projections and lets), by `F_INFO` index.
        infos = [None] * 1024
        make_sure_not_resized(infos)
        self.infos = infos
        self.ninfos = 0
        names = [Name.ANONYMOUS] * 64
        make_sure_not_resized(names)
        self.names = names
        # Slot 0 is reserved for `Name.ANONYMOUS` so warm-mode `KIND_LET`
        # records can store `info=0` without consuming fast `_PROJ_OVF_NAME` IDs.
        self.nnames = 1
        self._name_ids = name_dict()
        self._proj_overflow = []
        self._bvar_leaves = {}
        self.nodes = []
        self._expr_cache = None
        sort_lvl = [None] * _SORT_CACHE_SIZE
        make_sure_not_resized(sort_lvl)
        self._sort_lvl = sort_lvl
        self._sort_val = _alloc_words(_SORT_CACHE_SIZE)
        c0_name = [None] * _C0_CACHE_SIZE
        make_sure_not_resized(c0_name)
        self._c0_name = c0_name
        self._c0_val = _alloc_words(_C0_CACHE_SIZE)
        c1_name = [None] * _C1_CACHE_SIZE
        c1_l0 = [None] * _C1_CACHE_SIZE
        make_sure_not_resized(c1_name)
        make_sure_not_resized(c1_l0)
        self._c1_name = c1_name
        self._c1_l0 = c1_l0
        self._c1_val = _alloc_words(_C1_CACHE_SIZE)
        c2_name = [None] * _C2_CACHE_SIZE
        c2_l0 = [None] * _C2_CACHE_SIZE
        c2_l1 = [None] * _C2_CACHE_SIZE
        make_sure_not_resized(c2_name)
        make_sure_not_resized(c2_l0)
        make_sure_not_resized(c2_l1)
        self._c2_name = c2_name
        self._c2_l0 = c2_l0
        self._c2_l1 = c2_l1
        self._c2_val = _alloc_words(_C2_CACHE_SIZE)
        lit_obj = [None] * _LIT_CACHE_SIZE
        make_sure_not_resized(lit_obj)
        self._lit_obj = lit_obj
        self._lit_val = _alloc_words(_LIT_CACHE_SIZE)
        self._dag_p = lltype.nullptr(_SIGNED_ARRAY)
        self._dag_t = lltype.nullptr(_SIGNED_ARRAY)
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
        #: promoted to interleaved 16-byte `app_wide` if handles exceed 2^21.
        app_cap = cap >> 1
        if app_cap < 64:
            app_cap = 64
        self.app_table = _alloc_words(app_cap)
        self.app_mask = app_cap - 1
        self._app_limit = _APP_PACK_LIMIT
        self.app_wide = lltype.nullptr(_SIGNED_ARRAY)
        self.app_wide_mask = 0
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
        if self.app_wide:
            _free_words(self.app_wide)
            self.app_wide = lltype.nullptr(_SIGNED_ARRAY)
        if self.app_args:
            _free_u32(self.app_args)
            self.app_args = lltype.nullptr(_U32_ARRAY)
        if self.apps_table:
            _free_words(self.apps_table)
            self.apps_table = lltype.nullptr(_SIGNED_ARRAY)
        if self.table:
            _free_words(self.table)
            self.table = lltype.nullptr(_SIGNED_ARRAY)

    def _alloc_leaves(self, cap):
        self.leaf_cap = cap
        self.leaf_meta = _alloc_u32_uninit(cap)
        self.leaf_whnf = _alloc_u32(cap)
        self.leaf_infer = _alloc_u32(cap)
        self.leaf_checked = _alloc_u32(cap)
        self.leaf_delta = _alloc_i32(cap)
        self.leaf_delta_body = _alloc_words(cap)
        self.leaf_next = _alloc_u32(cap)
        self.leaf_eqv = _alloc_u32(cap)
        self.leaf_head_kind = _alloc_u32(cap)
        self.leaf_prop_mask = _alloc_words(cap)

    def _free_leaves(self):
        if self.leaf_meta:
            _free_u32(self.leaf_meta)
            self.leaf_meta = lltype.nullptr(_U32_ARRAY)
        if self.leaf_whnf:
            _free_u32(self.leaf_whnf)
            self.leaf_whnf = lltype.nullptr(_U32_ARRAY)
        if self.leaf_infer:
            _free_u32(self.leaf_infer)
            self.leaf_infer = lltype.nullptr(_U32_ARRAY)
        if self.leaf_checked:
            _free_u32(self.leaf_checked)
            self.leaf_checked = lltype.nullptr(_U32_ARRAY)
        if self.leaf_delta:
            _free_i32(self.leaf_delta)
            self.leaf_delta = lltype.nullptr(_I32_ARRAY)
        if self.leaf_delta_body:
            _free_words(self.leaf_delta_body)
            self.leaf_delta_body = lltype.nullptr(_SIGNED_ARRAY)
        if self.leaf_next:
            _free_u32(self.leaf_next)
            self.leaf_next = lltype.nullptr(_U32_ARRAY)
        if self.leaf_eqv:
            _free_u32(self.leaf_eqv)
            self.leaf_eqv = lltype.nullptr(_U32_ARRAY)
        if self.leaf_head_kind:
            _free_u32(self.leaf_head_kind)
            self.leaf_head_kind = lltype.nullptr(_U32_ARRAY)
        if self.leaf_prop_mask:
            _free_words(self.leaf_prop_mask)
            self.leaf_prop_mask = lltype.nullptr(_SIGNED_ARRAY)
        self.leaf_cap = 0

    def _shrink_leaves(self, cap):
        self._free_leaves()
        self._alloc_leaves(cap)
        leaves = [PROP] * cap
        leaf_decl = [None] * cap
        make_sure_not_resized(leaves)
        make_sure_not_resized(leaf_decl)
        self.leaves = leaves
        self.leaf_decl = leaf_decl
        self.nleaves = 0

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
            new_infos = [None] * 2048
            make_sure_not_resized(new_infos)
            self.infos = new_infos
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
                new_names = [Name.ANONYMOUS] * 256
                make_sure_not_resized(new_names)
                self.names = new_names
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
        leaves = self.nleaves
        if self.leaf_cap > _WARM_MAX_LEAVES:
            self._shrink_leaves(16384)
        elif self.leaf_cap > 16384 and leaves * 8 < self.leaf_cap:
            self._shrink_leaves(2048)
        else:
            _zero_u32(self.leaf_whnf, leaves)
            _zero_u32(self.leaf_infer, leaves)
            _zero_u32(self.leaf_checked, leaves)
            _zero_i32(self.leaf_delta, leaves)
            _zero_words(self.leaf_delta_body, leaves)
            _zero_u32(self.leaf_next, leaves)
            _zero_u32(self.leaf_eqv, leaves)
            _zero_u32(self.leaf_head_kind, leaves)
            _zero_words(self.leaf_prop_mask, leaves)
        if self._bvar_max > 0:
            _zero_words(self._bvar_arr, self._bvar_max)
            self._bvar_max = 0
        self._fvar_uid.clear()
        self._content_head.clear()
        self._arena_gen = _next_cache_gen()
        self.clear_fvar_gens()
        self._clear_cs_state()
        if self._lgen1_dirty:
            p = self._lgen1_p
            l = self._lgen1_l
            i = 0
            while i < _LGEN_SIZE:
                p[i] = None
                l[i] = None
                i += 1
            self._lgen1_dirty = False
        if self._lgen2_dirty:
            p0 = self._lgen2_p0
            p1 = self._lgen2_p1
            l0 = self._lgen2_l0
            l1 = self._lgen2_l1
            i = 0
            while i < _LGEN_SIZE:
                p0[i] = None
                p1[i] = None
                l0[i] = None
                l1[i] = None
                i += 1
            self._lgen2_dirty = False
        if self._lgenN_dirty:
            pn = self._lgenN_p
            ln = self._lgenN_l
            i = 0
            while i < _LGEN_SIZE:
                pn[i] = None
                ln[i] = None
                i += 1
            self._lgenN_dirty = False
        self._inst_memo.clear()
        self._shift_memo.clear()
        self._bind_memo.clear()
        self._multi_memo.clear()
        self._call_memo.clear()
        if self._expr_cache is not None:
            self._expr_cache.clear()
        self._forget()

    def _clear_app_table(self, n):
        app_table = self.app_table
        amask = self.app_mask
        if self.napps * 16 > amask:
            _zero_words(app_table, amask + 1)
            return
        recs = self.recs
        idx = n - 1
        while idx >= 0:
            base = idx << 2
            if (_s32(recs[base]) & _KIND_MASK) == KIND_APP:
                pair = (_s32(recs[base + F_A]) << 21) | _s32(recs[base + F_B])
                expected = (pair << 21) | (idx + 1)
                i = _spread_app(pair) & amask
                while app_table[i] != expected:
                    i = (i + 1) & amask
                app_table[i] = 0
            idx -= 1

    def _clear_apps_table(self, n):
        if self.napps_multi == 0:
            return
        apps_table = self.apps_table
        amask = self.apps_mask
        if self.napps_multi * 16 > amask:
            _zero_words(apps_table, amask + 1)
            return
        recs = self.recs
        app_args = self.app_args
        idx = n - 1
        while idx >= 0:
            base = idx << 2
            if (_s32(recs[base]) & _KIND_MASK) == KIND_APPS:
                head = _s32(recs[base + F_A])
                off = _s32(recs[base + F_B])
                arity = _s32(recs[base + F_INFO]) & _INFO_MASK
                h64 = _hash_apps(head, app_args, off, arity)
                expected = (((h64 >> 32) & _TABLE_TAG_MASK) << 32) | (idx + 1)
                i = h64 & amask
                while apps_table[i] != expected:
                    i = (i + 1) & amask
                apps_table[i] = 0
            idx -= 1

    def _clear_table(self, n):
        table = self.table
        tmask = self.tmask
        if self.nother * 16 > tmask:
            _zero_words(table, tmask + 1)
            return
        recs = self.recs
        idx = n - 1
        while idx >= 0:
            base = idx << 2
            kind = _s32(recs[base]) & _KIND_MASK
            if kind > KIND_APPS:
                key = (
                    (kind << 40)
                    | (_s32(recs[base + F_A]) << 20)
                    | _s32(recs[base + F_B])
                )
                expected = (key << 20) | (idx + 1)
                i = _spread(key) & tmask
                while table[i] != expected:
                    i = (i + 1) & tmask
                table[i] = 0
            idx -= 1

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

    # ---- consing ---------------------------------------------------------

    @always_inline
    def _meta_for(self, kind, a, b):
        if kind == KIND_APP or kind == KIND_PAIR:
            ma = self.meta(a)
            mb = self.meta(b)
            la = ma & ~1
            lb = mb & ~1
            return (la if la > lb else lb) | ((ma | mb) & 1)
        if kind == KIND_LAMBDA or kind == KIND_FORALL:
            la = self.loose_bvar_range(a)
            lb = self.loose_bvar_range(b) - 1
            if lb < 0:
                lb = 0
            loose = la if la > lb else lb
            fvar = self.has_fvar(a) or self.has_fvar(b)
            return (loose << 1) | (1 if fvar else 0)
        if kind == KIND_PROJ:
            return self.meta(a)
        assert kind == KIND_LET
        la = self.loose_bvar_range(a)
        lv = self.loose_bvar_range(self.field_a(b))
        lb = self.loose_bvar_range(self.field_b(b)) - 1
        if lb < 0:
            lb = 0
        loose = la
        if lv > loose:
            loose = lv
        if lb > loose:
            loose = lb
        fvar = self.has_fvar(a) or self.has_fvar(b)
        return (loose << 1) | (1 if fvar else 0)

    @try_inline
    def _cons_app_fast(self, fn, arg):
        """Inlineable fast path of `cons_app` for 1-arg applications; flattens
        automatically into `KIND_APPS` if ``fn`` is already an application."""
        if not is_leaf(fn):
            if (_s32(self.recs[rec_index(fn) << 2]) & _KIND_MASK) <= KIND_APPS:
                return self._cons_app_extend(fn, arg)
        if (fn | arg) >= self._app_limit:
            return self._cons_app_wide(fn, arg)
        pair = (fn << 21) | arg
        app_table = self.app_table
        amask = self.app_mask
        i = _spread_app(pair) & amask
        while True:
            entry = app_table[i]
            if (entry >> 21) == pair:
                return (entry & _APP_SLOT_MASK) << 1
            if entry == 0:
                return self._cons_app_miss(fn, arg, pair, i)
            i = (i + 1) & amask

    def cons_app(self, fn, arg):
        """Canonical application of ``fn`` to ``arg``: 1-arg `KIND_APP` in
        `app_table` when ``fn`` is non-application, or flattened `KIND_APPS`
        when ``fn`` is already `KIND_APP`/`KIND_APPS`."""
        if not is_leaf(fn):
            if (_s32(self.recs[rec_index(fn) << 2]) & _KIND_MASK) <= KIND_APPS:
                return self._cons_app_extend(fn, arg)
        if (fn | arg) >= self._app_limit:
            return self._cons_app_wide(fn, arg)
        pair = (fn << 21) | arg
        app_table = self.app_table
        amask = self.app_mask
        i = _spread_app(pair) & amask
        while True:
            entry = app_table[i]
            if (entry >> 21) == pair:
                return (entry & _APP_SLOT_MASK) << 1
            if entry == 0:
                return self._cons_app_miss(fn, arg, pair, i)
            i = (i + 1) & amask

    @dont_inline
    def _cons_app_extend(self, fn, arg):
        """Flatten ``cons_app(fn, arg)`` when ``fn`` is `KIND_APP` or `KIND_APPS`."""
        fbase = rec_index(fn) << 2
        fk = _s32(self.recs[fbase]) & _KIND_MASK
        head = _s32(self.recs[fbase + F_A])
        smark = self._spine_top
        if fk == KIND_APP:
            self.ensure_spine_room(2)
            buf = self._spine_buf
            buf[smark] = _u32(arg)
            buf[smark + 1] = self.recs[fbase + F_B]
            self._spine_top = smark + 2
            res = self._cons_apps_flat(head, buf, smark, 2)
            self._spine_top = smark
            return res
        assert fk == KIND_APPS
        off = _s32(self.recs[fbase + F_B])
        n = _s32(self.recs[fbase + F_INFO]) & _INFO_MASK
        self.ensure_spine_room(n + 1)
        buf = self._spine_buf
        buf[smark] = _u32(arg)
        app_args = self.app_args
        k = 0
        while k < n:
            buf[smark + 1 + k] = app_args[off + k]
            k += 1
        self._spine_top = smark + n + 1
        res = self._cons_apps_flat(head, buf, smark, n + 1)
        self._spine_top = smark
        return res

    def cons_apps_buf(self, head, buf, start, n):
        """Canonical application of ``head`` to ``n`` arguments stored reversed
        in ``buf[start : start + n]`` (`buf[start]` = last arg, `buf[start+n-1]`
        = first arg)."""
        if n <= 0:
            return head
        if n == 1:
            return self.cons_app(head, _s32(buf[start]))
        if not is_leaf(head):
            hbase = rec_index(head) << 2
            hk = _s32(self.recs[hbase]) & _KIND_MASK
            if hk <= KIND_APPS:
                return self._cons_apps_flatten_head(head, hbase, hk, buf, start, n)
        return self._cons_apps_flat(head, buf, start, n)

    @dont_inline
    def _cons_apps_flatten_head(self, head, hbase, hk, buf, start, n):
        real_head = _s32(self.recs[hbase + F_A])
        smark = self._spine_top
        if hk == KIND_APP:
            total = n + 1
            same_buf = (buf == self._spine_buf)
            self.ensure_spine_room(total)
            dst = self._spine_buf
            src = dst if same_buf else buf
            k = 0
            while k < n:
                dst[smark + k] = src[start + k]
                k += 1
            dst[smark + n] = self.recs[hbase + F_B]
            self._spine_top = smark + total
            res = self._cons_apps_flat(real_head, dst, smark, total)
            self._spine_top = smark
            return res
        off = _s32(self.recs[hbase + F_B])
        hn = _s32(self.recs[hbase + F_INFO]) & _INFO_MASK
        total = n + hn
        same_buf = (buf == self._spine_buf)
        self.ensure_spine_room(total)
        dst = self._spine_buf
        src = dst if same_buf else buf
        k = 0
        while k < n:
            dst[smark + k] = src[start + k]
            k += 1
        app_args = self.app_args
        k = 0
        while k < hn:
            dst[smark + n + k] = app_args[off + k]
            k += 1
        self._spine_top = smark + total
        res = self._cons_apps_flat(real_head, dst, smark, total)
        self._spine_top = smark
        return res

    @try_inline
    def _cons_apps_flat(self, head, buf, start, n):
        """Hash-cons a canonical `KIND_APPS` (`n >= 2`, ``head`` non-app) from
        reversed args ``buf[start : start + n]``."""
        h64 = _hash_apps(head, buf, start, n)
        tag = (h64 >> 32) & _TABLE_TAG_MASK
        apps_table = self.apps_table
        amask = self.apps_mask
        recs = self.recs
        app_args = self.app_args
        i = h64 & amask
        while True:
            entry = apps_table[i]
            if entry == 0:
                return self._cons_apps_miss(head, buf, start, n, tag, i)
            if ((entry >> 32) & _TABLE_TAG_MASK) == tag:
                ri = (entry & _TABLE_SLOT_MASK) - 1
                base = ri << 2
                if (_s32(recs[base + F_A]) == head
                        and (_s32(recs[base + F_INFO]) & _INFO_MASK) == n):
                    off = _s32(recs[base + F_B])
                    if n == 2:
                        if (_s32(app_args[off]) == _s32(buf[start])
                                and _s32(app_args[off + 1]) == _s32(buf[start + 1])):
                            return rec_id(ri)
                    elif n == 3:
                        if (_s32(app_args[off]) == _s32(buf[start])
                                and _s32(app_args[off + 1]) == _s32(buf[start + 1])
                                and _s32(app_args[off + 2]) == _s32(buf[start + 2])):
                            return rec_id(ri)
                    else:
                        k = 0
                        while k < n:
                            if _s32(app_args[off + k]) != _s32(buf[start + k]):
                                break
                            k += 1
                        if k == n:
                            return rec_id(ri)
            i = (i + 1) & amask

    @dont_inline
    def _grow_app_args(self, need):
        old_cap = self.app_args_cap
        cap = old_cap * 2
        while cap < need:
            cap *= 2
        self.app_args = _grow_u32_uninit(self.app_args, self.app_args_len, cap)
        self.app_args_cap = cap
        return self.app_args

    @dont_inline
    def _rehash_apps_multi(self, ret=0):
        if self.apps_table:
            _free_words(self.apps_table)
            self.apps_table = lltype.nullptr(_SIGNED_ARRAY)
        cap = (self.apps_mask + 1) * 2
        apps_table = _alloc_words(cap)
        amask = cap - 1
        self.apps_table = apps_table
        self.apps_mask = amask
        recs = self.recs
        app_args = self.app_args
        idx = 0
        n = self.nrecs
        while idx < n:
            base = idx << 2
            if (_s32(recs[base]) & _KIND_MASK) == KIND_APPS:
                head = _s32(recs[base + F_A])
                off = _s32(recs[base + F_B])
                arity = _s32(recs[base + F_INFO]) & _INFO_MASK
                h64 = _hash_apps(head, app_args, off, arity)
                i = h64 & amask
                while apps_table[i] != 0:
                    i = (i + 1) & amask
                apps_table[i] = (((h64 >> 32) & _TABLE_TAG_MASK) << 32) | (idx + 1)
            idx += 1
        return ret

    @dont_inline
    def _cons_apps_miss(self, head, buf, start, n, tag, i):
        idx = self.nrecs
        if idx == self.cap:
            self._grow_records()
        recs = self.recs
        leaf_meta = self.leaf_meta
        if is_leaf(head):
            mh = _s32(leaf_meta[leaf_index(head)])
            sz = 0
        else:
            hbase = rec_index(head) << 2
            mh = _s32(recs[hbase]) >> 3
            sz = _s32(recs[hbase + F_INFO]) >> _SIZE_SHIFT
        max_meta = mh
        fv_bit = mh
        off = self.app_args_len
        if off + n > self.app_args_cap:
            same_buf = (buf == self.app_args)
            app_args = self._grow_app_args(off + n)
            if same_buf:
                buf = app_args
        else:
            app_args = self.app_args
        k = 0
        while k < n:
            ah = _s32(buf[start + k])
            app_args[off + k] = _u32(ah)
            if is_leaf(ah):
                ma = _s32(leaf_meta[leaf_index(ah)])
            else:
                abase = rec_index(ah) << 2
                ma = _s32(recs[abase]) >> 3
                sz += _s32(recs[abase + F_INFO]) >> _SIZE_SHIFT
            if ma > max_meta:
                max_meta = ma
            fv_bit |= ma
            k += 1
        self.app_args_len = off + n
        sz += n * 2
        if sz > _HEAVY_ENC:
            sz = _HEAVY_ENC
        meta = (max_meta & ~1) | (fv_bit & 1)
        base = idx << 2
        recs[base] = _u32((meta << 3) | KIND_APPS)
        recs[base + F_A] = _u32(head)
        recs[base + F_B] = _u32(off)
        recs[base + F_INFO] = _u32((sz << _SIZE_SHIFT) | n)
        self.nrecs = idx + 1
        nm = self.napps_multi + 1
        self.napps_multi = nm
        h = rec_id(idx)
        if nm * 2 > self.apps_mask + 1:
            return self._rehash_apps_multi(h)
        self.apps_table[i] = (tag << 32) | (idx + 1)
        return h

    @dont_inline
    def _cons_app_miss(self, fn, arg, pair, i):
        idx = self.nrecs
        if idx == self.cap or idx + 1 >= _APP_PACK_LIMIT:
            return self._cons_app_wide(fn, arg)
        recs = self.recs
        if is_leaf(fn):
            ma = _s32(self.leaf_meta[leaf_index(fn)])
            ea = 0
        else:
            fbase = rec_index(fn) << 2
            ma = _s32(recs[fbase]) >> 3
            ea = _s32(recs[fbase + F_INFO]) >> _SIZE_SHIFT
        if is_leaf(arg):
            mb = _s32(self.leaf_meta[leaf_index(arg)])
            eb = 0
        else:
            abase = rec_index(arg) << 2
            mb = _s32(recs[abase]) >> 3
            eb = _s32(recs[abase + F_INFO]) >> _SIZE_SHIFT
        la = ma & ~1
        lb = mb & ~1
        meta = (la if la > lb else lb) | ((ma | mb) & 1)
        sz = ea + eb + 2
        if sz > _HEAVY_ENC:
            sz = _HEAVY_ENC
        base = idx << 2
        recs[base] = _u32((meta << 3) | KIND_APP)
        recs[base + F_A] = _u32(fn)
        recs[base + F_B] = _u32(arg)
        recs[base + F_INFO] = _u32(sz << _SIZE_SHIFT)
        self.nrecs = idx + 1
        napps = self.napps + 1
        self.napps = napps
        h = rec_id(idx)
        if napps * 2 > self.app_mask + 1:
            return self._rehash_apps(h)
        self.app_table[i] = (pair << 21) | (idx + 1)
        return h

    @dont_inline
    def _rebuild_app_wide(self, wcap):
        app_wide = _alloc_words(wcap << 1)
        wmask = wcap - 1
        recs = self.recs
        idx = 0
        n = self.nrecs
        while idx < n:
            base = idx << 2
            if (_s32(recs[base]) & _KIND_MASK) == KIND_APP:
                key = (_s32(recs[base + F_A]) << 32) | _s32(recs[base + F_B])
                i = _spread(key) & wmask
                while app_wide[i << 1] != 0:
                    i = (i + 1) & wmask
                p = i << 1
                app_wide[p] = key
                app_wide[p + 1] = rec_id(idx)
            idx += 1
        self.app_wide = app_wide
        self.app_wide_mask = wmask

    @dont_inline
    def _promote_apps_to_wide(self):
        wcap = self.app_mask + 1
        while wcap < self.napps * 2 + 2:
            wcap *= 2
        self._rebuild_app_wide(wcap)
        _free_words(self.app_table)
        self.app_table = lltype.nullptr(_SIGNED_ARRAY)
        self.app_mask = 0
        self._app_limit = 0

    @dont_inline
    def _rehash_app_wide(self):
        if self.app_wide:
            _free_words(self.app_wide)
            self.app_wide = lltype.nullptr(_SIGNED_ARRAY)
        self._rebuild_app_wide((self.app_wide_mask + 1) * 2)

    @dont_inline
    def _cons_app_wide(self, fn, arg):
        if (self.nrecs == self.cap
                and self.nrecs + 1 < _APP_PACK_LIMIT
                and (fn | arg) < self._app_limit):
            self._grow_records()
            return self.cons_app(fn, arg)
        if self._app_limit != 0:
            self._promote_apps_to_wide()
        key = (fn << 32) | arg
        app_wide = self.app_wide
        wmask = self.app_wide_mask
        i = _spread(key) & wmask
        while True:
            p = i << 1
            k = app_wide[p]
            if k == key:
                return app_wide[p + 1]
            if k == 0:
                break
            i = (i + 1) & wmask
        idx = self.nrecs
        if idx == self.cap:
            self._grow_records()
        recs = self.recs
        if is_leaf(fn):
            ma = _s32(self.leaf_meta[leaf_index(fn)])
            ea = 0
        else:
            fbase = rec_index(fn) << 2
            ma = _s32(recs[fbase]) >> 3
            ea = _s32(recs[fbase + F_INFO]) >> _SIZE_SHIFT
        if is_leaf(arg):
            mb = _s32(self.leaf_meta[leaf_index(arg)])
            eb = 0
        else:
            abase = rec_index(arg) << 2
            mb = _s32(recs[abase]) >> 3
            eb = _s32(recs[abase + F_INFO]) >> _SIZE_SHIFT
        la = ma & ~1
        lb = mb & ~1
        meta = (la if la > lb else lb) | ((ma | mb) & 1)
        sz = ea + eb + 2
        if sz > _HEAVY_ENC:
            sz = _HEAVY_ENC
        base = idx << 2
        recs[base] = _u32((meta << 3) | KIND_APP)
        recs[base + F_A] = _u32(fn)
        recs[base + F_B] = _u32(arg)
        recs[base + F_INFO] = _u32(sz << _SIZE_SHIFT)
        self.nrecs = idx + 1
        h = rec_id(idx)
        napps = self.napps + 1
        self.napps = napps
        if napps * 2 > wmask + 1:
            self._rehash_app_wide()
        else:
            p = i << 1
            app_wide[p] = key
            app_wide[p + 1] = h
        return h

    # Break the `_cons_app_miss -> _cons_app_wide -> cons_app -> _cons_app_miss`
    # resize edge deterministically on the cold side so RPython's `break_cycles_v`
    # never inserts a stack check into hot `_cons_app_miss`.
    _cons_app_wide.insert_stack_check_here = True

    @always_inline
    def cons(self, kind, a, b, info=_NO_INFO):
        """
        The record ``(kind, a, b)``, creating it if new. ``info`` is
        not part of the identity: the first recorded binder or name
        stands for every later alpha-equal request.
        """
        if kind == KIND_APP:
            return self.cons_app(a, b)
        return self._cons_general(kind, a, b, info)

    @always_inline
    def _size_enc_for(self, kind, a, b):
        recs = self.recs
        ea = 0 if is_leaf(a) else (_s32(recs[(rec_index(a) << 2) + F_INFO]) >> _SIZE_SHIFT)
        if kind == KIND_PROJ:
            sz = ea + 1
        else:
            eb = 0 if is_leaf(b) else (_s32(recs[(rec_index(b) << 2) + F_INFO]) >> _SIZE_SHIFT)
            sz = ea + eb + 2
        return _HEAVY_ENC if sz > _HEAVY_ENC else sz

    def _cons_general(self, kind, a, b, info):
        """Dedicated single-word packed `(kind:3 | a:20 | b:20 | slot:20)`
        hash table for non-`KIND_APP` records (zero `recs[]` load on hit),
        promoting losslessly to tag+`recs[]` mode above 2^20."""
        if (a | b) >= self._other_limit:
            return self._cons_general_wide(kind, a, b, info)
        key = (kind << 40) | (a << 20) | b
        table = self.table
        tmask = self.tmask
        i = _spread(key) & tmask
        while True:
            entry = table[i]
            if (entry >> 20) == key:
                return (entry & _OTHER_SLOT_MASK) << 1
            if entry == 0:
                return self._cons_general_miss(kind, a, b, info, key, i)
            i = (i + 1) & tmask

    @always_inline
    def _append_general_rec(self, idx, kind, a, b, info, binder):
        if binder is not None:
            info = self._info_index(binder) if self.record_nodes else 0
        if idx == self.cap:
            self._grow_records()
        meta = self._meta_for(kind, a, b)
        sz = self._size_enc_for(kind, a, b)
        base = idx << 2
        recs = self.recs
        recs[base] = _u32((meta << 3) | kind)
        recs[base + F_A] = _u32(a)
        recs[base + F_B] = _u32(b)
        recs[base + F_INFO] = _u32((sz << _SIZE_SHIFT) | (info & _INFO_MASK))
        self.nrecs = idx + 1

    @dont_inline
    def _cons_general_miss_slow(self, kind, a, b, info, key, i, binder):
        idx = self.nrecs
        if idx + 1 >= _OTHER_PACK_LIMIT:
            return self._cons_general_wide(kind, a, b, info, binder)
        self._append_general_rec(idx, kind, a, b, info, binder)
        nother = self.nother + 1
        self.nother = nother
        h = rec_id(idx)
        if nother * 2 > self.tmask + 1:
            return self._rehash(h)
        self.table[i] = (key << 20) | (idx + 1)
        return h

    @dont_inline
    def _cons_general_miss(self, kind, a, b, info, key, i, binder=None):
        idx = self.nrecs
        if (idx + 1 >= _OTHER_PACK_LIMIT
                or idx == self.cap
                or (binder is not None and self.record_nodes)):
            return self._cons_general_miss_slow(kind, a, b, info, key, i, binder)
        if binder is not None:
            info = 0
        meta = self._meta_for(kind, a, b)
        sz = self._size_enc_for(kind, a, b)
        base = idx << 2
        recs = self.recs
        recs[base] = _u32((meta << 3) | kind)
        recs[base + F_A] = _u32(a)
        recs[base + F_B] = _u32(b)
        recs[base + F_INFO] = _u32((sz << _SIZE_SHIFT) | (info & _INFO_MASK))
        self.nrecs = idx + 1
        nother = self.nother + 1
        self.nother = nother
        h = rec_id(idx)
        if nother * 2 > self.tmask + 1:
            return self._rehash(h)
        self.table[i] = (key << 20) | (idx + 1)
        return h

    @dont_inline
    def _rebuild_other_wide(self, cap):
        table = _alloc_words(cap)
        tmask = cap - 1
        recs = self.recs
        idx = 0
        n = self.nrecs
        while idx < n:
            base = idx << 2
            kind = _s32(recs[base]) & _KIND_MASK
            if kind > KIND_APPS:
                hh = _hash_rec(
                    kind, _s32(recs[base + F_A]), _s32(recs[base + F_B]),
                )
                i = hh & tmask
                while table[i] != 0:
                    i = (i + 1) & tmask
                table[i] = (((hh >> 32) & _TABLE_TAG_MASK) << 32) | (idx + 1)
            idx += 1
        _free_words(self.table)
        self.table = table
        self.tmask = tmask

    @dont_inline
    def _promote_other_to_wide(self):
        cap = self.tmask + 1
        while cap < self.nother * 2 + 2:
            cap *= 2
        self._rebuild_other_wide(cap)
        self._other_limit = 0

    @dont_inline
    def _cons_general_wide(self, kind, a, b, info, binder=None):
        if self._other_limit != 0:
            self._promote_other_to_wide()
        recs = self.recs
        table = self.table
        tmask = self.tmask
        hh = _hash_rec(kind, a, b)
        tag = (hh >> 32) & _TABLE_TAG_MASK
        i = hh & tmask
        while True:
            entry = table[i]
            if entry == 0:
                break
            if (entry >> 32) == tag:
                slot = entry & _TABLE_SLOT_MASK
                base = (slot - 1) << 2
                if ((_s32(recs[base]) & _KIND_MASK) == kind
                        and _s32(recs[base + F_A]) == a
                        and _s32(recs[base + F_B]) == b):
                    return rec_id(slot - 1)
            i = (i + 1) & tmask
        idx = self.nrecs
        self._append_general_rec(idx, kind, a, b, info, binder)
        nother = self.nother + 1
        self.nother = nother
        if nother * 2 > tmask + 1:
            self._rebuild_other_wide((tmask + 1) * 2)
        else:
            table[i] = (tag << 32) | (idx + 1)
        return rec_id(idx)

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

    @dont_inline
    def _rehash_apps(self, ret=0):
        if self.app_table:
            _free_words(self.app_table)
            self.app_table = lltype.nullptr(_SIGNED_ARRAY)
        cap = (self.app_mask + 1) * 2
        app_table = _alloc_words(cap)
        amask = cap - 1
        self.app_table = app_table
        self.app_mask = amask
        recs = self.recs
        idx = 0
        n = self.nrecs
        while idx < n:
            base = idx << 2
            if (_s32(recs[base]) & _KIND_MASK) == KIND_APP:
                pair = (_s32(recs[base + F_A]) << 21) | _s32(recs[base + F_B])
                i = _spread_app(pair) & amask
                while app_table[i] != 0:
                    i = (i + 1) & amask
                app_table[i] = (pair << 21) | (idx + 1)
            idx += 1
        return ret

    @dont_inline
    def _rehash(self, ret=0):
        if self.table:
            _free_words(self.table)
            self.table = lltype.nullptr(_SIGNED_ARRAY)
        cap = (self.tmask + 1) * 2
        table = _alloc_words(cap)
        tmask = cap - 1
        self.table = table
        self.tmask = tmask
        recs = self.recs
        idx = 0
        n = self.nrecs
        while idx < n:
            base = idx << 2
            kind = _s32(recs[base]) & _KIND_MASK
            if kind > KIND_APPS:
                key = (
                    (kind << 40)
                    | (_s32(recs[base + F_A]) << 20)
                    | _s32(recs[base + F_B])
                )
                i = _spread(key) & tmask
                while table[i] != 0:
                    i = (i + 1) & tmask
                table[i] = (key << 20) | (idx + 1)
            idx += 1
        return ret

    def _cons_binder(self, kind, binder, a, b):
        if (a | b) >= self._other_limit:
            return self._cons_general_wide(kind, a, b, 0, binder)
        key = (kind << 40) | (a << 20) | b
        table = self.table
        tmask = self.tmask
        i = _spread(key) & tmask
        while True:
            entry = table[i]
            if (entry >> 20) == key:
                return (entry & _OTHER_SLOT_MASK) << 1
            if entry == 0:
                return self._cons_general_miss(kind, a, b, 0, key, i, binder)
            i = (i + 1) & tmask

    @dont_inline
    def _cons_let_wide(self, name, a, pair):
        nid = self._name_index(name) if self.record_nodes else 0
        return self._cons_general_wide(KIND_LET, a, pair, nid)

    @dont_inline
    def _cons_let_miss(self, name, a, pair, key, i):
        nid = self._name_index(name) if self.record_nodes else 0
        return self._cons_general_miss(KIND_LET, a, pair, nid, key, i)

    @always_inline
    def lam(self, binder, type, body):
        return self._cons_binder(KIND_LAMBDA, binder, type, body)

    @always_inline
    def forall(self, binder, type, body):
        return self._cons_binder(KIND_FORALL, binder, type, body)

    def _proj_pack(self, name_id, field_index):
        if name_id < _PROJ_OVF_NAME and 0 <= field_index <= _PROJ_MASK:
            return (name_id << _PROJ_SHIFT) | field_index
        ov = self._proj_overflow
        ov_idx = -1
        for k in range(len(ov)):
            pair = ov[k]
            if pair[0] == name_id and pair[1] == field_index:
                ov_idx = k
                break
        if ov_idx < 0:
            ov_idx = len(ov)
            ov.append((name_id, field_index))
        return _PROJ_OVF_BASE + ov_idx

    def proj(self, struct_name, field_index, struct):
        name_id = self._name_index(struct_name)
        packed = self._proj_pack(name_id, field_index)
        return self.cons(KIND_PROJ, struct, packed, name_id)

    def let(self, name, type, value, body):
        pair = self.cons(KIND_PAIR, value, body)
        if (type | pair) >= self._other_limit:
            return self._cons_let_wide(name, type, pair)
        key = (KIND_LET << 40) | (type << 20) | pair
        table = self.table
        tmask = self.tmask
        i = _spread(key) & tmask
        while True:
            entry = table[i]
            if (entry >> 20) == key:
                return (entry & _OTHER_SLOT_MASK) << 1
            if entry == 0:
                return self._cons_let_miss(name, type, pair, key, i)
            i = (i + 1) & tmask

    @dont_inline
    def _grow_fvar_buf(self, need):
        old_cap = self._fvar_buf_cap
        cap = old_cap * 2
        while cap < need:
            cap *= 2
        self._fvar_buf = _grow_u32_uninit(self._fvar_buf, old_cap, cap)
        self._fvar_buf_cap = cap
        return self._fvar_buf

    @dont_inline
    def _grow_infos(self):
        old = self.infos
        n = len(old)
        new = [None] * (n * 2)
        make_sure_not_resized(new)
        i = 0
        while i < n:
            new[i] = old[i]
            i += 1
        self.infos = new

    def _info_index(self, binder):
        i = self.ninfos
        if i == len(self.infos):
            self._grow_infos()
        self.infos[i] = binder
        self.ninfos = i + 1
        # 1-based so `0` unambiguously means `_NO_INFO` (anonymous binder).
        return i + 1

    @dont_inline
    def _grow_names(self):
        old = self.names
        n = len(old)
        new = [Name.ANONYMOUS] * (n * 2)
        make_sure_not_resized(new)
        i = 0
        while i < n:
            new[i] = old[i]
            i += 1
        self.names = new

    def _name_index(self, name):
        if name.is_anonymous():
            return 0
        i = self._name_ids.get(name, -1)
        if i >= 0:
            return i
        i = self.nnames
        if i == len(self.names):
            self._grow_names()
        self.names[i] = name
        self.nnames = i + 1
        self._name_ids[name] = i
        return i


_install_const_leaf_probes(ExprArena)
_install_inst_eq_family(ExprArena)
_install_import_dag_subst(ExprArena)
_install_inst_family(ExprArena)
_install_bind_fvar_family(ExprArena)
