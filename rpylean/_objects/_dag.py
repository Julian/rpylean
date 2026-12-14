"""
Compact unmanaged raw-memory expression DAG (`FlatDAG`) for parsed exports.

Each parsed expression occupies 3 x u32 (12 bytes) in a contiguous raw C array
(`nodes[eidx * 3 .. eidx * 3 + 2]`):

  Word 0 (`hdr`):
    bits  0..3  : tag (`DAG_DEAD` .. `DAG_LIT`)
    bit   4     : `DAG_LP_BIT` (whether any `LevelParam` occurs in the subtree)
    bit   5     : `DAG_SHARED_BIT` (in-degree != 1 from refcount prescan)
    bits  6..7  : `sub` (binder style 0..3 for LAM/FORALL; level-count code
                  0, 1, or 3=many for CONST)
    bits  8..31 : `loose_bvar_range` (exact, clamped at `DAG_LBR_MAX`)

  Word 1 (`a`), Word 2 (`b`):
    DAG_BVAR   : a = bvar_id
    DAG_SORT   : a = level_idx (into `levels`)
    DAG_CONST  : a = name_idx (into `names`);
                 sub=0: no levels
                 sub=1: b = l0_idx
                 sub=3: b = start in `level_ids` (length-prefixed:
                        `level_ids[b] = count`, followed by `count` level ids)
    DAG_APP    : a = fn_id, b = arg_id
    DAG_LAM    : a = type_id, b = body_id (binder name dropped unless opt-in)
    DAG_FORALL : a = type_id, b = body_id (binder name dropped unless opt-in)
    DAG_LET    : a = type_id, b = pair_idx (in `let_pairs`: `(val_id, body_id)`)
    DAG_PROJ   : a = struct_id, b = pair_idx (in `proj_pairs`: `(name_idx, field_idx)`)
    DAG_LIT    : a = lit_idx (into `lits`)

Zero RPython GC objects are allocated per expression node. Concerns are split
across zero-overhead mixins (`import_from_mixin`):

  - `_dag.py`         : core slab storage, lifecycle, setters, and accessors
  - `_dag_scratch.py` : two-slab compacting scratch promotion and reset
  - `_dag_prop.py`    : parallel-prescan bottom-up propagation
  - `_dag_expr.py`    : `FlatDAG <-> Expr` intern/materialize codec & `has_bvar_lt`
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    import_from_mixin,
    instantiate,
)
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects._dag_expr import _FlatDAGExprMixin
from rpylean._objects._dag_prop import _FlatDAGPropMixin
from rpylean._objects._dag_scratch import (  # noqa: F401
    DAG_COMPACT_MIN_NODES,
    DAG_PARALLEL_SCRATCH_RESET_THRESHOLD,
    DAG_SCRATCH_RESET_THRESHOLD,
    _DAG_PAGE_ALIGN_NODES,
    _FlatDAGScratchMixin,
    _alloc_compacting_buffers,
)
from rpylean._objects._dag_tags import (  # noqa: F401
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_DEAD,
    DAG_FORALL,
    DAG_FVAR,
    DAG_LAM,
    DAG_LBR_MAX,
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
from rpylean._objects._flat_names import (  # noqa: F401
    FlatNames,
    OutOfOrderDAG,
    _MMAP_MIN_BYTES,
)
from rpylean._objects._levels import LEVEL_ZERO
from rpylean._objects._names import Name
from rpylean._rlib import rposix
from rpylean._rlib.rraw import (
    SIGNED_ARRAY as _SIGNED_ARRAY,
    U32_ARRAY as _U32_ARRAY,
    U8_ARRAY as _U8_ARRAY,
    alloc_u32 as _alloc_u32,
    alloc_u32_mmap as _alloc_u32_mmap,
    alloc_u32_uninit as _alloc_u32_uninit,
    free_u32 as _free_u32,
    free_u32_mmap as _free_u32_mmap,
    grow_u32 as _grow_u32,
    grow_u32_mmap as _grow_u32_mmap,
    grow_u32_uninit as _grow_u32_uninit,
    s32 as _s32,
    u32 as _u32,
)


class FlatDAG(object):
    """Compact raw-memory expression DAG indexed directly by export `ie` IDs."""

    _TAG_DEAD = DAG_DEAD
    _TAG_MASK = DAG_TAG_MASK
    TAG_BVAR = DAG_BVAR
    TAG_SORT = DAG_SORT
    TAG_CONST = DAG_CONST
    TAG_APP = DAG_APP
    TAG_LAM = DAG_LAM
    TAG_FORALL = DAG_FORALL
    TAG_LET = DAG_LET
    TAG_PROJ = DAG_PROJ
    TAG_LIT = DAG_LIT
    TAG_FVAR = DAG_FVAR

    _attrs_ = [
        'nodes', 'cap', 'names', 'levels', 'lits', 'fvars',
        'let_pairs', 'let_len', 'let_cap',
        'proj_pairs', 'proj_len', 'proj_cap',
        'level_ids', 'level_ids_len', 'level_ids_cap',
        'binder_names',
        '_mat_cache', '_freed', '_mmap_bytes', 'prop_hi', 'preparsed',
        '_prop_lp', '_prop_lp_len', '_prop_lp_cap',
        '_prop_name_ok', '_prop_name_cap', '_prop_use_c',
        'flat_names',
        # Compacting two-slab state (_FlatDAGScratchMixin)
        'compacting', 'live_len', 'scratch_base', 'scratch_ie_base',
        'scratch_hi', 'scratch_threshold', 'ie_to_live', 'ie_cache',
        'scratch_fwd', '_scratch_fwd_mmap_bytes', '_promote_stack',
        # AST interning state (_FlatDAGExprMixin)
        '_intern_next', '_intern_mode', '_intern_name_map', '_intern_level_map',
        '_intern_expr_map', '_intern_binder_fvar_ids', '_intern_mark_binder_nid',
    ]

    import_from_mixin(_FlatDAGScratchMixin)
    import_from_mixin(_FlatDAGPropMixin)
    import_from_mixin(_FlatDAGExprMixin)

    def _init_fields(self, nodes, cap, mmap_bytes, names, levels):
        self._freed = True
        self.nodes = nodes
        self.cap = cap
        self._mmap_bytes = mmap_bytes
        self.names = names
        self.levels = levels
        self.lits = []
        self.fvars = None
        self.let_cap = 0
        self.let_pairs = lltype.nullptr(_U32_ARRAY)
        self.let_len = 0
        self.proj_cap = 0
        self.proj_pairs = lltype.nullptr(_U32_ARRAY)
        self.proj_len = 0
        self.level_ids_cap = 0
        self.level_ids = lltype.nullptr(_U32_ARRAY)
        self.level_ids_len = 0
        self.binder_names = lltype.nullptr(_U32_ARRAY)
        self._mat_cache = {}
        self._intern_name_map = None
        self._intern_level_map = None
        self._intern_expr_map = None
        self._intern_binder_fvar_ids = None
        self._intern_mark_binder_nid = -1
        self.prop_hi = 0
        self.preparsed = False
        self._prop_lp = lltype.nullptr(_U8_ARRAY)
        self._prop_lp_len = 0
        self._prop_lp_cap = 0
        self._prop_name_ok = lltype.nullptr(_U8_ARRAY)
        self._prop_name_cap = 0
        self._prop_use_c = True
        self.flat_names = None
        self.compacting = False
        self.live_len = 0
        self.scratch_base = 0
        self.scratch_ie_base = 0
        self.scratch_hi = 0
        self.scratch_threshold = DAG_SCRATCH_RESET_THRESHOLD
        self.ie_to_live = None
        self.ie_cache = lltype.nullptr(_SIGNED_ARRAY)
        self.scratch_fwd = lltype.nullptr(_U32_ARRAY)
        self._scratch_fwd_mmap_bytes = 0
        self._promote_stack = None
        self._intern_next = 1
        self._intern_mode = False
        self._freed = False

    def __init__(self, initial_cap, names, levels, max_fallback_bytes=0):
        self._freed = True
        cap = initial_cap if initial_cap >= 16 else 16
        nodes, mmap_bytes = _alloc_u32_mmap(
            cap * 3, _MMAP_MIN_BYTES, max_fallback_bytes,
        )
        self._init_fields(nodes, cap, mmap_bytes, names, levels)

    @staticmethod
    def new_interning(initial_cap=256):
        """Create a small `FlatDAG` for AST interning (FFI, stdin, REPL, tests)."""
        dag = FlatDAG(initial_cap, [Name.ANONYMOUS], [LEVEL_ZERO])
        dag._intern_mode = True
        return dag

    @staticmethod
    def new_compacting(
        n_exprs, names, levels, scratch_threshold=DAG_SCRATCH_RESET_THRESHOLD,
    ):
        """Create a two-slab compacting `FlatDAG` (live slab ``[0, scratch_base)``
        + resettable scratch slab ``[scratch_base, cap)``) backed by a single
        demand-paged anonymous ``MAP_PRIVATE`` reservation.

        Falls back to a standard `FlatDAG` if ``mmap`` is unavailable or the
        virtual reservation would exceed 31-bit node indices."""
        nodes_ptr, total_cap, mmap_bytes, live_reserve, fwd_ptr, fwd_bytes = (
            _alloc_compacting_buffers(n_exprs, scratch_threshold)
        )
        if not nodes_ptr:
            return FlatDAG(n_exprs if n_exprs > 0 else 16, names, levels)
        dag = instantiate(FlatDAG)
        try:
            dag._init_fields(nodes_ptr, total_cap, mmap_bytes, names, levels)
        except BaseException:
            rposix.munmap_raw(rffi.cast(rffi.VOIDP, fwd_ptr), fwd_bytes)
            raise
        dag._init_compacting_slab(
            live_reserve, scratch_threshold, fwd_ptr, fwd_bytes,
        )
        return dag

    @staticmethod
    def from_mmap_nodes(nodes_ptr, cap, mmap_bytes, names, levels):
        """Wrap a `MAP_SHARED` `u32` `nodes` array populated by parallel workers."""
        dag = instantiate(FlatDAG)
        dag._init_fields(nodes_ptr, cap, mmap_bytes, names, levels)
        dag.preparsed = True
        return dag

    def enable_binder_names(self):
        """Allocate the opt-in binder-name side table (`name_idx` per node)."""
        if not self.binder_names and self.cap > 0:
            self.binder_names = _alloc_u32(self.cap)

    @always_inline
    def has_binder_names(self):
        """Whether the opt-in binder-name side table is allocated."""
        return True if self.binder_names else False

    def binder_name(self, nid):
        """Return the preserved binder `Name` for `nid`, or `Name.ANONYMOUS`."""
        bnames = self.binder_names
        if bnames:
            return self.get_name(_s32(bnames[nid]))
        return Name.ANONYMOUS

    def free(self):
        if self._freed:
            return
        self._freed = True
        self.free_prop_scratch()
        self._free_compacting_tables()
        self.compacting = False
        if self.nodes:
            _free_u32_mmap(self.nodes, self._mmap_bytes)
            self._mmap_bytes = 0
            self.nodes = lltype.nullptr(_U32_ARRAY)
        if self.let_pairs:
            _free_u32(self.let_pairs)
            self.let_pairs = lltype.nullptr(_U32_ARRAY)
        if self.proj_pairs:
            _free_u32(self.proj_pairs)
            self.proj_pairs = lltype.nullptr(_U32_ARRAY)
        if self.level_ids:
            _free_u32(self.level_ids)
            self.level_ids = lltype.nullptr(_U32_ARRAY)
        if self.binder_names:
            _free_u32(self.binder_names)
            self.binder_names = lltype.nullptr(_U32_ARRAY)
        if self.flat_names is not None:
            self.flat_names.free()
            self.flat_names = None
        self.cap = 0
        self.let_cap = 0
        self.proj_cap = 0
        self.level_ids_cap = 0
        self._mat_cache = {}
        self.clear_intern_maps()
        self.fvars = None

    @dont_inline
    def _materialize_name_slow(self, nidx):
        fn = self.flat_names
        if fn is not None:
            try:
                return fn.materialize(nidx, self.names)
            except OutOfOrderDAG:
                pass
        return Name.ANONYMOUS

    @always_inline
    def get_name(self, nidx):
        if nidx == 0:
            return Name.ANONYMOUS
        names = self.names
        if nidx < len(names):
            nm = names[nidx]
            if nm is not Name.ANONYMOUS:
                return nm
        return self._materialize_name_slow(nidx)

    def __del__(self):
        self.free()

    @dont_inline
    def grow_nodes(self, needed):
        if needed >= (1 << 31):
            raise MemoryError()
        old_cap = self.cap
        new_cap = old_cap if old_cap >= 16 else 16
        while new_cap < needed:
            if new_cap >= 16384:
                new_cap += new_cap >> 1
            else:
                new_cap <<= 1
            if new_cap >= (1 << 31) or new_cap < 0:
                new_cap = (1 << 31) - 1
                break
        self.nodes, self._mmap_bytes = _grow_u32_mmap(
            self.nodes, old_cap * 3, self._mmap_bytes, new_cap * 3,
            _MMAP_MIN_BYTES,
        )
        if self.binder_names:
            self.binder_names = _grow_u32(self.binder_names, old_cap, new_cap)
        self.cap = new_cap

    @dont_inline
    def trim_mmap_tail(self, used_nodes):
        """Unmap untouched virtual tail pages beyond ``used_nodes``."""
        if self._mmap_bytes <= 0 or not self.nodes or self.compacting:
            return
        align = _DAG_PAGE_ALIGN_NODES
        aligned = ((used_nodes + align - 1) // align) * align
        if aligned < align:
            aligned = align
        if aligned >= self.cap:
            return
        keep_bytes = aligned * 3 * rffi.sizeof(rffi.UINT)
        tail_bytes = self._mmap_bytes - keep_bytes
        if tail_bytes > 0:
            tail_ptr = rffi.ptradd(self.nodes, aligned * 3)
            if rposix.munmap_raw(rffi.cast(rffi.VOIDP, tail_ptr), tail_bytes) == 0:
                self._mmap_bytes = keep_bytes
                self.cap = aligned

    @dont_inline
    def _grow_let_pairs(self):
        old_cap = self.let_cap
        if old_cap == 0:
            self.let_pairs = _alloc_u32_uninit(32 << 1)
            self.let_cap = 32
            return
        new_cap = old_cap << 1
        self.let_pairs = _grow_u32_uninit(
            self.let_pairs, old_cap << 1, new_cap << 1,
        )
        self.let_cap = new_cap

    @dont_inline
    def _grow_proj_pairs(self):
        old_cap = self.proj_cap
        if old_cap == 0:
            self.proj_pairs = _alloc_u32_uninit(32 << 1)
            self.proj_cap = 32
            return
        new_cap = old_cap << 1
        self.proj_pairs = _grow_u32_uninit(
            self.proj_pairs, old_cap << 1, new_cap << 1,
        )
        self.proj_cap = new_cap

    @dont_inline
    def _grow_level_ids(self, needed):
        old_cap = self.level_ids_cap
        if old_cap == 0:
            new_cap = 64
            while new_cap < needed:
                new_cap <<= 1
            self.level_ids = _alloc_u32_uninit(new_cap)
            self.level_ids_cap = new_cap
            return
        new_cap = old_cap
        while new_cap < needed:
            new_cap <<= 1
        self.level_ids = _grow_u32_uninit(
            self.level_ids, self.level_ids_len, new_cap,
        )
        self.level_ids_cap = new_cap

    @always_inline
    def ensure(self, eidx):
        if eidx >= self.cap:
            self.grow_nodes(eidx + 1)

    @always_inline
    def has_node(self, eidx):
        if r_uint(eidx) >= r_uint(self.cap):
            return False
        return (_s32(self.nodes[eidx * 3]) & DAG_TAG_MASK) != DAG_DEAD

    @always_inline
    def tag(self, eidx):
        return _s32(self.nodes[eidx * 3]) & DAG_TAG_MASK

    @always_inline
    def loose_bvar_range(self, eidx):
        return _s32(self.nodes[eidx * 3]) >> DAG_LBR_SHIFT

    @always_inline
    def has_level_param(self, eidx):
        return (_s32(self.nodes[eidx * 3]) & DAG_LP_BIT) != 0

    @always_inline
    def is_shared(self, eidx):
        return (_s32(self.nodes[eidx * 3]) & DAG_SHARED_BIT) != 0

    @always_inline
    def set_bvar(self, eidx, bvar_id, sbit=DAG_SHARED_BIT):
        self.ensure(eidx)
        lbr = DAG_LBR_MAX if bvar_id >= DAG_LBR_MAX else bvar_id + 1
        base = eidx * 3
        nodes = self.nodes
        nodes[base] = _u32(DAG_BVAR | sbit | (lbr << DAG_LBR_SHIFT))
        nodes[base + 1] = _u32(bvar_id)

    @always_inline
    def set_sort(self, eidx, level_idx, has_lp, sbit=DAG_SHARED_BIT):
        self.ensure(eidx)
        lp = DAG_LP_BIT if has_lp else 0
        base = eidx * 3
        nodes = self.nodes
        nodes[base] = _u32(DAG_SORT | lp | sbit)
        nodes[base + 1] = _u32(level_idx)

    @always_inline
    def set_const0(self, eidx, name_idx, sbit=DAG_SHARED_BIT):
        self.ensure(eidx)
        base = eidx * 3
        nodes = self.nodes
        nodes[base] = _u32(DAG_CONST | sbit)
        nodes[base + 1] = _u32(name_idx)

    @always_inline
    def set_const1(self, eidx, name_idx, l0_idx, has_lp, sbit=DAG_SHARED_BIT):
        self.ensure(eidx)
        lp = DAG_LP_BIT if has_lp else 0
        base = eidx * 3
        nodes = self.nodes
        nodes[base] = _u32(DAG_CONST | lp | sbit | (1 << DAG_SUB_SHIFT))
        nodes[base + 1] = _u32(name_idx)
        nodes[base + 2] = _u32(l0_idx)

    @always_inline
    def set_const2(
        self, eidx, name_idx, l0_idx, l1_idx, has_lp, sbit=DAG_SHARED_BIT,
    ):
        self.ensure(eidx)
        start = self.level_ids_len
        end = start + 3
        if end > self.level_ids_cap:
            self._grow_level_ids(end)
        lids = self.level_ids
        lids[start] = _u32(2)
        lids[start + 1] = _u32(l0_idx)
        lids[start + 2] = _u32(l1_idx)
        self.level_ids_len = end
        lp = DAG_LP_BIT if has_lp else 0
        base = eidx * 3
        nodes = self.nodes
        nodes[base] = _u32(DAG_CONST | lp | sbit | (3 << DAG_SUB_SHIFT))
        nodes[base + 1] = _u32(name_idx)
        nodes[base + 2] = _u32(start)

    def set_const_many(
        self, eidx, name_idx, level_idxs, has_lp, sbit=DAG_SHARED_BIT,
    ):
        n = len(level_idxs)
        if n == 0:
            self.set_const0(eidx, name_idx, sbit)
            return
        if n == 1:
            self.set_const1(eidx, name_idx, level_idxs[0], has_lp, sbit)
            return
        self.ensure(eidx)
        start = self.level_ids_len
        end = start + 1 + n
        if end > self.level_ids_cap:
            self._grow_level_ids(end)
        lids = self.level_ids
        lids[start] = _u32(n)
        i = 0
        while i < n:
            lids[start + 1 + i] = _u32(level_idxs[i])
            i += 1
        self.level_ids_len = end
        lp = DAG_LP_BIT if has_lp else 0
        base = eidx * 3
        nodes = self.nodes
        nodes[base] = _u32(DAG_CONST | lp | sbit | (3 << DAG_SUB_SHIFT))
        nodes[base + 1] = _u32(name_idx)
        nodes[base + 2] = _u32(start)

    @always_inline
    def set_app(self, eidx, fn_id, arg_id, sbit=DAG_SHARED_BIT):
        self.ensure(eidx)
        nodes = self.nodes
        fh = _s32(nodes[fn_id * 3])
        ah = _s32(nodes[arg_id * 3])
        fl = fh >> DAG_LBR_SHIFT
        al = ah >> DAG_LBR_SHIFT
        lbr = fl if fl >= al else al
        lp = (fh | ah) & DAG_LP_BIT
        base = eidx * 3
        nodes[base] = _u32(DAG_APP | lp | sbit | (lbr << DAG_LBR_SHIFT))
        nodes[base + 1] = _u32(fn_id)
        nodes[base + 2] = _u32(arg_id)

    @always_inline
    def set_binder(
        self, eidx, tag, style, name_idx, type_id, body_id, sbit=DAG_SHARED_BIT,
    ):
        self.ensure(eidx)
        nodes = self.nodes
        th = _s32(nodes[type_id * 3])
        bh = _s32(nodes[body_id * 3])
        tl = th >> DAG_LBR_SHIFT
        bl = bh >> DAG_LBR_SHIFT
        bl1 = bl - 1 if bl > 0 else 0
        lbr = tl if tl >= bl1 else bl1
        lp = (th | bh) & DAG_LP_BIT
        base = eidx * 3
        nodes[base] = _u32(
            tag | lp | sbit | ((style & DAG_SUB_MASK) << DAG_SUB_SHIFT)
            | (lbr << DAG_LBR_SHIFT),
        )
        nodes[base + 1] = _u32(type_id)
        nodes[base + 2] = _u32(body_id)
        bnames = self.binder_names
        if bnames:
            bnames[eidx] = _u32(name_idx)

    def set_let(
        self, eidx, name_idx, type_id, val_id, body_id, sbit=DAG_SHARED_BIT,
    ):
        self.ensure(eidx)
        pidx = self.let_len
        if pidx == self.let_cap:
            self._grow_let_pairs()
        lpairs = self.let_pairs
        lpairs[pidx << 1] = _u32(val_id)
        lpairs[(pidx << 1) + 1] = _u32(body_id)
        self.let_len = pidx + 1
        nodes = self.nodes
        th = _s32(nodes[type_id * 3])
        vh = _s32(nodes[val_id * 3])
        bh = _s32(nodes[body_id * 3])
        tl = th >> DAG_LBR_SHIFT
        vl = vh >> DAG_LBR_SHIFT
        bl = bh >> DAG_LBR_SHIFT
        bl1 = bl - 1 if bl > 0 else 0
        lbr = tl if tl >= vl else vl
        if bl1 > lbr:
            lbr = bl1
        lp = (th | vh | bh) & DAG_LP_BIT
        base = eidx * 3
        nodes[base] = _u32(DAG_LET | lp | sbit | (lbr << DAG_LBR_SHIFT))
        nodes[base + 1] = _u32(type_id)
        nodes[base + 2] = _u32(pidx)
        bnames = self.binder_names
        if bnames:
            bnames[eidx] = _u32(name_idx)

    @always_inline
    def set_proj(
        self, eidx, sname_idx, field_index, struct_id, sbit=DAG_SHARED_BIT,
    ):
        self.ensure(eidx)
        pidx = self.proj_len
        if pidx == self.proj_cap:
            self._grow_proj_pairs()
        ppairs = self.proj_pairs
        ppairs[pidx << 1] = _u32(sname_idx)
        ppairs[(pidx << 1) + 1] = _u32(field_index)
        self.proj_len = pidx + 1
        nodes = self.nodes
        sh = _s32(nodes[struct_id * 3])
        sl = sh >> DAG_LBR_SHIFT
        lp = sh & DAG_LP_BIT
        base = eidx * 3
        nodes[base] = _u32(DAG_PROJ | lp | sbit | (sl << DAG_LBR_SHIFT))
        nodes[base + 1] = _u32(struct_id)
        nodes[base + 2] = _u32(pidx)

    def set_lit(self, eidx, lit_expr, sbit=DAG_SHARED_BIT):
        self.ensure(eidx)
        lidx = len(self.lits)
        self.lits.append(lit_expr)
        base = eidx * 3
        nodes = self.nodes
        nodes[base] = _u32(DAG_LIT | sbit)
        nodes[base + 1] = _u32(lidx)

    def set_fvar(self, eidx, fvar_expr, type_id=0, sbit=DAG_SHARED_BIT):
        self.ensure(eidx)
        fvars = self.fvars
        if fvars is None:
            fvars = []
            self.fvars = fvars
        fidx = len(fvars)
        fvars.append(fvar_expr)
        base = eidx * 3
        nodes = self.nodes
        nodes[base] = _u32(DAG_FVAR | sbit)
        nodes[base + 1] = _u32(fidx)
        nodes[base + 2] = _u32(type_id if type_id >= 0 else 0)

    def copy_node(self, dst_eidx, src_eidx, sbit=DAG_SHARED_BIT):
        """Alias ``dst_eidx`` to a shallow copy of ``src_eidx`` (for `mdata`)."""
        self.ensure(dst_eidx)
        nodes = self.nodes
        sbase = src_eidx * 3
        dbase = dst_eidx * 3
        shdr = _s32(nodes[sbase]) & ~DAG_SHARED_BIT
        nodes[dbase] = _u32(shdr | sbit)
        nodes[dbase + 1] = nodes[sbase + 1]
        nodes[dbase + 2] = nodes[sbase + 2]

    @always_inline
    def node_sub(self, nid):
        return (_s32(self.nodes[nid * 3]) >> DAG_SUB_SHIFT) & DAG_SUB_MASK

    @always_inline
    def node_a(self, nid):
        return _s32(self.nodes[nid * 3 + 1])

    @always_inline
    def node_b(self, nid):
        return _s32(self.nodes[nid * 3 + 2])

    def node_sort_level(self, nid):
        return self.levels[_s32(self.nodes[nid * 3 + 1])]

    def node_const_name(self, nid):
        return self.get_name(_s32(self.nodes[nid * 3 + 1]))

    def node_const_levels(self, nid):
        base = nid * 3
        sub = (_s32(self.nodes[base]) >> DAG_SUB_SHIFT) & DAG_SUB_MASK
        if sub == 0:
            return []
        b = _s32(self.nodes[base + 2])
        if sub == 1:
            return [self.levels[b]]
        lids = self.level_ids
        cnt = _s32(lids[b])
        lvls = self.levels
        return [lvls[_s32(lids[b + 1 + i])] for i in range(cnt)]

    @always_inline
    def node_let_value(self, nid):
        pidx = _s32(self.nodes[nid * 3 + 2])
        return _s32(self.let_pairs[pidx << 1])

    @always_inline
    def node_let_body(self, nid):
        pidx = _s32(self.nodes[nid * 3 + 2])
        return _s32(self.let_pairs[(pidx << 1) + 1])

    def node_proj_struct_name(self, nid):
        pidx = _s32(self.nodes[nid * 3 + 2])
        return self.get_name(_s32(self.proj_pairs[pidx << 1]))

    @always_inline
    def node_proj_field_index(self, nid):
        pidx = _s32(self.nodes[nid * 3 + 2])
        return _s32(self.proj_pairs[(pidx << 1) + 1])

    def node_lit(self, nid):
        return self.lits[_s32(self.nodes[nid * 3 + 1])]

    def node_fvar(self, nid):
        assert self.fvars is not None
        return self.fvars[_s32(self.nodes[nid * 3 + 1])]

    @always_inline
    def node_fvar_type_id(self, nid):
        return _s32(self.nodes[nid * 3 + 2])

    def node_binder_fvar_id(self, nid):
        fmap = self._intern_binder_fvar_ids
        if fmap is not None:
            return fmap.get(nid, -1)
        return -1

    def unapp_ids(self, nid):
        """Return ``(head_nid, args_reversed)`` for an application spine."""
        nodes = self.nodes
        args = []
        cur = nid
        while (_s32(nodes[cur * 3]) & DAG_TAG_MASK) == DAG_APP:
            args.append(_s32(nodes[cur * 3 + 2]))
            cur = _s32(nodes[cur * 3 + 1])
        return cur, args
