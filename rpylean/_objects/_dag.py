"""
Compact unmanaged raw-memory expression DAG (`FlatDAG`) for parsed exports.

Each parsed expression occupies 4 x u32 (16 bytes) in a contiguous raw C array
(`nodes[eidx * 4 .. eidx * 4 + 3]`):

  Word 0 (`hdr`):
    bits  0..3  : tag (`DAG_DEAD` .. `DAG_LIT`)
    bit   4     : `DAG_LP_BIT` (whether any `LevelParam` occurs in the subtree)
    bit   5     : `DAG_SHARED_BIT` (in-degree != 1 from refcount prescan)
    bits  6..7  : `sub` (binder style 0..3 for LAM/FORALL; level-count code
                  0, 1, 2, or 3=many for CONST)
    bits  8..31 : `loose_bvar_range` (exact, clamped at `DAG_LBR_MAX`)

  Word 1 (`a`), Word 2 (`b`), Word 3 (`aux`):
    DAG_BVAR   : a = bvar_id
    DAG_SORT   : a = level_idx (into `levels`)
    DAG_CONST  : a = name_idx (into `names`);
                 sub=0: no levels
                 sub=1: b = l0_idx
                 sub=2: b = l0_idx, aux = l1_idx
                 sub=3: b = start in `level_ids`, aux = count
    DAG_APP    : a = fn_id, b = arg_id
    DAG_LAM    : a = type_id, b = body_id, aux = name_idx
    DAG_FORALL : a = type_id, b = body_id, aux = name_idx
    DAG_LET    : a = type_id, b = pair_idx (in `let_pairs`), aux = name_idx
    DAG_PROJ   : a = struct_id, b = struct_name_idx, aux = field_index
    DAG_LIT    : a = lit_idx (into `lits`)

Zero RPython GC objects are allocated per expression node; `materialize(eidx)`
reconstructs standard `Expr` AST nodes on demand (for diagnostics, analyses,
and legacy AST paths).
"""

from rpython.rlib.objectmodel import always_inline, dont_inline, instantiate, specialize
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects._exprs import (
    App,
    Const,
    Let,
    Proj,
    _SHARED_BIT,
    _mk_bvar,
    _mk_const1,
    _mk_const2,
    _mk_forall_flat,
    _mk_lambda_flat,
)
from rpylean._objects._levels import LEVEL_ZERO
from rpylean._objects._names import Name, _mk_num_name_int, _mk_str_name
from rpylean._rlib import rposix
from rpylean._rlib.rraw import make_raw_array_ops


DAG_DEAD = 0
DAG_BVAR = 1
DAG_SORT = 2
DAG_CONST = 3
DAG_APP = 4
DAG_LAM = 5
DAG_FORALL = 6
DAG_LET = 7
DAG_PROJ = 8
DAG_LIT = 9

DAG_TAG_MASK = 0xF
DAG_LP_BIT = 1 << 4
DAG_SHARED_BIT = 1 << 5
DAG_SUB_SHIFT = 6
DAG_SUB_MASK = 3
DAG_LBR_SHIFT = 8
DAG_LBR_MAX = 0xFFFFFF

_U32_ARRAY = rffi.CArray(rffi.UINT)


@always_inline
def _u32(x):
    return rffi.cast(rffi.UINT, x)


@always_inline
def _s32(x):
    return rffi.cast(lltype.Signed, x)


(_alloc_u32, _alloc_u32_uninit, _free_u32,
 _zero_u32, _grow_u32, _grow_u32_uninit) = make_raw_array_ops(
    _U32_ARRAY, rffi.UINT, _u32(0), "dag_u32", with_uninit=True,
)


class OutOfOrderDAG(Exception):
    """Raised when parallel `FlatDAG` propagation encounters a forward or
    missing child reference (triggering clean serial fallback)."""


class FlatNames(object):
    """Compact raw-memory table of `{"in":...}` name definitions, lazily
    materialized into `Name` objects on demand.

    Each entry ``nidx`` occupies 3 ``u32`` words in ``nodes``:
      - word 0: ``((parent_id + 1) << 1) | is_num`` (0 = unset / fallback)
      - word 1: ``(slice_idx << 28) | str_len`` (if ``is_num == 0``) or high 32
        bits of integer value (if ``is_num == 1``)
      - word 2: ``str_off`` in ``str_bufs[slice_idx]`` (if ``is_num == 0``) or
        low 32 bits of integer value (if ``is_num == 1``)
    """

    _attrs_ = [
        'nodes', 'cap', '_mmap_bytes',
        'str_bufs', 'str_caps', 'str_len', '_freed',
    ]

    def __init__(self, initial_cap, initial_str_cap=65536):
        cap = initial_cap if initial_cap >= 64 else 64
        self.cap = cap
        self.nodes = _alloc_u32(cap * 3)
        self._mmap_bytes = 0
        scap = initial_str_cap if initial_str_cap >= 4096 else 4096
        sbuf = lltype.malloc(rffi.CCHARP.TO, scap, flavor='raw')
        self.str_bufs = [sbuf]
        self.str_caps = [scap]
        self.str_len = 0
        self._freed = False

    @staticmethod
    def from_mmap(nodes_ptr, cap, mmap_bytes, str_bufs, str_caps):
        fn = instantiate(FlatNames)
        fn.nodes = nodes_ptr
        fn.cap = cap
        fn._mmap_bytes = mmap_bytes
        fn.str_bufs = str_bufs
        fn.str_caps = str_caps
        fn.str_len = 0
        fn._freed = False
        return fn

    def free(self):
        if self._freed:
            return
        self._freed = True
        if self.nodes:
            if self._mmap_bytes > 0:
                rposix.munmap_raw(rffi.cast(rffi.VOIDP, self.nodes), self._mmap_bytes)
            else:
                _free_u32(self.nodes)
            self.nodes = lltype.nullptr(_U32_ARRAY)
        bufs = self.str_bufs
        caps = self.str_caps
        for i in range(len(bufs)):
            b = bufs[i]
            if b:
                if self._mmap_bytes > 0:
                    rposix.munmap_raw(rffi.cast(rffi.VOIDP, b), caps[i])
                else:
                    lltype.free(b, flavor='raw')
        self.str_bufs = []
        self.str_caps = []
        self._mmap_bytes = 0

    def __del__(self):
        self.free()

    @dont_inline
    def _grow_nodes(self, needed):
        old_cap = self.cap
        new_cap = old_cap << 1
        while new_cap <= needed:
            new_cap <<= 1
        self.nodes = _grow_u32(self.nodes, old_cap * 3, new_cap * 3)
        self.cap = new_cap

    @dont_inline
    def _grow_str_buf(self, needed):
        old_cap = self.str_caps[0]
        new_cap = old_cap << 1
        while new_cap < needed:
            new_cap <<= 1
        new_buf = lltype.malloc(rffi.CCHARP.TO, new_cap, flavor='raw')
        if self.str_len > 0:
            rffi.c_memcpy(
                rffi.cast(rffi.VOIDP, new_buf),
                rffi.cast(rffi.CONST_VOIDP, self.str_bufs[0]),
                rffi.cast(rffi.SIZE_T, self.str_len),
            )
        lltype.free(self.str_bufs[0], flavor='raw')
        self.str_bufs[0] = new_buf
        self.str_caps[0] = new_cap

    @specialize.argtype(3)
    def set_str(self, nidx, pre, src_buf, start, slen):
        if nidx >= self.cap:
            self._grow_nodes(nidx)
        off = self.str_len
        needed = off + slen
        if needed > self.str_caps[0]:
            self._grow_str_buf(needed)
        if slen > 0:
            dst = self.str_bufs[0]
            if isinstance(src_buf, str):
                i = 0
                while i < slen:
                    dst[off + i] = src_buf[start + i]
                    i += 1
            else:
                rffi.c_memcpy(
                    rffi.cast(rffi.VOIDP, rffi.ptradd(dst, off)),
                    rffi.cast(rffi.CONST_VOIDP, rffi.ptradd(src_buf, start)),
                    rffi.cast(rffi.SIZE_T, slen),
                )
        self.str_len = needed
        base = nidx * 3
        nodes = self.nodes
        nodes[base] = _u32((pre + 1) << 1)
        nodes[base + 1] = _u32(slen)
        nodes[base + 2] = _u32(off)

    def set_num(self, nidx, pre, val):
        if nidx >= self.cap:
            self._grow_nodes(nidx)
        base = nidx * 3
        nodes = self.nodes
        nodes[base] = _u32(((pre + 1) << 1) | 1)
        nodes[base + 1] = _u32((val >> 32) & 0xFFFFFFFF)
        nodes[base + 2] = _u32(val & 0xFFFFFFFF)

    def materialize(self, nidx, names):
        """Materialize ``nidx`` (and any unmaterialized ancestor prefixes) into
        ``names`` and return the resulting `Name`."""
        if nidx == 0:
            return Name.ANONYMOUS
        if nidx < len(names):
            existing = names[nidx]
            if existing is not Name.ANONYMOUS:
                return existing
        if nidx < 0 or nidx >= self.cap:
            raise OutOfOrderDAG()
        base = nidx * 3
        nodes = self.nodes
        w0 = _s32(nodes[base])
        if w0 == 0:
            raise OutOfOrderDAG()
        parent_id = (w0 >> 1) - 1
        is_num = w0 & 1
        if parent_id == 0:
            parent = Name.ANONYMOUS
        elif parent_id < len(names) and names[parent_id] is not Name.ANONYMOUS:
            parent = names[parent_id]
        else:
            parent = self.materialize(parent_id, names)
        if is_num == 0:
            w1 = _s32(nodes[base + 1])
            sidx = (w1 >> 28) & 0xF
            slen = w1 & 0x0FFFFFFF
            soff = _s32(nodes[base + 2])
            s = rffi.charpsize2str(rffi.ptradd(self.str_bufs[sidx], soff), slen)
            nm = _mk_str_name(parent, s)
        else:
            hi = _s32(nodes[base + 1])
            lo = _s32(nodes[base + 2])
            val = (hi << 32) | (lo & 0xFFFFFFFF)
            nm = _mk_num_name_int(parent, val)
        while len(names) <= nidx:
            names.append(Name.ANONYMOUS)
        names[nidx] = nm
        return nm


class FlatDAG(object):
    """Compact raw-memory expression DAG indexed directly by export `ie` IDs."""

    _attrs_ = [
        'nodes', 'cap', 'names', 'levels', 'lits',
        'let_pairs', 'let_len', 'let_cap',
        'proj_pairs', 'proj_len', 'proj_cap',
        'level_ids', 'level_ids_len', 'level_ids_cap',
        '_mat_cache', '_freed', '_mmap_bytes', 'prop_hi', 'preparsed',
        'flat_names',
    ]

    def __init__(self, initial_cap, names, levels):
        cap = initial_cap if initial_cap >= 16 else 16
        self.nodes = _alloc_u32(cap * 3)
        self.cap = cap
        self.names = names
        self.levels = levels
        self.lits = []
        self.let_cap = 256
        self.let_pairs = _alloc_u32_uninit(self.let_cap << 1)
        self.let_len = 0
        self.proj_cap = 256
        self.proj_pairs = _alloc_u32_uninit(self.proj_cap << 1)
        self.proj_len = 0
        self.level_ids_cap = 1024
        self.level_ids = _alloc_u32_uninit(self.level_ids_cap)
        self.level_ids_len = 0
        self._mat_cache = {}
        self._freed = False
        self._mmap_bytes = 0
        self.prop_hi = 0
        self.preparsed = False
        self.flat_names = None

    @staticmethod
    def from_mmap_nodes(nodes_ptr, cap, mmap_bytes, names, levels):
        """Wrap a `MAP_SHARED` `u32` `nodes` array populated by parallel workers."""
        dag = instantiate(FlatDAG)
        dag.nodes = nodes_ptr
        dag.cap = cap
        dag.names = names
        dag.levels = levels
        dag.lits = []
        dag.let_cap = 256
        dag.let_pairs = _alloc_u32_uninit(dag.let_cap << 1)
        dag.let_len = 0
        dag.proj_cap = 256
        dag.proj_pairs = _alloc_u32_uninit(dag.proj_cap << 1)
        dag.proj_len = 0
        dag.level_ids_cap = 1024
        dag.level_ids = _alloc_u32_uninit(dag.level_ids_cap)
        dag.level_ids_len = 0
        dag._mat_cache = {}
        dag._freed = False
        dag._mmap_bytes = mmap_bytes
        dag.prop_hi = 0
        dag.preparsed = True
        dag.flat_names = None
        return dag

    def free(self):
        if self._freed:
            return
        self._freed = True
        if self.nodes:
            if self._mmap_bytes > 0:
                rposix.munmap_raw(rffi.cast(rffi.VOIDP, self.nodes), self._mmap_bytes)
                self._mmap_bytes = 0
            else:
                _free_u32(self.nodes)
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
        if self.flat_names is not None:
            self.flat_names.free()
            self.flat_names = None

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
        self.cap = 0
        self.let_cap = 0
        self.proj_cap = 0
        self.level_ids_cap = 0
        self._mat_cache = {}

    def __del__(self):
        self.free()

    @dont_inline
    def grow_nodes(self, needed):
        old_cap = self.cap
        new_cap = old_cap if old_cap >= 16 else 16
        while new_cap < needed:
            if new_cap >= 16384:
                new_cap += new_cap >> 1
            else:
                new_cap <<= 1
        if self._mmap_bytes > 0:
            new_nodes = _alloc_u32(new_cap * 3)
            rffi.c_memcpy(
                rffi.cast(rffi.VOIDP, new_nodes),
                rffi.cast(rffi.CONST_VOIDP, self.nodes),
                old_cap * 3 * rffi.sizeof(rffi.UINT),
            )
            rposix.munmap_raw(rffi.cast(rffi.VOIDP, self.nodes), self._mmap_bytes)
            self._mmap_bytes = 0
            self.nodes = new_nodes
        else:
            self.nodes = _grow_u32(self.nodes, old_cap * 3, new_cap * 3)
        self.cap = new_cap

    @dont_inline
    def propagate_up_to(self, limit, rc_data, rc_len):
        """Finalize `lbr`, `DAG_LP_BIT`, and `DAG_SHARED_BIT` for all
        pre-parsed nodes in `[self.prop_hi .. limit]`."""
        i = self.prop_hi
        if i > limit:
            return
        if limit >= self.cap:
            raise OutOfOrderDAG()
        nodes = self.nodes
        names = self.names
        fn = self.flat_names
        levels = self.levels
        levels_len = r_uint(len(levels))
        while i <= limit:
            base = i * 3
            w0 = _s32(nodes[base])
            tag = w0 & DAG_TAG_MASK
            if tag == DAG_DEAD:
                i += 1
                continue
            sbit = (
                DAG_SHARED_BIT
                if (i < rc_len and rffi.cast(lltype.Signed, rc_data[i]) != 1)
                else 0
            )
            if tag == DAG_APP:
                a = _s32(nodes[base + 1])
                b = _s32(nodes[base + 2])
                if r_uint(a) >= r_uint(i) or r_uint(b) >= r_uint(i):
                    raise OutOfOrderDAG()
                ha = _s32(nodes[a * 3])
                hb = _s32(nodes[b * 3])
                if (ha & DAG_TAG_MASK) == DAG_DEAD or (hb & DAG_TAG_MASK) == DAG_DEAD:
                    raise OutOfOrderDAG()
                lbr_a = ha >> DAG_LBR_SHIFT
                lbr_b = hb >> DAG_LBR_SHIFT
                lbr = lbr_a if lbr_a >= lbr_b else lbr_b
                lp = (ha | hb) & DAG_LP_BIT
                nodes[base] = _u32(DAG_APP | lp | sbit | (lbr << DAG_LBR_SHIFT))
            elif tag == DAG_LAM or tag == DAG_FORALL:
                a = _s32(nodes[base + 1])
                b = _s32(nodes[base + 2])
                if r_uint(a) >= r_uint(i) or r_uint(b) >= r_uint(i):
                    raise OutOfOrderDAG()
                ha = _s32(nodes[a * 3])
                hb = _s32(nodes[b * 3])
                if (ha & DAG_TAG_MASK) == DAG_DEAD or (hb & DAG_TAG_MASK) == DAG_DEAD:
                    raise OutOfOrderDAG()
                lbr_a = ha >> DAG_LBR_SHIFT
                lbr_b = (hb >> DAG_LBR_SHIFT) - 1
                lbr = lbr_a if lbr_a >= lbr_b else lbr_b
                lp = (ha | hb) & DAG_LP_BIT
                nodes[base] = _u32((w0 & 0xCF) | lp | sbit | (lbr << DAG_LBR_SHIFT))
            elif tag == DAG_CONST:
                sub = (w0 >> DAG_SUB_SHIFT) & DAG_SUB_MASK
                if sub == 0 or sub == 1:
                    nidx = _s32(nodes[base + 1])
                    if nidx > 0:
                        if nidx >= len(names) or names[nidx] is Name.ANONYMOUS:
                            if fn is None:
                                raise OutOfOrderDAG()
                            fn.materialize(nidx, names)
                    elif nidx < 0:
                        raise OutOfOrderDAG()
                    if sub == 0:
                        nodes[base] = _u32(DAG_CONST | sbit)
                    else:
                        l0 = _s32(nodes[base + 2])
                        if r_uint(l0) >= levels_len:
                            raise OutOfOrderDAG()
                        lp = DAG_LP_BIT if levels[l0].has_param else 0
                        nodes[base] = _u32(DAG_CONST | (1 << DAG_SUB_SHIFT) | lp | sbit)
                # sub == 3 (const2+): already finalized by parent
            elif tag == DAG_BVAR:
                bid = _s32(nodes[base + 1])
                lbr = bid + 1
                if lbr > DAG_LBR_MAX:
                    lbr = DAG_LBR_MAX
                nodes[base] = _u32(DAG_BVAR | sbit | (lbr << DAG_LBR_SHIFT))
            elif tag == DAG_SORT:
                lidx = _s32(nodes[base + 1])
                if r_uint(lidx) >= levels_len:
                    raise OutOfOrderDAG()
                lp = DAG_LP_BIT if levels[lidx].has_param else 0
                nodes[base] = _u32(DAG_SORT | lp | sbit)
            # DAG_LET, DAG_PROJ, DAG_LIT: already finalized by parent
            i += 1
        self.prop_hi = i

    @dont_inline
    def _grow_let_pairs(self):
        old_cap = self.let_cap
        new_cap = old_cap << 1
        self.let_pairs = _grow_u32_uninit(
            self.let_pairs, old_cap << 1, new_cap << 1,
        )
        self.let_cap = new_cap

    @dont_inline
    def _grow_proj_pairs(self):
        old_cap = self.proj_cap
        new_cap = old_cap << 1
        self.proj_pairs = _grow_u32_uninit(
            self.proj_pairs, old_cap << 1, new_cap << 1,
        )
        self.proj_cap = new_cap

    @dont_inline
    def _grow_level_ids(self, needed):
        old_cap = self.level_ids_cap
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
    def hdr(self, eidx):
        return _s32(self.nodes[eidx * 3])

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
        lbr = bvar_id + 1
        if lbr > DAG_LBR_MAX:
            lbr = DAG_LBR_MAX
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

    def clear_mat_cache(self):
        if self._mat_cache:
            self._mat_cache = {}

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
        AST objects, preserving DAG sharing and `_SHARED_BIT`."""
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
                sbit = _SHARED_BIT if (nhdr & DAG_SHARED_BIT) != 0 else 0
                if ntag == DAG_APP:
                    c1 = _s32(nodes[base + 1])
                    c2 = _s32(nodes[base + 2])
                    fn_e = cache.get(c1, None)
                    if fn_e is None:
                        fn_e = local[c1]
                    arg_e = cache.get(c2, None)
                    if arg_e is None:
                        arg_e = local[c2]
                    res = App(fn_e, arg_e, sbit)
                elif ntag == DAG_LAM or ntag == DAG_FORALL:
                    c1 = _s32(nodes[base + 1])
                    c2 = _s32(nodes[base + 2])
                    style = (nhdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
                    ty_e = cache.get(c1, None)
                    if ty_e is None:
                        ty_e = local[c1]
                    body_e = cache.get(c2, None)
                    if body_e is None:
                        body_e = local[c2]
                    if ntag == DAG_LAM:
                        res = _mk_lambda_flat(
                            Name.ANONYMOUS, style, ty_e, body_e, sbit,
                        )
                    else:
                        res = _mk_forall_flat(
                            Name.ANONYMOUS, style, ty_e, body_e, sbit,
                        )
                elif ntag == DAG_PROJ:
                    c1 = _s32(nodes[base + 1])
                    pidx = _s32(nodes[base + 2])
                    ppairs = self.proj_pairs
                    snidx = _s32(ppairs[pidx << 1])
                    fidx = _s32(ppairs[(pidx << 1) + 1])
                    sname = self.get_name(snidx)
                    se = cache.get(c1, None)
                    if se is None:
                        se = local[c1]
                    res = Proj(sname, fidx, se)
                elif ntag == DAG_LET:
                    c1 = _s32(nodes[base + 1])
                    pidx = _s32(nodes[base + 2])
                    lpairs = self.let_pairs
                    c2 = _s32(lpairs[pidx << 1])
                    c3 = _s32(lpairs[(pidx << 1) + 1])
                    ty_e = cache.get(c1, None)
                    if ty_e is None:
                        ty_e = local[c1]
                    val_e = cache.get(c2, None)
                    if val_e is None:
                        val_e = local[c2]
                    body_e = cache.get(c3, None)
                    if body_e is None:
                        body_e = local[c3]
                    res = Let(Name.ANONYMOUS, ty_e, val_e, body_e)
                else:
                    raise AssertionError(
                        "invalid FlatDAG tag %d at %d" % (ntag, nid),
                    )
                if cache_result and sbit != 0:
                    cache[nid] = res
                else:
                    local[nid] = res
        res = cache.get(root_id, None)
        if res is None:
            res = local[root_id]
        return res
