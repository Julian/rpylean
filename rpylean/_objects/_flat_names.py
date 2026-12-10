"""
Compact raw-memory table of ``{"in":...}`` export name definitions (`FlatNames`),
lazily materialized into `Name` objects on demand.
"""

from rpython.rlib.objectmodel import dont_inline, instantiate, specialize
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects._names import (
    Name,
    _mk_num_name_int,
    _mk_str_name,
)
from rpylean._rlib import rposix
from rpylean._rlib.rraw import (
    U32_ARRAY as _U32_ARRAY,
    alloc_u32 as _alloc_u32,
    free_u32 as _free_u32,
    grow_u32 as _grow_u32,
    s32 as _s32,
    u32 as _u32,
)


_U32_PTR = lltype.Ptr(_U32_ARRAY)
_MMAP_MIN_CAP = 65536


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
        'nodes', 'cap', '_mmap_bytes', '_str_mmap',
        'str_bufs', 'str_caps', 'str_len', '_freed',
    ]

    def __init__(self, initial_cap, initial_str_cap=65536):
        cap = initial_cap if initial_cap >= 64 else 64
        self.cap = cap
        nbytes = cap * 3 * rffi.sizeof(rffi.UINT)
        raw = rposix.mmap_private_anon(nbytes) if cap >= _MMAP_MIN_CAP else lltype.nullptr(rffi.VOIDP.TO)
        if raw:
            self.nodes = rffi.cast(_U32_PTR, raw)
            self._mmap_bytes = nbytes
        else:
            self.nodes = _alloc_u32(cap * 3)
            self._mmap_bytes = 0
        self._str_mmap = False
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
        fn._str_mmap = True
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
                if self._str_mmap:
                    rposix.munmap_raw(rffi.cast(rffi.VOIDP, b), caps[i])
                else:
                    lltype.free(b, flavor='raw')
        self.str_bufs = []
        self.str_caps = []
        self._mmap_bytes = 0
        self._str_mmap = False

    def __del__(self):
        self.free()

    @dont_inline
    def _grow_nodes(self, needed):
        old_cap = self.cap
        new_cap = old_cap << 1
        while new_cap <= needed:
            new_cap <<= 1
        if self._mmap_bytes > 0:
            nbytes = new_cap * 3 * rffi.sizeof(rffi.UINT)
            raw = rposix.mmap_private_anon(nbytes)
            if raw:
                new_nodes = rffi.cast(_U32_PTR, raw)
                new_mmap = nbytes
            else:
                new_nodes = _alloc_u32(new_cap * 3)
                new_mmap = 0
            rffi.c_memcpy(
                rffi.cast(rffi.VOIDP, new_nodes),
                rffi.cast(rffi.CONST_VOIDP, self.nodes),
                old_cap * 3 * rffi.sizeof(rffi.UINT),
            )
            rposix.munmap_raw(rffi.cast(rffi.VOIDP, self.nodes), self._mmap_bytes)
            self.nodes = new_nodes
            self._mmap_bytes = new_mmap
        else:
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
