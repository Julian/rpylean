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
    alloc_u32_mmap as _alloc_u32_mmap,
    free_u32_mmap as _free_u32_mmap,
    grow_u32_mmap as _grow_u32_mmap,
    s32 as _s32,
    u32 as _u32,
)


_MMAP_MIN_BYTES = 65536 * 3 * rffi.sizeof(rffi.UINT)
_MAX_FLAT_NAME_CAP = 1 << 30
_MAX_FLAT_STR_CAP = 1 << 30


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
        self._freed = True
        self.nodes = lltype.nullptr(_U32_ARRAY)
        self.cap = 0
        self._mmap_bytes = 0
        self._str_mmap = False
        self.str_bufs = []
        self.str_caps = []
        self.str_len = 0
        cap = initial_cap if initial_cap >= 64 else 64
        scap = initial_str_cap if initial_str_cap >= 4096 else 4096
        try:
            self.nodes, self._mmap_bytes = _alloc_u32_mmap(
                cap * 3, _MMAP_MIN_BYTES,
            )
            self.cap = cap
            sbuf = lltype.malloc(rffi.CCHARP.TO, scap, flavor='raw')
            self.str_bufs = [sbuf]
            self.str_caps = [scap]
            self._freed = False
        except BaseException:
            self._freed = False
            self.free()
            raise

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
            _free_u32_mmap(self.nodes, self._mmap_bytes)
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
        if needed >= _MAX_FLAT_NAME_CAP:
            raise MemoryError()
        old_cap = self.cap
        new_cap = old_cap
        while new_cap <= needed:
            if new_cap >= (_MAX_FLAT_NAME_CAP >> 1):
                new_cap = _MAX_FLAT_NAME_CAP
                break
            new_cap <<= 1
        self.nodes, self._mmap_bytes = _grow_u32_mmap(
            self.nodes, old_cap * 3, self._mmap_bytes, new_cap * 3,
            _MMAP_MIN_BYTES,
        )
        self.cap = new_cap

    @dont_inline
    def _grow_str_buf(self, needed):
        if needed > _MAX_FLAT_STR_CAP:
            raise MemoryError()
        old_cap = self.str_caps[0]
        new_cap = old_cap
        while new_cap < needed:
            if new_cap >= (_MAX_FLAT_STR_CAP >> 1):
                new_cap = _MAX_FLAT_STR_CAP
                break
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

    def parent_of(self, nidx):
        """Return the parent index stored at ``nidx``, or ``-1`` if unset."""
        if nidx < 0 or nidx >= self.cap:
            return -1
        w0 = _s32(self.nodes[nidx * 3])
        if w0 == 0:
            return -1
        return (w0 >> 1) - 1

    def build_from_parent(self, nidx, parent):
        """Materialize ``nidx`` given its already-materialized ``parent`` `Name`."""
        base = nidx * 3
        nodes = self.nodes
        w0 = _s32(nodes[base])
        if (w0 & 1) == 0:
            w1 = _s32(nodes[base + 1])
            sidx = (w1 >> 28) & 0xF
            slen = w1 & 0x0FFFFFFF
            soff = _s32(nodes[base + 2])
            s = rffi.charpsize2str(rffi.ptradd(self.str_bufs[sidx], soff), slen)
            return _mk_str_name(parent, s)
        hi = _s32(nodes[base + 1])
        lo = _s32(nodes[base + 2])
        val = (hi << 32) | (lo & 0xFFFFFFFF)
        return _mk_num_name_int(parent, val)

    def materialize(self, nidx, names):
        """Materialize ``nidx`` (and any unmaterialized ancestor prefixes) into
        ``names`` and return the resulting `Name`."""
        if nidx == 0:
            return Name.ANONYMOUS
        if nidx < 0:
            raise OutOfOrderDAG()
        if nidx < len(names):
            existing = names[nidx]
            if existing is not Name.ANONYMOUS:
                return existing
        parent_id = self.parent_of(nidx)
        if parent_id < 0 or parent_id == nidx:
            raise OutOfOrderDAG()
        if parent_id == 0:
            parent = Name.ANONYMOUS
        elif parent_id < len(names) and names[parent_id] is not Name.ANONYMOUS:
            parent = names[parent_id]
        else:
            parent = None
        if parent is not None:
            nm = self.build_from_parent(nidx, parent)
            while len(names) <= nidx:
                names.append(Name.ANONYMOUS)
            names[nidx] = nm
            return nm
        # Iterative ancestor walk so arbitrarily deep name chains cannot
        # overflow the C stack (and cyclic corrupt inputs fail cleanly).
        chain = [nidx]
        cur = parent_id
        max_cid = nidx
        base_nm = Name.ANONYMOUS
        cap = self.cap
        while cur != 0:
            if cur < len(names):
                existing = names[cur]
                if existing is not Name.ANONYMOUS:
                    base_nm = existing
                    break
            if len(chain) >= cap:
                raise OutOfOrderDAG()
            chain.append(cur)
            if cur > max_cid:
                max_cid = cur
            nxt = self.parent_of(cur)
            if nxt < 0 or nxt == cur:
                raise OutOfOrderDAG()
            cur = nxt
        while len(names) <= max_cid:
            names.append(Name.ANONYMOUS)
        nm = base_nm
        i = len(chain) - 1
        while i >= 0:
            cid = chain[i]
            nm = self.build_from_parent(cid, nm)
            names[cid] = nm
            i -= 1
        return nm
