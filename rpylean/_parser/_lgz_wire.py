"""
Wire-level constants, header reader, backref table, and lazy `Name` pool
for `LGZ` (`LGZ!`/`LGZ1`/`LGZ2`/`LGZ3`) compressed `.olean` streams.

Leaf module inside `rpylean._parser`: imports only `FlatNames`, `Name`,
`_rlib`, and `LtarError`.
"""

from __future__ import absolute_import

import sys

from rpython.rlib.objectmodel import always_inline, dont_inline, specialize
from rpython.rlib.rarithmetic import intmask, r_uint, r_ulonglong
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects._flat_names import FlatNames
from rpylean._objects._names import Name
from rpylean._rlib import rraw
from rpylean._rlib.rraw import (
    U8_ARRAY as _U8_ARRAY,
    U32_ARRAY as _U32_ARRAY,
    alloc_u8_mmap as _alloc_u8_mmap,
    alloc_u32_mmap as _alloc_u32_mmap,
    free_u8_mmap as _free_u8_mmap,
    free_u32_mmap as _free_u32_mmap,
    grow_u8_mmap as _grow_u8_mmap,
    grow_u32_mmap as _grow_u32_mmap,
    s32 as _s32,
    u32 as _u32,
)
from rpylean.exceptions import LtarError

_MAX_SIGNED = r_ulonglong(sys.maxint)
_MAX_LGZ_DEPTH = 32768
_MAX_MPZ_LIMBS = 4096
_MAX_PROJ_IDX = (1 << 31) - 1
_MAX_NAME_STR_LEN = (1 << 28) - 1
_MAX_NAME_STR_TOTAL = (1 << 30) - 1
_SPECULATIVE_FALLBACK_MAX = 16 * 1024 * 1024

#: Backref value tags stored in `_BackrefTable.kinds`.
_BK_NONE = 0
_BK_EXPR = 1
_BK_NAME = 2
_BK_LEVEL = 3
_BK_STR = 4
_BK_SCALAR = 5
_BK_MPZ = 6
_BK_OBJ = 7
_BK_DECL = 8
_BK_CVAL = 9
_BK_CONSTANTS_ARR = 10
_BK_BYTES = 11

#: Top-level LGZ object opcodes.
_OP_ARRAY = 0x00
_OP_CTOR_LONG = 0x10
_OP_BYTE_ARRAY = 0x20
_OP_CSTR = 0x30
_OP_MPZ = 0x40
_OP_WRAP_50 = 0x50
_OP_WRAP_60 = 0x60
_OP_WRAP_70 = 0x70
_OP_EXPRISH = 0x80
_OP_WRAP_90 = 0x90
_OP_SCALAR_ARRAY = 0xA0
_OP_STR = 0xB0
_OP_CTOR_SHORT_MAX = 0xCF
_OP_SCALAR_ZERO = 0xD0
_OP_SCALAR_INLINE_MAX = 0xEF
_OP_BREF_INLINE_BASE = 0xF0
_OP_BREF_INLINE_MASK = 0xF8
_OP_I8 = 0xF8
_OP_I16 = 0xF9
_OP_I32 = 0xFA
_OP_I64 = 0xFB
_OP_BREF_U8 = 0xFC
_OP_BREF_U16 = 0xFD
_OP_BREF_U32 = 0xFE
_OP_SHARE = 0xFF

#: LGZ exprish opcodes (following `_OP_EXPRISH` / inside exprish subtrees).
_EOP_NAME_STR = 0x00
_EOP_NAME_NUM = 0x01
_EOP_LEVEL_SUCC = 0x02
_EOP_LEVEL_MAX = 0x03
_EOP_LEVEL_IMAX = 0x04
_EOP_LEVEL_PARAM = 0x05
_EOP_LEVEL_MVAR = 0x06
_EOP_BVAR = 0x07
_EOP_FVAR = 0x08
_EOP_MVAR = 0x09
_EOP_SORT = 0x0A
_EOP_LIT = 0x0B
_EOP_MDATA = 0x0C
_EOP_PROJ = 0x0D
_EOP_LET = 0x0E
_EOP_LET_NONDEP = 0x0F
_EOP_BINDER_BASE = 0x18
_EOP_BINDER_MASK = 0xF8
_EOP_FORALL_BASE = 0x1C
_EOP_OBJ_ESCAPE = 0x20
_EOP_APP_MIN = 0x21
_EOP_APP_MAX = 0x3F
_EOP_CONST_APP_BASE = 0x40
_EOP_CONST_APP_MAX = 0x5F
_EOP_APP_ARITY_MASK = 0x1F

_SCALAR_NAT_MASK = (
    r_uint(0x7FFFFFFFFFFFFFFF) if rraw.IS_64BIT else r_uint(0x7FFFFFFF)
)


@always_inline
def _unbox_scalar_nat(val):
    """Recover the unsigned 63-bit Lean scalar `Nat` from `leangz`'s
    signed-shifted ``i64`` encoding (``lean_unbox(((val << 1) | 1))``)."""
    return intmask(r_uint(val) & _SCALAR_NAT_MASK)


@always_inline
def _unpack_u32_le_uint(s, pos):
    """Unpack a little-endian unsigned 32-bit word as `r_uint` (32-bit safe)."""
    return (
        r_uint(ord(s[pos]))
        | (r_uint(ord(s[pos + 1])) << 8)
        | (r_uint(ord(s[pos + 2])) << 16)
        | (r_uint(ord(s[pos + 3])) << 24)
    )


@always_inline
def _sc_byte(sc0, shift):
    return intmask((sc0 >> shift) & r_ulonglong(0xFF))


@always_inline
@specialize.argtype(0, 1)
def _append_idx(lst, item):
    idx = len(lst)
    lst.append(item)
    return idx


def read_lgz_header(zr):
    """Read and validate the `LGZ!`..`LGZ3` header, returning ``uncomp_size``."""
    magic = zr.read_bytes(4)
    if magic != "LGZ!" and magic != "LGZ1" and magic != "LGZ2" and magic != "LGZ3":
        raise LtarError("unexpected LGZ magic '%s'" % magic)
    zr.read_u32_le()  # lean_base_off
    uncomp_u64 = zr.read_u64_le()
    if uncomp_u64 > _MAX_SIGNED:
        raise LtarError("LGZ uncompressed size out of range")
    uncomp_size = intmask(uncomp_u64)
    if magic != "LGZ!":
        zr.skip(40)  # git hash (LGZ1/LGZ2/LGZ3)
    if magic == "LGZ2" or magic == "LGZ3":
        zr.read_u8()  # flags
        zr.skip(33 if zr.read_u8() == 0 else 3)
    return uncomp_size


# ---- Unmanaged 5 B/entry backref table (`0xff` objects) -------------------

class _BackrefTable(object):
    """Flat unmanaged table of `0xff`-shared LGZ objects (5 bytes/entry)."""

    _attrs_ = ['kinds', 'vals', 'length', 'cap', '_k_mmap', '_v_mmap', '_freed']

    def __init__(self, initial_cap, max_fallback_bytes=0):
        self._freed = True
        self.kinds = lltype.nullptr(_U8_ARRAY)
        self.vals = lltype.nullptr(_U32_ARRAY)
        self.length = 0
        self.cap = 0
        self._k_mmap = 0
        self._v_mmap = 0
        cap = initial_cap if initial_cap >= 1024 else 1024
        try:
            self.kinds, self._k_mmap = _alloc_u8_mmap(
                cap, max_fallback_bytes=max_fallback_bytes,
            )
            self.vals, self._v_mmap = _alloc_u32_mmap(
                cap, max_fallback_bytes=max_fallback_bytes,
            )
            self.cap = cap
            self._freed = False
        except BaseException:
            self._freed = False
            self.free()
            raise

    def free(self):
        if self._freed:
            return
        self._freed = True
        if self.kinds:
            _free_u8_mmap(self.kinds, self._k_mmap)
            self.kinds = lltype.nullptr(_U8_ARRAY)
            self._k_mmap = 0
        if self.vals:
            _free_u32_mmap(self.vals, self._v_mmap)
            self.vals = lltype.nullptr(_U32_ARRAY)
            self._v_mmap = 0
        self.cap = 0
        self.length = 0

    @dont_inline
    def _grow(self):
        old_cap = self.cap
        if old_cap >= (1 << 30):
            raise LtarError("LGZ backref table overflow")
        new_cap = old_cap << 1
        self.kinds, self._k_mmap = _grow_u8_mmap(
            self.kinds, old_cap, self._k_mmap, new_cap,
        )
        self.vals, self._v_mmap = _grow_u32_mmap(
            self.vals, old_cap, self._v_mmap, new_cap,
        )
        self.cap = new_cap

    @always_inline
    def push(self, kind, val):
        idx = self.length
        if idx >= self.cap:
            self._grow()
        self.kinds[idx] = rffi.cast(rffi.UCHAR, kind)
        self.vals[idx] = _u32(val)
        self.length = idx + 1

    @dont_inline
    def _raise_bref_oob(self, idx):
        raise LtarError(
            "LGZ backref index %d out of range (%d)" % (idx, self.length)
        )

    @always_inline
    def get_kind(self, idx):
        if r_uint(idx) >= r_uint(self.length):
            self._raise_bref_oob(idx)
        return rffi.cast(lltype.Signed, self.kinds[idx])

    @always_inline
    def get_val(self, idx):
        return _s32(self.vals[idx])


# ---- Lazy LGZ name pool backed by FlatNames -------------------------------

class _NamePool(object):
    """Stores LGZ `Name` nodes in `FlatNames`, materializing into `dag.names`
    only on demand so unshared binder names never allocate GC `Name` objects."""

    _attrs_ = [
        'dag', 'flat', 'next_id', 'to_dag', 'to_dag_cap', '_to_dag_mmap',
        'big_names', '_freed',
    ]

    def __init__(self, dag, initial_cap=4096):
        self._freed = True
        self.dag = dag
        self.flat = None
        self.to_dag = lltype.nullptr(_U32_ARRAY)
        self.to_dag_cap = 0
        self._to_dag_mmap = 0
        self.next_id = 1  # 0 = Name.ANONYMOUS
        self.big_names = {}
        try:
            self.flat = FlatNames(initial_cap, initial_str_cap=65536)
            cap = initial_cap if initial_cap >= 64 else 64
            self.to_dag, self._to_dag_mmap = _alloc_u32_mmap(cap)
            self.to_dag_cap = cap
            self._freed = False
        except BaseException:
            self._freed = False
            self.free()
            raise

    def free(self):
        if self._freed:
            return
        self._freed = True
        if self.flat is not None:
            self.flat.free()
            self.flat = None
        if self.to_dag:
            _free_u32_mmap(self.to_dag, self._to_dag_mmap)
            self.to_dag = lltype.nullptr(_U32_ARRAY)
            self._to_dag_mmap = 0
        self.to_dag_cap = 0
        self.big_names = None

    @dont_inline
    def _grow_to_dag(self, needed):
        old_cap = self.to_dag_cap
        new_cap = old_cap << 1
        while new_cap <= needed:
            if new_cap >= (1 << 30):
                raise LtarError("name pool overflow")
            new_cap <<= 1
        self.to_dag, self._to_dag_mmap = _grow_u32_mmap(
            self.to_dag, old_cap, self._to_dag_mmap, new_cap,
        )
        self.to_dag_cap = new_cap

    def _alloc_tid(self):
        tid = self.next_id
        if tid >= (1 << 30):
            raise LtarError("name pool overflow")
        self.next_id = tid + 1
        return tid

    def add_str(self, parent_tid, s):
        slen = len(s)
        if slen > _MAX_NAME_STR_LEN or slen > _MAX_NAME_STR_TOTAL - self.flat.str_len:
            raise LtarError("Name string length exceeds FlatNames limit")
        tid = self._alloc_tid()
        self.flat.set_str(tid, parent_tid, s, 0, slen)
        return tid

    def add_num_int(self, parent_tid, val):
        tid = self._alloc_tid()
        self.flat.set_num(tid, parent_tid, val)
        return tid

    def add_num_big(self, parent_tid, big):
        if big.get_sign() < 0:
            raise LtarError("negative MPZ Nat in Name.num")
        try:
            val = big.toint()
        except OverflowError:
            tid = self._alloc_tid()
            parent = self.materialize_obj(parent_tid)
            self.big_names[tid] = parent.num_child(big)
            return tid
        return self.add_num_int(parent_tid, val)

    @always_inline
    def to_dag_idx(self, tid):
        if tid == 0:
            return 0
        if r_uint(tid) < r_uint(self.to_dag_cap):
            cached = _s32(self.to_dag[tid])
            if cached != 0:
                return cached - 1
        return self._to_dag_idx_slow(tid)

    @dont_inline
    def _to_dag_idx_slow(self, tid):
        dag = self.dag
        big = self.big_names.get(tid, None)
        if big is not None:
            dnidx = dag._intern_name(big)
            if tid >= self.to_dag_cap:
                self._grow_to_dag(tid)
            self.to_dag[tid] = _u32(dnidx + 1)
            return dnidx
        flat = self.flat
        chain = []
        cur = tid
        base_nm = Name.ANONYMOUS
        dnidx = 0
        while cur != 0:
            if r_uint(cur) < r_uint(self.to_dag_cap):
                cached = _s32(self.to_dag[cur])
                if cached != 0:
                    dnidx = cached - 1
                    base_nm = dag.names[dnidx]
                    break
            big_cur = self.big_names.get(cur, None)
            if big_cur is not None:
                base_nm = big_cur
                break
            chain.append(cur)
            parent_id = flat.parent_of(cur)
            if parent_id < 0 or parent_id >= cur:
                raise LtarError("uninitialized Name backref %d" % cur)
            cur = parent_id
        if tid >= self.to_dag_cap:
            self._grow_to_dag(tid)
        nm = base_nm
        i = len(chain) - 1
        while i >= 0:
            cid = chain[i]
            nm = flat.build_from_parent(cid, nm)
            dnidx = dag._intern_name(nm)
            self.to_dag[cid] = _u32(dnidx + 1)
            i -= 1
        return dnidx

    @always_inline
    def materialize_obj(self, tid):
        """Return the globally hash-consed `Name` for temp slot ``tid``."""
        if tid == 0:
            return Name.ANONYMOUS
        return self.dag.names[self.to_dag_idx(tid)]


class _LgzObj(object):
    """Generic representation for `0xff`-shared Ctors/Arrays and transient
    plain-Ctor fallbacks. ``tag == -1`` denotes an Array; ``0..255`` a Ctor."""

    _attrs_ = [
        'tag', 'field_kinds', 'field_vals', 'scalars',
        'cached_lidxs', 'cached_has_lp',
        'cached_nid', 'cached_lidx', 'cached_tid',
    ]

    def __init__(self, tag, field_kinds, field_vals, scalars):
        self.tag = tag
        self.field_kinds = field_kinds
        self.field_vals = field_vals
        self.scalars = scalars
        self.cached_lidxs = None
        self.cached_has_lp = False
        # -2 = uncached, -1 = non-kernel invalid, >= 0 = cached index/nid.
        self.cached_nid = -2
        self.cached_lidx = -2
        self.cached_tid = -1


class _LgzCVal(object):
    """Cached `0xff`-shared `ConstantVal` (reused across LGZ3 parts)."""

    _attrs_ = ['name', 'levels', 'type_id']

    def __init__(self, name, levels, type_id):
        self.name = name
        self.levels = levels
        self.type_id = type_id
