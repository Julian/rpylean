"""
Unmanaged C-array helpers, raw-buffer utilities, unaligned loads, and
little-endian integer packing for RPython.

Each helper uses fast C/low-level primitives (``c_memset``, ``c_memcpy``,
``memmove``, ``llop.raw_load``) when translated and falls back to safe
pure-Python equivalents when running untranslated on PyPy.
"""

from __future__ import absolute_import

import sys

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    specialize,
    we_are_translated,
)
from rpython.rlib.rarithmetic import intmask, ovfcheck, r_uint, r_ulonglong
from rpython.rtyper.lltypesystem import llmemory, lltype, rffi
from rpython.rtyper.lltypesystem.lloperation import llop
from rpython.translator.tool.cbuild import ExternalCompilationInfo

from rpylean._rlib import rposix

IS_LITTLE_ENDIAN = sys.byteorder == "little"
IS_64BIT = sys.maxint > 2147483647

_ctz_eci = ExternalCompilationInfo(
    post_include_bits=[
        """
#if defined(__GNUC__) || defined(__clang__)
#define rlib_ctz64(x) ((Signed)__builtin_ctzll((unsigned long long)(x)))
#else
static inline Signed rlib_ctz64(Unsigned x) {
    Signed n = 0;
    while ((x & 1) == 0) { x >>= 1; n++; }
    return n;
}
#endif
"""
    ],
)

_c_ctz64 = rffi.llexternal(
    "rlib_ctz64",
    [lltype.Unsigned],
    lltype.Signed,
    compilation_info=_ctz_eci,
    _nowrapper=True,
    macro=True,
    releasegil=False,
    sandboxsafe=True,
)


@always_inline
def ctz64(x):
    """Count trailing zero bits of a non-zero unsigned 64-bit integer ``x``."""
    if we_are_translated():
        return _c_ctz64(x)
    n = 0
    while (x & r_uint(1)) == r_uint(0):
        x >>= 1
        n += 1
    return n


_sat_add_eci = ExternalCompilationInfo(
    includes=["stdint.h"],
    post_include_bits=[
        "RPY_EXTERN void rlib_sat_add_u8(unsigned char *dst, const unsigned char *src, intptr_t n);",
    ],
    separate_module_sources=["""
#include <stdint.h>

RPY_EXTERN void rlib_sat_add_u8(unsigned char *dst, const unsigned char *src, intptr_t n) {
    intptr_t i;
    for (i = 0; i < n; i++) {
        unsigned int s = (unsigned int)dst[i] + (unsigned int)src[i];
        dst[i] = (unsigned char)(s > 255u ? 255u : s);
    }
}
"""],
)

_c_sat_add_u8 = rffi.llexternal(
    "rlib_sat_add_u8",
    [rffi.UCHARP, rffi.UCHARP, lltype.Signed],
    lltype.Void,
    compilation_info=_sat_add_eci,
    _nowrapper=True,
    releasegil=False,
)


def sat_add_u8(dst, src, count):
    """Saturating byte-wise add: ``dst[i] = min(255, dst[i] + src[i])`` for
    ``0 <= i < count``."""
    if count <= 0:
        return
    if we_are_translated():
        _c_sat_add_u8(
            rffi.cast(rffi.UCHARP, dst),
            rffi.cast(rffi.UCHARP, src),
            count,
        )
        return
    i = 0
    while i < count:
        s = rffi.cast(lltype.Signed, dst[i]) + rffi.cast(lltype.Signed, src[i])
        dst[i] = rffi.cast(rffi.UCHAR, 255 if s > 255 else s)
        i += 1


_c_memmove = rffi.llexternal(
    "memmove",
    [rffi.VOIDP, rffi.CONST_VOIDP, rffi.SIZE_T],
    rffi.VOIDP,
    compilation_info=ExternalCompilationInfo(includes=["string.h"]),
    _nowrapper=True,
    releasegil=False,
    sandboxsafe=True,
)


@specialize.ll()
def _copy_raw_elems(dst, src, count, elem_size, force_memcpy=False):
    if count <= 0:
        return
    if we_are_translated() or force_memcpy:
        rffi.c_memcpy(
            rffi.cast(rffi.VOIDP, dst),
            rffi.cast(rffi.CONST_VOIDP, src),
            count * elem_size,
        )
    else:
        i = 0
        while i < count:
            dst[i] = src[i]
            i += 1


def _make_grow(alloc_fn, free_fn, elem_size, name):
    @dont_inline
    def grow(arr, used, cap):
        new = alloc_fn(cap)
        _copy_raw_elems(new, arr, used, elem_size)
        free_fn(arr)
        return new

    grow.__name__ = name
    return grow


def make_raw_array_ops(arr_type, elem_type, zero_val, suffix, with_uninit=False):
    """Build typed ``(alloc, [alloc_uninit,] free, zero, grow [, grow_uninit])``
    helpers for unmanaged ``flavor='raw'`` arrays of ``arr_type``."""
    elem_size = rffi.sizeof(elem_type)

    def alloc(n):
        return lltype.malloc(arr_type, n, flavor='raw', zero=True)

    def free(arr):
        lltype.free(arr, flavor='raw')

    def zero(arr, n):
        if n <= 0:
            return
        if we_are_translated():
            rffi.c_memset(
                rffi.cast(rffi.VOIDP, arr), 0, n * elem_size,
            )
        else:
            i = 0
            while i < n:
                arr[i] = zero_val
                i += 1

    grow = _make_grow(alloc, free, elem_size, "grow_" + suffix)

    alloc.__name__ = "alloc_" + suffix
    free.__name__ = "free_" + suffix
    zero.__name__ = "zero_" + suffix
    if not with_uninit:
        return alloc, free, zero, grow

    def alloc_uninit(n):
        return lltype.malloc(arr_type, n, flavor='raw', zero=False)

    grow_uninit = _make_grow(
        alloc_uninit, free, elem_size, "grow_" + suffix + "_uninit",
    )
    alloc_uninit.__name__ = "alloc_" + suffix + "_uninit"
    return alloc, alloc_uninit, free, zero, grow, grow_uninit


def make_mmap_array_ops(arr_type, elem_type, alloc_fn, free_fn, grow_fn, suffix):
    """Build ``(alloc_mmap, free_mmap, grow_mmap)`` helpers for a raw C array
    that uses anonymous demand-paged ``MAP_PRIVATE`` above ``min_mmap_bytes``
    and falls back to regular raw ``calloc`` for small buffers."""
    ptr_type = lltype.Ptr(arr_type)
    elem_size = rffi.sizeof(elem_type)

    def alloc_mmap(count, min_mmap_bytes=262144, max_fallback_bytes=0):
        if count <= 0:
            raise MemoryError()
        try:
            nbytes = ovfcheck(count * elem_size)
        except OverflowError:
            raise MemoryError()
        if nbytes >= min_mmap_bytes:
            raw = rposix.mmap_private_anon(nbytes)
            if raw:
                return rffi.cast(ptr_type, raw), nbytes
            if max_fallback_bytes > 0 and nbytes > max_fallback_bytes:
                raise MemoryError()
        return alloc_fn(count), 0

    def free_mmap(arr, mmap_bytes):
        if not arr:
            return
        if mmap_bytes > 0:
            rposix.munmap_raw(rffi.cast(rffi.VOIDP, arr), mmap_bytes)
        else:
            free_fn(arr)

    @dont_inline
    def grow_mmap(
        arr, old_count, old_mmap_bytes, new_count,
        min_mmap_bytes=262144, max_fallback_bytes=0,
    ):
        if new_count <= old_count:
            return arr, old_mmap_bytes
        try:
            new_nbytes = ovfcheck(new_count * elem_size)
        except OverflowError:
            raise MemoryError()
        if old_mmap_bytes > 0 or new_nbytes >= min_mmap_bytes:
            new_arr, new_mmap = alloc_mmap(
                new_count, min_mmap_bytes, max_fallback_bytes=max_fallback_bytes,
            )
            _copy_raw_elems(
                new_arr, arr, old_count, elem_size,
                force_memcpy=(old_mmap_bytes > 0 and new_mmap > 0),
            )
            free_mmap(arr, old_mmap_bytes)
            return new_arr, new_mmap
        return grow_fn(arr, old_count, new_count), 0

    alloc_mmap.__name__ = "alloc_" + suffix + "_mmap"
    free_mmap.__name__ = "free_" + suffix + "_mmap"
    grow_mmap.__name__ = "grow_" + suffix + "_mmap"
    return alloc_mmap, free_mmap, grow_mmap


def alloc_raw_buf(n):
    """Allocate an unmanaged raw ``CCHARP`` buffer of ``n`` bytes."""
    return lltype.malloc(rffi.CCHARP.TO, n, flavor='raw')


def free_raw_buf(buf):
    """Free an unmanaged raw ``CCHARP`` buffer."""
    lltype.free(buf, flavor='raw')


grow_raw_buf = _make_grow(alloc_raw_buf, free_raw_buf, 1, "grow_raw_buf")
grow_raw_buf.__doc__ = (
    "Allocate a new raw ``CCHARP`` buffer of ``cap`` bytes, copy ``used``\n"
    "bytes from ``buf``, free ``buf``, and return the new buffer."
)


def move_raw_buf(buf, dst_off, src_off, count):
    """Copy ``count`` bytes within raw ``CCHARP`` ``buf`` from ``src_off`` to
    ``dst_off``, handling overlapping ranges safely."""
    if count <= 0 or dst_off == src_off:
        return
    if we_are_translated():
        _c_memmove(
            rffi.cast(rffi.VOIDP, rffi.ptradd(buf, dst_off)),
            rffi.cast(rffi.CONST_VOIDP, rffi.ptradd(buf, src_off)),
            rffi.cast(rffi.SIZE_T, count),
        )
        return
    if dst_off < src_off:
        i = 0
        while i < count:
            buf[dst_off + i] = buf[src_off + i]
            i += 1
    else:
        i = count - 1
        while i >= 0:
            buf[dst_off + i] = buf[src_off + i]
            i -= 1


@always_inline
def copy_str_to_raw_buf(dst, dst_off, src):
    """Copy all bytes of Python ``str`` ``src`` into raw ``CCHARP`` ``dst``
    starting at byte offset ``dst_off``."""
    n = len(src)
    if n <= 0:
        return
    if we_are_translated():
        rffi.str2rawmem(src, rffi.ptradd(dst, dst_off), 0, n)
    else:
        i = 0
        while i < n:
            dst[dst_off + i] = src[i]
            i += 1


@always_inline
@specialize.argtype(2)
def copy_slice_to_raw_buf(dst, dst_off, src, src_off, count):
    """Copy ``count`` bytes from ``src[src_off:src_off + count]`` (a Python
    ``str`` or raw ``CCHARP``) into raw ``CCHARP`` ``dst`` at ``dst_off``."""
    if count <= 0:
        return
    if isinstance(src, str):
        if we_are_translated():
            rffi.str2rawmem(src, rffi.ptradd(dst, dst_off), src_off, count)
        else:
            i = 0
            while i < count:
                dst[dst_off + i] = src[src_off + i]
                i += 1
    elif we_are_translated():
        rffi.c_memcpy(
            rffi.cast(rffi.VOIDP, rffi.ptradd(dst, dst_off)),
            rffi.cast(rffi.CONST_VOIDP, rffi.ptradd(src, src_off)),
            rffi.cast(rffi.SIZE_T, count),
        )
    else:
        i = 0
        while i < count:
            dst[dst_off + i] = src[src_off + i]
            i += 1


@specialize.ll()
def trim_mmap_raw(arr, keep_elems, mmap_bytes):
    """Unmap the virtual tail of an ``mmap``-backed raw array beyond
    ``keep_elems`` elements.

    ``keep_elems`` must be positive and ``keep_elems * sizeof(elem)`` must be
    a multiple of the OS page size (unmapping ``keep_elems <= 0`` is refused
    so ``free_*_mmap`` never receives a dangling non-null pointer with
    ``mmap_bytes == 0``). Returns the new ``mmap_bytes`` (or the original
    ``mmap_bytes`` if nothing was unmapped or ``munmap`` failed).
    """
    if mmap_bytes <= 0 or keep_elems <= 0 or not arr:
        return mmap_bytes
    elem_size = rffi.sizeof(lltype.typeOf(arr).TO.OF)
    try:
        keep_bytes = ovfcheck(keep_elems * elem_size)
    except OverflowError:
        return mmap_bytes
    tail_bytes = mmap_bytes - keep_bytes
    if tail_bytes > 0:
        tail_ptr = rffi.ptradd(arr, keep_elems)
        if rposix.munmap_raw(rffi.cast(rffi.VOIDP, tail_ptr), tail_bytes) == 0:
            return keep_bytes
    return mmap_bytes


@always_inline
def get_2bit(arr, idx):
    """Read the 2-bit unsigned value (``0..3``) at slot ``idx`` in a raw ``U8_ARRAY``."""
    byte = rffi.cast(lltype.Signed, arr[idx >> 2])
    return (byte >> ((idx & 3) << 1)) & 3


@always_inline
def set_2bit(arr, idx, val):
    """Write a 2-bit unsigned value (``0..3``) to slot ``idx`` in a raw ``U8_ARRAY``."""
    byte_idx = idx >> 2
    shift = (idx & 3) << 1
    byte = rffi.cast(lltype.Signed, arr[byte_idx])
    byte = (byte & ~(3 << shift)) | ((val & 3) << shift)
    arr[byte_idx] = rffi.cast(rffi.UCHAR, byte)


def _make_load_uint(ll_type, nbytes, name, doc, require_64bit=False):
    @always_inline
    @specialize.argtype(0)
    def load_fn(buf, p):
        if require_64bit and not IS_64BIT:
            raise ValueError("%s requires a 64-bit platform" % name)
        if we_are_translated():
            val = llop.raw_load(ll_type, rffi.cast(llmemory.Address, buf), p)
            if ll_type is lltype.Unsigned:
                return val
            return rffi.cast(lltype.Unsigned, val)
        res = r_uint(0)
        if IS_LITTLE_ENDIAN:
            k = 0
            while k < nbytes:
                res |= r_uint(ord(buf[p + k])) << (k * 8)
                k += 1
        else:
            k = 0
            while k < nbytes:
                res = (res << 8) | r_uint(ord(buf[p + k]))
                k += 1
        return res

    load_fn.__name__ = name
    load_fn.__doc__ = doc
    return load_fn


load_u64 = _make_load_uint(
    lltype.Unsigned, 8, "load_u64",
    "Load an unaligned native-endian unsigned 64-bit word from ``buf`` at\n"
    "byte ``p``. Requires a 64-bit platform (``IS_64BIT``).",
    require_64bit=True,
)
load_u32 = _make_load_uint(
    rffi.UINT, 4, "load_u32",
    "Load an unaligned native-endian unsigned 32-bit word from ``buf`` at byte ``p``.",
)
load_u16 = _make_load_uint(
    rffi.USHORT, 2, "load_u16",
    "Load an unaligned native-endian unsigned 16-bit word from ``buf`` at byte ``p``.",
)


@always_inline
@specialize.argtype(0)
def load_u8(buf, p):
    """Load an unsigned byte (as signed int 0..255) from ``buf`` at ``p``."""
    if we_are_translated():
        return rffi.cast(
            lltype.Signed,
            llop.raw_load(rffi.UCHAR, rffi.cast(llmemory.Address, buf), p),
        )
    return ord(buf[p])


@specialize.argtype(0)
def slice_buf(buf, start, end):
    """Copy ``buf[start:end]`` from a raw pointer (or a Python ``str`` when
    untranslated) into a Python ``str``."""
    assert start >= 0
    n = end - start
    if n <= 0:
        return ""
    if we_are_translated() or not isinstance(buf, str):
        return rffi.charpsize2str(
            rffi.ptradd(rffi.cast(rffi.CCHARP, buf), start), n,
        )
    return buf[start:end]


def pack_u32_le(v):
    """Pack an unsigned 32-bit integer into a 4-byte little-endian ``str``."""
    return (
        chr(v & 0xFF)
        + chr((v >> 8) & 0xFF)
        + chr((v >> 16) & 0xFF)
        + chr((v >> 24) & 0xFF)
    )


def unpack_u32_le(buf, pos=0):
    """Unpack a 4-byte little-endian unsigned 32-bit integer from ``buf`` at
    ``pos``."""
    assert pos >= 0
    return (
        ord(buf[pos])
        | (ord(buf[pos + 1]) << 8)
        | (ord(buf[pos + 2]) << 16)
        | (ord(buf[pos + 3]) << 24)
    )


@always_inline
def unpack_u32_le_uint(buf, pos=0):
    """Unpack a 4-byte little-endian unsigned 32-bit integer as ``r_uint``
    (32-bit safe)."""
    assert pos >= 0
    return (
        r_uint(ord(buf[pos]))
        | (r_uint(ord(buf[pos + 1])) << 8)
        | (r_uint(ord(buf[pos + 2])) << 16)
        | (r_uint(ord(buf[pos + 3])) << 24)
    )


def unpack_u64_le_u64(buf, pos=0):
    """Unpack an 8-byte little-endian unsigned 64-bit integer as ``r_ulonglong``."""
    lo = r_ulonglong(unpack_u32_le_uint(buf, pos))
    hi = r_ulonglong(unpack_u32_le_uint(buf, pos + 4))
    return lo | (hi << 32)


def pack_u64_le(v):
    """Pack a 64-bit integer word into an 8-byte little-endian ``str``."""
    lo = intmask(v)
    hi = intmask(r_uint(v) >> 32) if IS_64BIT else 0
    return pack_u32_le(lo) + pack_u32_le(hi)


def unpack_u64_le(buf, pos=0):
    """Unpack an 8-byte little-endian integer word from ``buf`` at ``pos``."""
    lo = unpack_u32_le(buf, pos)
    if IS_64BIT:
        return intmask(r_uint(lo) | (r_uint(unpack_u32_le(buf, pos + 4)) << 32))
    return lo


SIGNED_ARRAY = rffi.CArray(lltype.Signed)
U32_ARRAY = rffi.CArray(rffi.UINT)
I32_ARRAY = rffi.CArray(rffi.INT)
U8_ARRAY = rffi.CArray(rffi.UCHAR)


@always_inline
def u32(x):
    return rffi.cast(rffi.UINT, x)


@always_inline
def i32(x):
    return rffi.cast(rffi.INT, x)


@always_inline
def s32(x):
    """Widen an unsigned 32-bit ``rffi.UINT`` element to ``lltype.Signed``.

    Kept distinct from :func:`si32` so RPython's annotator preserves
    monomorphic ``rffi.UINT`` (zero-extending) vs ``rffi.INT`` (sign-extending)
    call sites without widening or unifying signedness.
    """
    return rffi.cast(lltype.Signed, x)


@always_inline
def si32(x):
    """Widen a signed 32-bit ``rffi.INT`` element to ``lltype.Signed``.

    Kept distinct from :func:`s32` so RPython's annotator preserves
    sign-extension of ``rffi.INT`` separately from zero-extension of
    ``rffi.UINT``.
    """
    return rffi.cast(lltype.Signed, x)


(alloc_u32, alloc_u32_uninit, free_u32,
 zero_u32, grow_u32, grow_u32_uninit) = make_raw_array_ops(
    U32_ARRAY, rffi.UINT, u32(0), "u32", with_uninit=True,
)
alloc_i32, free_i32, zero_i32, grow_i32 = make_raw_array_ops(
    I32_ARRAY, rffi.INT, i32(0), "i32",
)
alloc_words, free_words, zero_words, grow_words = make_raw_array_ops(
    SIGNED_ARRAY, lltype.Signed, 0, "words",
)
alloc_u8, free_u8, _zero_u8, grow_u8 = make_raw_array_ops(
    U8_ARRAY, rffi.UCHAR, rffi.cast(rffi.UCHAR, 0), "u8",
)
del _zero_u8
alloc_u32_mmap, free_u32_mmap, grow_u32_mmap = make_mmap_array_ops(
    U32_ARRAY, rffi.UINT, alloc_u32, free_u32, grow_u32, "u32",
)
alloc_u8_mmap, free_u8_mmap, grow_u8_mmap = make_mmap_array_ops(
    U8_ARRAY, rffi.UCHAR, alloc_u8, free_u8, grow_u8, "u8",
)


_HALF_MAXINT = sys.maxint >> 1


@dont_inline
def _raise_memory_error():
    raise MemoryError()


@always_inline
def grow_u32_to(arr, used, cap, need):
    """Grow an uninitialized ``U32_ARRAY`` by powers of two until ``>= need``,
    preserving ``arr[:used]``, and return ``(new_arr, new_cap)``."""
    if cap > 0 and need <= cap:
        return arr, cap
    new_cap = cap if cap > 0 else 8
    while new_cap < need:
        if new_cap > _HALF_MAXINT:
            _raise_memory_error()
        new_cap <<= 1
    return grow_u32_uninit(arr, used, new_cap), new_cap
