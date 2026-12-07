"""
Unmanaged C-array helpers, raw-buffer utilities, unaligned loads, and
little-endian integer packing for RPython.

Each helper uses fast C/low-level primitives (``c_memset``, ``c_memcpy``,
``llop.raw_load``) when translated and falls back to safe pure-Python
equivalents when running untranslated on PyPy.
"""

from __future__ import absolute_import

import sys

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    specialize,
    we_are_translated,
)
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import llmemory, lltype, rffi
from rpython.rtyper.lltypesystem.lloperation import llop
from rpython.translator.tool.cbuild import ExternalCompilationInfo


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


def make_raw_array_ops(arr_type, elem_type, zero_val, suffix, with_uninit=False):
    """Build typed ``(alloc, [alloc_uninit,] free, zero, grow [, grow_uninit])``
    helpers for unmanaged ``flavor='raw'`` arrays of ``arr_type``."""
    def alloc(n):
        return lltype.malloc(arr_type, n, flavor='raw', zero=True)

    def free(arr):
        lltype.free(arr, flavor='raw')

    def zero(arr, n):
        if n <= 0:
            return
        if we_are_translated():
            rffi.c_memset(
                rffi.cast(rffi.VOIDP, arr), 0, n * rffi.sizeof(elem_type),
            )
        else:
            i = 0
            while i < n:
                arr[i] = zero_val
                i += 1

    def grow(arr, used, cap):
        new = alloc(cap)
        if used > 0:
            if we_are_translated():
                rffi.c_memcpy(
                    rffi.cast(rffi.VOIDP, new),
                    rffi.cast(rffi.CONST_VOIDP, arr),
                    used * rffi.sizeof(elem_type),
                )
            else:
                i = 0
                while i < used:
                    new[i] = arr[i]
                    i += 1
        free(arr)
        return new

    alloc.__name__ = "alloc_" + suffix
    free.__name__ = "free_" + suffix
    zero.__name__ = "zero_" + suffix
    grow.__name__ = "grow_" + suffix
    if not with_uninit:
        return alloc, free, zero, grow

    def alloc_uninit(n):
        return lltype.malloc(arr_type, n, flavor='raw', zero=False)

    def grow_uninit(arr, used, cap):
        new = alloc_uninit(cap)
        if used > 0:
            if we_are_translated():
                rffi.c_memcpy(
                    rffi.cast(rffi.VOIDP, new),
                    rffi.cast(rffi.CONST_VOIDP, arr),
                    used * rffi.sizeof(elem_type),
                )
            else:
                i = 0
                while i < used:
                    new[i] = arr[i]
                    i += 1
        free(arr)
        return new

    alloc_uninit.__name__ = "alloc_" + suffix + "_uninit"
    grow_uninit.__name__ = "grow_" + suffix + "_uninit"
    return alloc, alloc_uninit, free, zero, grow, grow_uninit


@dont_inline
def grow_raw_buf(buf, used, cap):
    """Allocate a new raw ``CCHARP`` buffer of ``cap`` bytes, copy ``used``
    bytes from ``buf``, free ``buf``, and return the new buffer."""
    new_buf = lltype.malloc(rffi.CCHARP.TO, cap, flavor='raw')
    if used > 0:
        if we_are_translated():
            rffi.c_memcpy(
                rffi.cast(rffi.VOIDP, new_buf),
                rffi.cast(rffi.CONST_VOIDP, buf),
                used,
            )
        else:
            i = 0
            while i < used:
                new_buf[i] = buf[i]
                i += 1
    lltype.free(buf, flavor='raw')
    return new_buf


def move_raw_buf(buf, dst_off, src_off, count):
    """Copy ``count`` bytes within raw ``CCHARP`` ``buf`` from ``src_off`` to
    ``dst_off``, handling overlapping ranges safely."""
    if count <= 0 or dst_off == src_off:
        return
    if we_are_translated() and (
        dst_off + count <= src_off or src_off + count <= dst_off
    ):
        rffi.c_memcpy(
            rffi.cast(rffi.VOIDP, rffi.ptradd(buf, dst_off)),
            rffi.cast(rffi.CONST_VOIDP, rffi.ptradd(buf, src_off)),
            count,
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


def copy_str_to_raw_buf(dst, dst_off, src):
    """Copy all bytes of Python ``str`` ``src`` into raw ``CCHARP`` ``dst``
    starting at byte offset ``dst_off``."""
    n = len(src)
    if n <= 0:
        return
    if we_are_translated():
        with rffi.scoped_nonmovingbuffer(src) as ptr:
            rffi.c_memcpy(
                rffi.cast(rffi.VOIDP, rffi.ptradd(dst, dst_off)),
                rffi.cast(rffi.CONST_VOIDP, ptr),
                n,
            )
    else:
        i = 0
        while i < n:
            dst[dst_off + i] = src[i]
            i += 1


@always_inline
@specialize.argtype(0)
def load_u64(buf, p):
    """Load an unaligned native-endian unsigned 64-bit word from ``buf`` at
    byte ``p``. Requires a 64-bit platform (``IS_64BIT``)."""
    if not IS_64BIT:
        raise ValueError("load_u64 requires a 64-bit platform")
    if we_are_translated():
        return llop.raw_load(
            lltype.Unsigned, rffi.cast(llmemory.Address, buf), p,
        )
    if IS_LITTLE_ENDIAN:
        return (
            r_uint(ord(buf[p]))
            | (r_uint(ord(buf[p + 1])) << 8)
            | (r_uint(ord(buf[p + 2])) << 16)
            | (r_uint(ord(buf[p + 3])) << 24)
            | (r_uint(ord(buf[p + 4])) << 32)
            | (r_uint(ord(buf[p + 5])) << 40)
            | (r_uint(ord(buf[p + 6])) << 48)
            | (r_uint(ord(buf[p + 7])) << 56)
        )
    return (
        (r_uint(ord(buf[p])) << 56)
        | (r_uint(ord(buf[p + 1])) << 48)
        | (r_uint(ord(buf[p + 2])) << 40)
        | (r_uint(ord(buf[p + 3])) << 32)
        | (r_uint(ord(buf[p + 4])) << 24)
        | (r_uint(ord(buf[p + 5])) << 16)
        | (r_uint(ord(buf[p + 6])) << 8)
        | r_uint(ord(buf[p + 7]))
    )


@always_inline
@specialize.argtype(0)
def load_u32(buf, p):
    """Load an unaligned native-endian unsigned 32-bit word from ``buf`` at
    byte ``p``."""
    if we_are_translated():
        return rffi.cast(
            lltype.Unsigned,
            llop.raw_load(rffi.UINT, rffi.cast(llmemory.Address, buf), p),
        )
    if IS_LITTLE_ENDIAN:
        return (
            r_uint(ord(buf[p]))
            | (r_uint(ord(buf[p + 1])) << 8)
            | (r_uint(ord(buf[p + 2])) << 16)
            | (r_uint(ord(buf[p + 3])) << 24)
        )
    return (
        (r_uint(ord(buf[p])) << 24)
        | (r_uint(ord(buf[p + 1])) << 16)
        | (r_uint(ord(buf[p + 2])) << 8)
        | r_uint(ord(buf[p + 3]))
    )


@always_inline
@specialize.argtype(0)
def load_u16(buf, p):
    """Load an unaligned native-endian unsigned 16-bit word from ``buf`` at
    byte ``p``."""
    if we_are_translated():
        return rffi.cast(
            lltype.Unsigned,
            llop.raw_load(rffi.USHORT, rffi.cast(llmemory.Address, buf), p),
        )
    if IS_LITTLE_ENDIAN:
        return r_uint(ord(buf[p])) | (r_uint(ord(buf[p + 1])) << 8)
    return (r_uint(ord(buf[p])) << 8) | r_uint(ord(buf[p + 1]))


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


SIGNED_ARRAY = rffi.CArray(lltype.Signed)
U32_ARRAY = rffi.CArray(rffi.UINT)
I32_ARRAY = rffi.CArray(rffi.INT)


@always_inline
def u32(x):
    return rffi.cast(rffi.UINT, x)


@always_inline
def i32(x):
    return rffi.cast(rffi.INT, x)


@always_inline
def s32(x):
    return rffi.cast(lltype.Signed, x)


@always_inline
def si32(x):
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
