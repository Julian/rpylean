"""
Word-at-a-time (SWAR) byte scanning and branchless ASCII decimal integer
parsing primitives for RPython.

All buffer helpers are ``@specialize.argtype(0)`` over raw ``CCHARP`` pointers
and Python ``str`` buffers, using 64-bit little-endian word loads from
:mod:`rpylean._rlib.rraw` when available and falling back cleanly on 32-bit or
big-endian platforms.
"""

from __future__ import absolute_import

import sys

from rpython.rlib.objectmodel import always_inline, dont_inline, specialize
from rpython.rlib.rarithmetic import intmask, r_uint

from rpylean._rlib.rraw import (
    IS_64BIT as _IS_64BIT,
    IS_LITTLE_ENDIAN as _IS_LITTLE_ENDIAN,
    ctz64 as _ctz64,
    load_u8 as _load_u8,
    load_u64 as _load_u64,
)

USE_FAST_WORDS = _IS_LITTLE_ENDIAN and _IS_64BIT

_MAX_DIV10 = sys.maxint // 10
_MAX_MOD10 = sys.maxint % 10

MASK48 = r_uint(0xffffffffffff) if _IS_64BIT else r_uint(0)
MASK56 = r_uint(0xffffffffffffff) if _IS_64BIT else r_uint(0)
U64_NL = r_uint(0x0a0a0a0a0a0a0a0a) if _IS_64BIT else r_uint(0)
U64_01 = r_uint(0x0101010101010101) if _IS_64BIT else r_uint(0)
U64_06 = r_uint(0x0606060606060606) if _IS_64BIT else r_uint(0)
U64_30 = r_uint(0x3030303030303030) if _IS_64BIT else r_uint(0)
U64_80 = r_uint(0x8080808080808080) if _IS_64BIT else r_uint(0)
U64_F0 = r_uint(0xf0f0f0f0f0f0f0f0) if _IS_64BIT else r_uint(0)
U64_00FF = r_uint(0x00ff00ff00ff00ff) if _IS_64BIT else r_uint(0)
U64_0000FFFF = r_uint(0x0000ffff0000ffff) if _IS_64BIT else r_uint(0)


def pack_word(s):
    """Pack a 1..8-byte ASCII string into a little-endian ``r_uint`` constant."""
    assert 1 <= len(s) <= 8
    if len(s) > 4 and not _IS_64BIT:
        return r_uint(0)
    val = r_uint(0)
    for i, ch in enumerate(s):
        val |= r_uint(ord(ch)) << (8 * i)
    return val


@always_inline
@specialize.argtype(0)
def rfind_nl(buf, start, end):
    """Return index of the last ``'\\n'`` in ``buf[start:end]``, or ``-1``."""
    p = end - 1
    while p >= start:
        if _load_u8(buf, p) == 10:
            return p
        p -= 1
    return -1


@always_inline
def first_msb_byte_idx(mask):
    """Return byte index ``0..7`` of the lowest non-zero byte in a non-zero
    SWAR mask (typically with bit 7 set in matching bytes)."""
    return _ctz64(mask) >> 3


@specialize.argtype(0)
def find_nl(line, p, end):
    """Return the index right after the next ``'\\n'`` in ``line[p:end]``,
    or ``end``."""
    if USE_FAST_WORDS:
        while p + 8 <= end:
            x = _load_u64(line, p) ^ U64_NL
            m = (x - U64_01) & (~x) & U64_80
            if m != r_uint(0):
                return p + first_msb_byte_idx(m) + 1
            p += 8
    while p < end:
        if _load_u8(line, p) == 10:
            return p + 1
        p += 1
    return end


@dont_inline
@specialize.argtype(0)
def _read_uint_tail_val(line, p, end):
    """Scalar fallback returning the parsed uint (or ``-1``) for the last 7
    bytes of a buffer or >=9-digit integers. Returning a bare scalar keeps
    :func:`read_uint`'s 2-tuple return 100% unboxed by RPython malloc_removal."""
    if p >= end:
        return -1
    d = _load_u8(line, p) - 48
    if r_uint(d) > r_uint(9):
        return -1
    val = d
    p += 1
    while p < end:
        d = _load_u8(line, p) - 48
        if r_uint(d) > r_uint(9):
            break
        if val > _MAX_DIV10 or (val == _MAX_DIV10 and d > _MAX_MOD10):
            return -1
        val = val * 10 + d
        p += 1
    return val


@always_inline
def swar_parse_8(a):
    """Convert 8 ASCII digit offsets ``0..9`` packed in a 64-bit word to int."""
    v = ((a * r_uint(0x0A01)) >> 8) & U64_00FF
    v = ((v * r_uint(0x00640001)) >> 16) & U64_0000FFFF
    return intmask((v & r_uint(0xFFFF)) * r_uint(10000) + (v >> 32))


@dont_inline
@specialize.argtype(0)
def _read_uint_swar_u64_9_10(line, p, a, d8):
    """Outlined 9..10-digit tail (``>= 10^8``) for :func:`read_uint` /
    :func:`read_uint_u64` (returns bare packed ``(val << 1) | is_10_digit``,
    or ``-1`` on >=11 digits)."""
    val = swar_parse_8(a) * 10 + d8
    d9 = _load_u8(line, p) - 48
    if r_uint(d9) > r_uint(9):
        return val << 1
    val = val * 10 + d9
    if r_uint(_load_u8(line, p + 1) - 48) <= r_uint(9):
        return -1
    return (val << 1) | 1


@dont_inline
@specialize.argtype(0)
def skip_uint_tail(line, p, end):
    if p >= end or r_uint(_load_u8(line, p) - 48) > r_uint(9):
        return -1
    p += 1
    while p < end and r_uint(_load_u8(line, p) - 48) <= r_uint(9):
        p += 1
    return p


@always_inline
@specialize.argtype(0)
def read_uint(line, p, end):
    """Parse an unsigned ASCII decimal integer starting at ``p``.

    Returns ``(val, next_pos)``, or ``(-1, p)`` on mismatch/overflow.
    On 64-bit little-endian targets with >= 8 bytes remaining, uses a
    branchless SWAR 8-byte detector and parallel decimal multiply-add
    conversion (eliminating variable-length loop exit mispredictions).
    """
    if USE_FAST_WORDS and p + 8 <= end:
        w = _load_u64(line, p)
        a = w ^ U64_30
        non_digit = (a | (a + U64_06)) & U64_F0
        if non_digit != r_uint(0):
            if (non_digit & r_uint(0xF0)) != r_uint(0):
                return -1, p
            k = first_msb_byte_idx(non_digit)
            a = a << ((8 - k) << 3)
            return swar_parse_8(a), p + k
        p8 = p + 8
        if p8 == end:
            return swar_parse_8(a), p8
        d8 = _load_u8(line, p8) - 48
        if r_uint(d8) > r_uint(9):
            return swar_parse_8(a), p8
        if p8 + 3 <= end:
            r = _read_uint_swar_u64_9_10(line, p8 + 1, a, d8)
            if r >= 0:
                return r >> 1, p8 + 1 + (r & 1)
    val = _read_uint_tail_val(line, p, end)
    if val < 0:
        return -1, p
    return val, skip_uint_tail(line, p, end)


@always_inline
@specialize.argtype(0)
def read_uint_u64(line, p):
    """Unchecked 1..10-digit SWAR uint parser for callers guaranteeing
    ``USE_FAST_WORDS`` and ``p + 11 <= end``."""
    w = _load_u64(line, p)
    a = w ^ U64_30
    non_digit = (a | (a + U64_06)) & U64_F0
    if non_digit != r_uint(0):
        if (non_digit & r_uint(0xF0)) != r_uint(0):
            return -1, p
        k = first_msb_byte_idx(non_digit)
        a = a << ((8 - k) << 3)
        return swar_parse_8(a), p + k
    d8 = _load_u8(line, p + 8) - 48
    if r_uint(d8) > r_uint(9):
        return swar_parse_8(a), p + 8
    r = _read_uint_swar_u64_9_10(line, p + 9, a, d8)
    if r < 0:
        return -1, p
    return r >> 1, p + 9 + (r & 1)


@always_inline
@specialize.argtype(0)
def skip_uint(line, p, end):
    """Skip one or more ASCII decimal digits starting at ``p``.
    Returns the new position, or ``-1`` if ``p`` is not a digit."""
    if USE_FAST_WORDS and p + 8 <= end:
        w = _load_u64(line, p)
        a = w ^ U64_30
        non_digit = (a | (a + U64_06)) & U64_F0
        if non_digit != r_uint(0):
            if (non_digit & r_uint(0xF0)) != r_uint(0):
                return -1
            return p + first_msb_byte_idx(non_digit)
        p8 = p + 8
        if p8 == end or r_uint(_load_u8(line, p8) - 48) > r_uint(9):
            return p8
        return skip_uint_tail(line, p8, end)
    return skip_uint_tail(line, p, end)


@always_inline
@specialize.argtype(0)
def at_eol_pos(line, p, end):
    """Match ``'\\n'``, ``'\\r\\n'``, or EOF at ``p``; return next pos or ``-1``."""
    if p < end:
        c = _load_u8(line, p)
        if c == 10:
            return p + 1
        if c == 13 and p + 1 < end and _load_u8(line, p + 1) == 10:
            return p + 2
        return -1
    return p


@always_inline
@specialize.argtype(0)
def scan_plain_str(line, start, end):
    """Scan an unescaped ASCII single-line JSON string body starting at ``start``.
    Returns the index of the closing ``"``, or ``-1`` on escape/control/non-ASCII/EOF."""
    p = start
    while p < end:
        c = _load_u8(line, p)
        if c == 34:
            return p
        if c == 92 or c < 0x20 or c >= 0x80:
            return -1
        p += 1
    return -1
