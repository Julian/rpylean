"""
Hexadecimal encoding and decoding helpers for RPython.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import always_inline, specialize
from rpython.rlib.rarithmetic import intmask, r_uint
from rpython.rlib.rstring import StringBuilder

HEX_LOWER = "0123456789abcdef"


def hexlify(data):
    """Encode raw byte string ``data`` as lowercase hexadecimal."""
    n = len(data)
    if n == 0:
        return ""
    out = ['0'] * (n * 2)
    i = 0
    while i < n:
        b = ord(data[i])
        out[i * 2] = HEX_LOWER[b >> 4]
        out[i * 2 + 1] = HEX_LOWER[b & 0xF]
        i += 1
    return "".join(out)


@always_inline
def hex_nibble(ch, lowercase_only=False):
    """Decode one ASCII hex digit to ``0..15``, or return ``-1`` if invalid."""
    c = ord(ch)
    if 48 <= c <= 57:        # '0'..'9'
        return c - 48
    if 97 <= c <= 102:       # 'a'..'f'
        return c - 87
    if not lowercase_only and 65 <= c <= 70:  # 'A'..'F'
        return c - 55
    return -1


def unhexlify(raw, lowercase_only=False):
    """Decode hexadecimal string ``raw`` into raw bytes.

    Raises ``ValueError`` on odd length or invalid hex characters. When
    ``lowercase_only`` is True, uppercase ``A..F`` digits are rejected.
    """
    n = len(raw)
    if (n & 1) != 0:
        raise ValueError("odd hex length")
    if n == 0:
        return ""
    sb = StringBuilder(n >> 1)
    i = 0
    while i < n:
        hi = hex_nibble(raw[i], lowercase_only)
        lo = hex_nibble(raw[i + 1], lowercase_only)
        if hi < 0 or lo < 0:
            raise ValueError("invalid hex digit")
        sb.append(chr((hi << 4) | lo))
        i += 2
    return sb.build()


@specialize.argtype(0)
def hex_u32(val):
    """Format an unsigned 32-bit integer as 8 zero-padded lowercase hex digits."""
    v = r_uint(val)
    chars = ['0'] * 8
    i = 7
    while i >= 0:
        chars[i] = HEX_LOWER[intmask(v & r_uint(0xF))]
        v >>= 4
        i -= 1
    return "".join(chars)
