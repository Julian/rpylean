"""
Lenient UTF-8 helpers extending ``rpython.rlib.rutf8``.

Unlike ``rpython.rlib.rutf8``'s strict validators, these functions operate on
arbitrary byte strings without raising on invalid UTF-8 sequences.
"""

from __future__ import absolute_import


def codepoint_count(s):
    """
    The number of Unicode code points in the UTF-8 byte string ``s``.

    Counts non-continuation bytes (bytes not matching ``0b10xxxxxx``), so it
    never raises on malformed UTF-8.
    """
    n = 0
    for c in s:
        if (ord(c) & 0xC0) != 0x80:
            n += 1
    return n


def decode_codepoints(s):
    """Decode UTF-8 bytes ``s`` into a list of Unicode code points (RFC 3629).

    Invalid, overlong, surrogate, or out-of-range byte sequences fall back to
    emitting their raw byte values.
    """
    out = []
    n = len(s)
    i = 0
    while i < n:
        b0 = ord(s[i])
        if b0 < 0x80:
            out.append(b0)
            i += 1
        elif (
            0xC2 <= b0 <= 0xDF
            and i + 1 < n
            and (ord(s[i + 1]) & 0xC0) == 0x80
        ):
            b1 = ord(s[i + 1])
            out.append(((b0 & 0x1F) << 6) | (b1 & 0x3F))
            i += 2
        elif (
            (b0 & 0xF0) == 0xE0
            and i + 2 < n
            and (ord(s[i + 1]) & 0xC0) == 0x80
            and (ord(s[i + 2]) & 0xC0) == 0x80
        ):
            b1 = ord(s[i + 1])
            b2 = ord(s[i + 2])
            cp = ((b0 & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F)
            if cp >= 0x800 and not (0xD800 <= cp <= 0xDFFF):
                out.append(cp)
                i += 3
            else:
                out.append(b0)
                i += 1
        elif (
            0xF0 <= b0 <= 0xF4
            and i + 3 < n
            and (ord(s[i + 1]) & 0xC0) == 0x80
            and (ord(s[i + 2]) & 0xC0) == 0x80
            and (ord(s[i + 3]) & 0xC0) == 0x80
        ):
            b1 = ord(s[i + 1])
            b2 = ord(s[i + 2])
            b3 = ord(s[i + 3])
            cp = (
                ((b0 & 0x07) << 18)
                | ((b1 & 0x3F) << 12)
                | ((b2 & 0x3F) << 6)
                | (b3 & 0x3F)
            )
            if 0x10000 <= cp <= 0x10FFFF:
                out.append(cp)
                i += 4
            else:
                out.append(b0)
                i += 1
        else:
            out.append(b0)
            i += 1
    return out
