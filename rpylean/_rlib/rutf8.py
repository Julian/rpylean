"""
Lenient UTF-8 helper extending ``rpython.rlib.rutf8``.

Unlike ``rpython.rlib.rutf8``'s strict validators, :func:`codepoint_count`
operates on arbitrary byte strings without raising on invalid UTF-8 sequences.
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
