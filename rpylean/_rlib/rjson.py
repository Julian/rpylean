"""
JSON encoding helpers and a zero-AST streaming byte cursor for RPython.

Provides string/boolean JSON encoding primitives (:func:`escape`,
:func:`encode_str`, :func:`encode_bool`) and :class:`Cursor`, a stateful
byte-level cursor for walking JSON text directly without allocating an
intermediate JSON DOM.
"""

from __future__ import absolute_import

import sys

from rpython.rlib.objectmodel import always_inline
from rpython.rlib.rbigint import rbigint
from rpython.rlib.rstring import StringBuilder
from rpython.rlib.rutf8 import unichr_as_utf8_append


_HEX = "0123456789abcdef"
_MAX_DIV10 = sys.maxint // 10
_MAX_MOD10 = sys.maxint % 10
_MIN_LAST_DIGIT = _MAX_MOD10 + 1  # |sys.minint| == sys.maxint + 1 (two's complement)


class JSONError(Exception):
    """Raised by :class:`Cursor` on malformed JSON input."""

    _attrs_ = ['message']

    def __init__(self, message):
        self.message = message

    def __str__(self):
        return self.message


def escape(s):
    """Escape ``s`` for use inside a JSON string literal (without outer quotes)."""
    sb = StringBuilder(len(s))
    for ch in s:
        c = ord(ch)
        if c == 0x22:
            sb.append('\\"')
        elif c == 0x5c:
            sb.append('\\\\')
        elif c == 0x0a:
            sb.append('\\n')
        elif c == 0x0d:
            sb.append('\\r')
        elif c == 0x09:
            sb.append('\\t')
        elif c < 0x20:
            # All control chars fit in two hex digits; the upper byte is 0.
            sb.append("\\u00")
            sb.append(_HEX[c >> 4])
            sb.append(_HEX[c & 0xf])
        else:
            sb.append(ch)
    return sb.build()


def _snippet(line, pos, length):
    """Short bounded slice of ``line`` for diagnostic messages."""
    end = length if length <= len(line) else len(line)
    if end <= 0:
        return ""
    if end <= 80:
        return line[:end]
    start = pos - 20
    if start < 0:
        start = 0
    stop = start + 64
    if stop > end:
        stop = end
    return line[start:stop] + "..."


def encode_str(s):
    """Quote and escape ``s`` as a JSON string literal."""
    return '"' + escape(s) + '"'


def encode_bool(value):
    """Encode a Python boolean as a JSON boolean literal."""
    return "true" if value else "false"


class Cursor(object):
    """A stateful byte-level streaming JSON cursor."""

    _attrs_ = ['line', 'pos', 'length']

    def __init__(self, line, start=0, end=-1):
        assert start >= 0
        self.line = line
        self.pos = start
        self.length = len(line) if end < 0 else end

    @always_inline
    def reset(self, line, start, end):
        assert start >= 0
        assert end >= 0
        self.line = line
        self.pos = start
        self.length = end

    @always_inline
    def match_lit(self, lit):
        """Match literal bytes ``lit`` at ``self.pos`` with no whitespace
        skipping. Returns True and advances ``self.pos`` on match."""
        n = len(lit)
        p = self.pos
        if p + n > self.length:
            return False
        line = self.line
        i = 0
        while i < n:
            if line[p + i] != lit[i]:
                return False
            i += 1
        self.pos = p + n
        return True

    def skip_string(self):
        """Advance past a JSON string literal without allocating it."""
        self.skip_ws()
        line = self.line
        n = self.length
        if self.pos >= n or line[self.pos] != '"':
            raise JSONError("expected string at pos %d" % self.pos)
        i = self.pos + 1
        while i < n:
            c = line[i]
            if c == '"':
                self.pos = i + 1
                return
            if c == '\\':
                i += 2
            else:
                i += 1
        raise JSONError("unterminated string at pos %d" % self.pos)

    def read_key_span(self):
        """Read ``"key":`` and return ``(start, end)`` indices in ``self.line``
        without allocating a substring. Raises :class:`JSONError` if the key
        contains backslash escapes (use :meth:`read_key` for escaped keys)."""
        self.skip_ws()
        line = self.line
        n = self.length
        if self.pos >= n or line[self.pos] != '"':
            raise JSONError("expected string at pos %d" % self.pos)
        i = self.pos + 1
        start = i
        while i < n:
            c = line[i]
            if c == '"':
                end = i
                i += 1
                while i < n:
                    wc = line[i]
                    if wc == ' ' or wc == '\t' or wc == '\r' or wc == '\n':
                        i += 1
                    else:
                        break
                if i >= n or line[i] != ':':
                    raise JSONError("expected ':' after key at pos %d" % i)
                self.pos = i + 1
                return start, end
            if c == '\\':
                raise JSONError("escaped key at pos %d" % start)
            i += 1
        raise JSONError("unterminated string at pos %d" % start)

    @always_inline
    def span_eq(self, start, end, lit):
        n = len(lit)
        if end - start != n:
            return False
        line = self.line
        i = 0
        while i < n:
            if line[start + i] != lit[i]:
                return False
            i += 1
        return True

    def skip_ws(self):
        line = self.line
        i = self.pos
        n = self.length
        while i < n:
            c = line[i]
            if c == ' ' or c == '\t' or c == '\r' or c == '\n':
                i += 1
            else:
                break
        self.pos = i

    def expect(self, ch):
        self.skip_ws()
        if self.pos >= self.length or self.line[self.pos] != ch:
            raise JSONError(
                "expected %s at pos %d in %s"
                % (ch, self.pos, _snippet(self.line, self.pos, self.length))
            )
        self.pos += 1

    def maybe(self, ch):
        self.skip_ws()
        if self.pos < self.length and self.line[self.pos] == ch:
            self.pos += 1
            return True
        return False

    def read_int(self):
        self.skip_ws()
        line = self.line
        n = self.length
        i = self.pos
        neg = False
        if i < n and line[i] == '-':
            neg = True
            i += 1
        if i >= n or line[i] < '0' or line[i] > '9':
            raise JSONError(
                "expected int at pos %d in %s"
                % (self.pos, _snippet(line, self.pos, n))
            )
        val = 0
        zero = ord('0')
        while i < n:
            c = line[i]
            if c < '0' or c > '9':
                break
            d = ord(c) - zero
            if val > _MAX_DIV10 or (val == _MAX_DIV10 and d > _MAX_MOD10):
                if neg and val == _MAX_DIV10 and d == _MIN_LAST_DIGIT:
                    if i + 1 >= n or line[i + 1] < '0' or line[i + 1] > '9':
                        self.pos = i + 1
                        return -sys.maxint - 1
                raise JSONError("integer overflow at pos %d" % self.pos)
            val = val * 10 + d
            i += 1
        self.pos = i
        return -val if neg else val

    def read_uint(self):
        val = self.read_int()
        if val < 0:
            raise JSONError("expected non-negative int at pos %d" % self.pos)
        return val

    def read_uint_or_bigint(self):
        """Parse an arbitrarily large non-negative integer as ``(small, big)``.
        When it fits in a non-negative machine int, returns ``(val, None)``;
        otherwise returns ``(-1, rbigint)``."""
        self.skip_ws()
        line = self.line
        n = self.length
        i = self.pos
        if i >= n or line[i] < '0' or line[i] > '9':
            raise JSONError("expected non-negative int at pos %d" % self.pos)
        start = i
        val = 0
        overflow = False
        zero = ord('0')
        while i < n:
            c = line[i]
            if c < '0' or c > '9':
                break
            if not overflow:
                d = ord(c) - zero
                if val > _MAX_DIV10 or (val == _MAX_DIV10 and d > _MAX_MOD10):
                    overflow = True
                else:
                    val = val * 10 + d
            i += 1
        self.pos = i
        if not overflow:
            return val, None
        return -1, rbigint.fromstr(line[start:i])

    def skip_number(self):
        """Advance past a JSON number (integer or floating-point)."""
        self.skip_ws()
        line = self.line
        n = self.length
        i = self.pos
        if i < n and line[i] == '-':
            i += 1
        if i >= n or line[i] < '0' or line[i] > '9':
            raise JSONError("expected number at pos %d" % self.pos)
        while i < n and '0' <= line[i] <= '9':
            i += 1
        if i < n and line[i] == '.':
            i += 1
            if i >= n or line[i] < '0' or line[i] > '9':
                raise JSONError("expected digit after '.' at pos %d" % i)
            while i < n and '0' <= line[i] <= '9':
                i += 1
        if i < n and (line[i] == 'e' or line[i] == 'E'):
            i += 1
            if i < n and (line[i] == '+' or line[i] == '-'):
                i += 1
            if i >= n or line[i] < '0' or line[i] > '9':
                raise JSONError("expected exponent digit at pos %d" % i)
            while i < n and '0' <= line[i] <= '9':
                i += 1
        self.pos = i

    def read_string(self):
        self.skip_ws()
        line = self.line
        n = self.length
        if self.pos >= n or line[self.pos] != '"':
            raise JSONError("expected string at pos %d" % self.pos)
        i = self.pos + 1
        start = i
        has_escape = False
        while i < n:
            c = line[i]
            if c == '"':
                self.pos = i + 1
                if not has_escape:
                    return line[start:i]
                return decode_escapes(line, start, i)
            if c == '\\':
                has_escape = True
                i += 2
            else:
                i += 1
        raise JSONError("unterminated string at pos %d" % start)

    def read_key(self):
        """Read ``"key":`` and return the key."""
        s = self.read_string()
        self.skip_ws()
        if self.pos >= self.length or self.line[self.pos] != ':':
            raise JSONError("expected ':' after key at pos %d" % self.pos)
        self.pos += 1
        return s

    def expect_key(self, expected):
        """Match ``"<expected>":`` without allocating the key on the compact
        no-whitespace path, falling back to ``read_key()`` if whitespace or
        escapes are present."""
        self.skip_ws()
        line = self.line
        elen = len(expected)
        end = self.pos + elen + 3
        if (
            end <= self.length
            and line[self.pos] == '"'
            and line[self.pos + elen + 1] == '"'
            and line[self.pos + elen + 2] == ':'
        ):
            j = self.pos + 1
            matched = True
            for k in range(elen):
                if line[j + k] != expected[k]:
                    matched = False
                    break
            if matched:
                self.pos = end
                return
        pos = self.pos
        key = self.read_key()
        if key != expected:
            raise JSONError(
                "expected key %s at pos %d in %s"
                % (expected, pos, _snippet(self.line, pos, self.length))
            )

    def read_int_array(self):
        self.expect('[')
        result = []
        if self.maybe(']'):
            return result
        while True:
            result.append(self.read_int())
            if self.maybe(']'):
                return result
            self.expect(',')

    def read_bool(self):
        self.skip_ws()
        if self.match_lit("true"):
            return True
        if self.match_lit("false"):
            return False
        raise JSONError("expected bool at pos %d" % self.pos)

    def skip_value(self):
        """Skip any JSON value without allocating strings or lists."""
        self.skip_ws()
        if self.pos >= self.length:
            raise JSONError("unexpected end of input")
        c = self.line[self.pos]
        if c == '"':
            self.skip_string()
        elif c == '-' or ('0' <= c <= '9'):
            self.skip_number()
        elif c == 't':
            if not self.match_lit("true"):
                raise JSONError("expected true at pos %d" % self.pos)
        elif c == 'f':
            if not self.match_lit("false"):
                raise JSONError("expected false at pos %d" % self.pos)
        elif c == 'n':
            if not self.match_lit("null"):
                raise JSONError("expected null at pos %d" % self.pos)
        elif c == '[':
            self.pos += 1
            if self.maybe(']'):
                return
            while True:
                self.skip_value()
                if self.maybe(']'):
                    return
                self.expect(',')
        elif c == '{':
            self.pos += 1
            if self.maybe('}'):
                return
            while True:
                self.skip_string()
                self.expect(':')
                self.skip_value()
                if self.maybe('}'):
                    return
                self.expect(',')
        else:
            raise JSONError("unsupported value at pos %d" % self.pos)


def _parse_hex4(line, start):
    """Parse exactly 4 ASCII hex digits; reject signs, spaces, and prefixes."""
    code = 0
    for k in range(4):
        c = ord(line[start + k])
        if 48 <= c <= 57:        # '0'..'9'
            d = c - 48
        elif 65 <= c <= 70:      # 'A'..'F'
            d = c - 55
        elif 97 <= c <= 102:     # 'a'..'f'
            d = c - 87
        else:
            raise JSONError("bad \\u escape")
        code = (code << 4) | d
    return code


def decode_escapes(line, start=0, end=-1):
    """Decode JSON string escapes in ``line[start:end]`` into UTF-8 bytes."""
    assert start >= 0
    if end < 0:
        end = len(line)
    if end <= start:
        return ""
    builder = StringBuilder(end - start)
    i = start
    while i < end:
        c = line[i]
        if c == '\\':
            i += 1
            if i >= end:
                raise JSONError("truncated escape")
            ec = line[i]
            if ec == '"':
                builder.append('"')
            elif ec == '\\':
                builder.append('\\')
            elif ec == '/':
                builder.append('/')
            elif ec == 'b':
                builder.append('\b')
            elif ec == 'f':
                builder.append('\f')
            elif ec == 'n':
                builder.append('\n')
            elif ec == 'r':
                builder.append('\r')
            elif ec == 't':
                builder.append('\t')
            elif ec == 'u':
                if i + 5 > end:
                    raise JSONError("truncated \\u escape")
                code = _parse_hex4(line, i + 1)
                if (
                    0xD800 <= code <= 0xDBFF
                    and i + 11 <= end
                    and line[i + 5] == '\\'
                    and line[i + 6] == 'u'
                ):
                    low = _parse_hex4(line, i + 7)
                    if 0xDC00 <= low <= 0xDFFF:
                        code = (
                            0x10000
                            + ((code - 0xD800) << 10)
                            + (low - 0xDC00)
                        )
                        i += 6
                unichr_as_utf8_append(builder, code, allow_surrogates=True)
                i += 4
            else:
                raise JSONError("bad escape \\%s" % ec)
            i += 1
        else:
            builder.append(c)
            i += 1
    return builder.build()
