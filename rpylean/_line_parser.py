"""
Direct byte-level cursor for lean4export NDJSON lines.

Walks raw line bytes without allocating an intermediate JSON AST,
feeding `rpylean.parser` directly. Keys are matched by name so
non-alphabetical inputs parse identically.
"""

from __future__ import print_function

import sys

from rpython.rlib.objectmodel import always_inline
from rpython.rlib.rbigint import rbigint
from rpython.rlib.rstring import StringBuilder
from rpython.rlib.rutf8 import unichr_as_utf8_append

from rpylean.exceptions import MalformedLine

_MAX_DIV10 = sys.maxint // 10
_MAX_MOD10 = sys.maxint % 10
_MIN_LAST_DIGIT = _MAX_MOD10 + 1  # |sys.minint| == sys.maxint + 1 (two's complement)


class LineCursor(object):
    """A stateful byte cursor over a single NDJSON line."""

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
            raise MalformedLine("expected string at pos %d" % self.pos)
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
        raise MalformedLine("unterminated string at pos %d" % self.pos)

    def read_key_span(self):
        """Read ``"key":`` and return ``(start, end)`` indices in ``self.line``
        (without allocating a substring when unescaped)."""
        self.skip_ws()
        line = self.line
        n = self.length
        if self.pos >= n or line[self.pos] != '"':
            raise MalformedLine("expected string at pos %d" % self.pos)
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
                    raise MalformedLine("expected ':' after key at pos %d" % i)
                self.pos = i + 1
                return start, end
            if c == '\\':
                raise MalformedLine("escaped key at pos %d" % start)
            i += 1
        raise MalformedLine("unterminated string at pos %d" % start)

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
            raise MalformedLine(
                "expected %s at pos %d in %s" % (ch, self.pos, self.line)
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
            raise MalformedLine("expected int at pos %d in %s" % (self.pos, line))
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
                raise MalformedLine("integer overflow at pos %d" % self.pos)
            val = val * 10 + d
            i += 1
        self.pos = i
        return -val if neg else val

    def read_uint(self):
        val = self.read_int()
        if val < 0:
            raise MalformedLine("expected non-negative int at pos %d" % self.pos)
        return val

    def read_nat_bigint(self):
        """Parse an arbitrarily large non-negative integer as ``(small, big)``.
        When it fits in a non-negative machine int, returns ``(val, None)``;
        otherwise returns ``(-1, rbigint)``."""
        self.skip_ws()
        line = self.line
        n = self.length
        i = self.pos
        if i >= n or line[i] < '0' or line[i] > '9':
            raise MalformedLine("expected non-negative int at pos %d" % self.pos)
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
            raise MalformedLine("expected number at pos %d" % self.pos)
        while i < n and '0' <= line[i] <= '9':
            i += 1
        if i < n and line[i] == '.':
            i += 1
            if i >= n or line[i] < '0' or line[i] > '9':
                raise MalformedLine("expected digit after '.' at pos %d" % i)
            while i < n and '0' <= line[i] <= '9':
                i += 1
        if i < n and (line[i] == 'e' or line[i] == 'E'):
            i += 1
            if i < n and (line[i] == '+' or line[i] == '-'):
                i += 1
            if i >= n or line[i] < '0' or line[i] > '9':
                raise MalformedLine("expected exponent digit at pos %d" % i)
            while i < n and '0' <= line[i] <= '9':
                i += 1
        self.pos = i

    def read_string(self):
        self.skip_ws()
        line = self.line
        n = self.length
        if self.pos >= n or line[self.pos] != '"':
            raise MalformedLine("expected string at pos %d" % self.pos)
        i = self.pos + 1
        start = i
        has_escape = False
        while i < n:
            c = line[i]
            if c == '"':
                self.pos = i + 1
                if not has_escape:
                    return line[start:i]
                return _decode_escapes(line, start, i)
            if c == '\\':
                has_escape = True
                i += 2
            else:
                i += 1
        raise MalformedLine("unterminated string at pos %d" % start)

    def read_key(self):
        """Read ``"key":`` and return the key."""
        s = self.read_string()
        self.skip_ws()
        if self.pos >= self.length or self.line[self.pos] != ':':
            raise MalformedLine("expected ':' after key at pos %d" % self.pos)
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
            raise MalformedLine(
                "expected key %s at pos %d in %s"
                % (expected, pos, self.line)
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
        raise MalformedLine("expected bool at pos %d" % self.pos)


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
            raise MalformedLine("bad \\u escape")
        code = (code << 4) | d
    return code


def _decode_escapes(line, start, end):
    builder = StringBuilder(end - start)
    i = start
    while i < end:
        c = line[i]
        if c == '\\':
            i += 1
            if i >= end:
                raise MalformedLine("truncated escape")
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
                    raise MalformedLine("truncated \\u escape")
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
                raise MalformedLine("bad escape \\%s" % ec)
            i += 1
        else:
            builder.append(c)
            i += 1
    return builder.build()
