"""
JSON encoding helpers, an RPython ``JsonValue`` DOM, and a byte-level cursor.

Provides string/boolean JSON encoding primitives (:func:`escape`,
:func:`encode_str`, :func:`encode_bool`), the :class:`JsonValue` DOM
hierarchy, :class:`Cursor` for decoding JSON text into :class:`JsonValue`
nodes, and the convenience entry point :func:`loads`.
"""

from __future__ import absolute_import

import sys

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rbigint import rbigint
from rpython.rlib.rstring import StringBuilder
from rpython.rlib.rutf8 import CheckError, check_utf8, unichr_as_utf8_append

from rpylean._rlib.rhex import HEX_LOWER as _HEX

_MAX_DIV10 = sys.maxint // 10
_MAX_MOD10 = sys.maxint % 10
_MIN_LAST_DIGIT = _MAX_MOD10 + 1  # |sys.minint| == sys.maxint + 1 (two's complement)
_SAFE_DIGITS = 18 if sys.maxint > (1 << 32) else 9
MAX_DEPTH = 128


class JSONError(Exception):
    """Raised on malformed JSON input or DOM type mismatches."""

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


# ---- JsonValue DOM -------------------------------------------------------

class JsonValue(object):
    """Base class for RPython JSON DOM nodes."""

    _attrs_ = []

    def as_int(self):
        raise JSONError("expected int")

    def as_uint(self):
        raise JSONError("expected non-negative int")

    def as_uint_or_bigint(self):
        raise JSONError("expected non-negative int")

    def as_str(self):
        raise JSONError("expected string")

    def as_bool(self):
        raise JSONError("expected bool")

    def as_list(self):
        raise JSONError("expected array")

    def as_int_list(self):
        raise JSONError("expected array of ints")

    def as_uint_list(self):
        raise JSONError("expected array of non-negative ints")

    def as_obj(self):
        raise JSONError("expected object")


class JsonNull(JsonValue):
    """JSON ``null`` singleton."""

    _attrs_ = []


class JsonBool(JsonValue):
    """JSON boolean (sibling of :class:`JsonInt`, not a subclass)."""

    _attrs_ = ['value']
    _immutable_fields_ = ['value']

    def __init__(self, value):
        self.value = value

    def as_bool(self):
        return self.value


class JsonInt(JsonValue):
    """JSON integer fitting in a signed machine word."""

    _attrs_ = ['value']
    _immutable_fields_ = ['value']

    def __init__(self, value):
        self.value = value

    def as_int(self):
        return self.value

    def as_uint(self):
        if self.value < 0:
            raise JSONError("expected non-negative int")
        return self.value

    def as_uint_or_bigint(self):
        if self.value < 0:
            raise JSONError("expected non-negative int")
        return self.value, None


class JsonBigInt(JsonValue):
    """JSON integer overflowing a signed machine word."""

    _attrs_ = ['value']
    _immutable_fields_ = ['value']

    def __init__(self, value):
        self.value = value

    def as_int(self):
        raise JSONError("integer overflow")

    def as_uint(self):
        raise JSONError("integer overflow")

    def as_uint_or_bigint(self):
        if self.value.get_sign() < 0:
            raise JSONError("expected non-negative int")
        return -1, self.value


class JsonFloat(JsonValue):
    """JSON floating-point or exponent number (stored as raw source text)."""

    _attrs_ = ['raw']
    _immutable_fields_ = ['raw']

    def __init__(self, raw):
        self.raw = raw


class JsonStr(JsonValue):
    """JSON string value."""

    _attrs_ = ['value']
    _immutable_fields_ = ['value']

    def __init__(self, value):
        self.value = value

    def as_str(self):
        return self.value


class JsonArray(JsonValue):
    """JSON array value."""

    _attrs_ = ['items']
    _immutable_fields_ = ['items']

    def __init__(self, items):
        self.items = items

    def as_list(self):
        return self.items

    def as_int_list(self):
        return [item.as_int() for item in self.items]

    def as_uint_list(self):
        return [item.as_uint() for item in self.items]


class JsonObject(JsonValue):
    """JSON object value with typed field accessors."""

    _attrs_ = ['fields']
    _immutable_fields_ = ['fields']

    def __init__(self, fields):
        self.fields = fields

    def as_obj(self):
        return self

    def get(self, key):
        return self.fields.get(key, None)

    def get_int(self, key, default=0):
        val = self.fields.get(key, None)
        return default if val is None else val.as_int()

    def get_uint(self, key, default=0):
        val = self.fields.get(key, None)
        return default if val is None else val.as_uint()

    def get_bool(self, key, default=False):
        val = self.fields.get(key, None)
        return default if val is None else val.as_bool()

    def get_str(self, key, default=""):
        val = self.fields.get(key, None)
        return default if val is None else val.as_str()

    def get_list(self, key):
        val = self.fields.get(key, None)
        return [] if val is None else val.as_list()

    def get_int_list(self, key):
        val = self.fields.get(key, None)
        return [] if val is None else val.as_int_list()

    def get_opt_int_list(self, key):
        val = self.fields.get(key, None)
        return None if val is None else val.as_int_list()

    def get_uint_list(self, key):
        val = self.fields.get(key, None)
        return [] if val is None else val.as_uint_list()

    def get_opt_uint_list(self, key):
        val = self.fields.get(key, None)
        return None if val is None else val.as_uint_list()

    def get_obj(self, key):
        val = self.fields.get(key, None)
        if val is None:
            raise JSONError("missing key %s" % key)
        return val.as_obj()

    def get_opt_obj(self, key):
        val = self.fields.get(key, None)
        return None if val is None else val.as_obj()

    def require_nonempty(self, what):
        """Raise :class:`JSONError` if this object has no keys."""
        if len(self.fields) == 0:
            raise JSONError("empty %s" % what)

    def check_keys(self, allowed, what):
        """Require non-empty object whose keys are all in ``allowed``."""
        self.require_nonempty(what)
        for key in self.fields:
            if key not in allowed:
                raise JSONError("unexpected key %s in %s" % (key, what))


JSON_NULL = JsonNull()
JSON_TRUE = JsonBool(True)
JSON_FALSE = JsonBool(False)
_SMALL_INTS = [JsonInt(i) for i in range(64)]


# ---- Byte-level cursor & DOM decoder -------------------------------------

class Cursor(object):
    """A stateful byte-level JSON cursor decoding into :class:`JsonValue`."""

    _attrs_ = ['line', 'pos', 'length']

    def __init__(self, line, start=0, end=-1):
        self.reset(line, start, end)

    @always_inline
    def reset(self, line, start=0, end=-1):
        assert start >= 0
        self.line = line
        self.pos = start
        self.length = len(line) if end < 0 else end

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

    @always_inline
    def skip_ws(self):
        i = self.pos
        if i < self.length and ord(self.line[i]) <= 32:
            self._skip_ws_slow()

    @dont_inline
    def _skip_ws_slow(self):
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

    @dont_inline
    def _raise_expected(self, ch):
        raise JSONError(
            "expected %s at pos %d in %s"
            % (ch, self.pos, _snippet(self.line, self.pos, self.length))
        )

    @always_inline
    def expect(self, ch):
        self.skip_ws()
        if self.pos >= self.length or self.line[self.pos] != ch:
            self._raise_expected(ch)
        self.pos += 1

    @always_inline
    def maybe(self, ch):
        self.skip_ws()
        if self.pos < self.length and self.line[self.pos] == ch:
            self.pos += 1
            return True
        return False

    def expect_eof(self):
        """Assert that only optional whitespace remains until ``self.length``."""
        self.skip_ws()
        if self.pos < self.length:
            raise JSONError(
                "unexpected trailing data at pos %d in %s"
                % (self.pos, _snippet(self.line, self.pos, self.length))
            )

    @always_inline
    def span_eq(self, start, end, literal):
        """Whether ``self.line[start:end] == literal`` without slicing."""
        assert start >= 0
        n = len(literal)
        if end - start != n:
            return False
        line = self.line
        i = 0
        while i < n:
            if line[start + i] != literal[i]:
                return False
            i += 1
        return True

    def _scan_plain_string(self):
        """Scan an unescaped JSON string starting at opening ``"`` at
        ``self.pos``. Advances ``self.pos`` past closing ``"`` and returns
        ``(start, end)``, or leaves ``self.pos`` unchanged and returns
        ``(-1, -1)`` if a backslash escape is encountered."""
        line = self.line
        n = self.length
        i = self.pos + 1
        start = i
        has_high = False
        while i < n:
            c = line[i]
            if c == '"':
                if has_high:
                    _validate_utf8_span(line, start, i)
                self.pos = i + 1
                return start, i
            if c == '\\':
                return -1, -1
            oc = ord(c)
            if oc < 0x20:
                raise JSONError("unescaped control character at pos %d" % i)
            if oc >= 0x80:
                has_high = True
            i += 1
        raise JSONError("unterminated string at pos %d" % start)

    def read_key_span(self):
        """Read an unescaped object key and following ``:`` without slicing.
        Returns ``(start, end)``, or ``(-1, -1)`` without advancing past the
        opening quote if the key contains a backslash escape."""
        self.skip_ws()
        if self.pos >= self.length or self.line[self.pos] != '"':
            self._raise_expected('"')
        start, end = self._scan_plain_string()
        if start >= 0:
            self.expect(':')
        return start, end

    def read_key_span_or_str(self):
        """Read an object key + ``:``. Returns ``(ks, ke, decoded)`` where
        ``ks >= 0`` indicates an unescaped span in ``self.line``, otherwise
        ``decoded`` holds the unescaped key string."""
        ks, ke = self.read_key_span()
        if ks >= 0:
            return ks, ke, ""
        key = self.read_string()
        self.expect(':')
        return -1, -1, key

    @always_inline
    def key_eq(self, ks, ke, decoded, literal):
        """Compare a key returned by :meth:`read_key_span_or_str` to ``literal``."""
        if ks >= 0:
            return self.span_eq(ks, ke, literal)
        return decoded == literal

    def read_string(self):
        self.skip_ws()
        line = self.line
        n = self.length
        if self.pos >= n or line[self.pos] != '"':
            raise JSONError("expected string at pos %d" % self.pos)
        start, end = self._scan_plain_string()
        if start >= 0:
            assert end >= 0
            return line[start:end]
        i = self.pos + 1
        start = i
        while i < n:
            c = line[i]
            if c == '"':
                self.pos = i + 1
                assert start >= 0
                return decode_escapes(line, start, i)
            if c == '\\':
                i += 2
            elif ord(c) < 0x20:
                raise JSONError("unescaped control character at pos %d" % i)
            else:
                i += 1
        raise JSONError("unterminated string at pos %d" % start)

    def skip_string(self):
        """Validate and skip a JSON string without allocating on unescaped text."""
        self.skip_ws()
        if self.pos >= self.length or self.line[self.pos] != '"':
            self._raise_expected('"')
        start, _ = self._scan_plain_string()
        if start < 0:
            # Validate escape sequences via the full decoder.
            self.read_string()

    @always_inline
    def _try_fast_uint(self):
        """Fast path for non-negative integers fitting in `_SAFE_DIGITS`.
        Returns the integer (and advances `self.pos`), or ``-1`` to fall back."""
        line = self.line
        n = self.length
        i = self.pos
        if i >= n:
            return -1
        c = line[i]
        if c == '0':
            j = i + 1
            if j >= n or (
                not ('0' <= line[j] <= '9')
                and line[j] != '.'
                and line[j] != 'e'
                and line[j] != 'E'
            ):
                self.pos = j
                return 0
            return -1
        if '1' <= c <= '9':
            val = ord(c) - 48
            j = i + 1
            limit = i + _SAFE_DIGITS
            if limit > n:
                limit = n
            while j < limit:
                ch = line[j]
                if '0' <= ch <= '9':
                    val = val * 10 + (ord(ch) - 48)
                    j += 1
                else:
                    break
            if j >= n or (
                not ('0' <= line[j] <= '9')
                and line[j] != '.'
                and line[j] != 'e'
                and line[j] != 'E'
            ):
                self.pos = j
                return val
        return -1

    def read_int(self):
        """Read a signed machine-word JSON integer without boxing."""
        self.skip_ws()
        val = self._try_fast_uint()
        if val >= 0:
            return val
        return self._read_number_value_slow().as_int()

    def read_number_value(self):
        """Parse a JSON number in a single pass into :class:`JsonInt`,
        :class:`JsonBigInt`, or :class:`JsonFloat`."""
        self.skip_ws()
        val = self._try_fast_uint()
        if val >= 0:
            if val < 64:
                return _SMALL_INTS[val]
            return JsonInt(val)
        return self._read_number_value_slow()

    @dont_inline
    def _read_number_value_slow(self):
        line = self.line
        n = self.length
        i = self.pos
        start = i
        neg = False
        if i < n and line[i] == '-':
            neg = True
            i += 1
        if i >= n or line[i] < '0' or line[i] > '9':
            raise JSONError(
                "expected number at pos %d in %s"
                % (self.pos, _snippet(line, self.pos, n))
            )
        if line[i] == '0' and i + 1 < n and '0' <= line[i + 1] <= '9':
            raise JSONError("leading zero in number at pos %d" % i)
        val = 0
        overflow = False
        is_minint = False
        zero = ord('0')
        while i < n:
            c = line[i]
            if c < '0' or c > '9':
                break
            if not overflow:
                d = ord(c) - zero
                if is_minint:
                    overflow = True
                elif val > _MAX_DIV10 or (val == _MAX_DIV10 and d > _MAX_MOD10):
                    if neg and val == _MAX_DIV10 and d == _MIN_LAST_DIGIT:
                        is_minint = True
                    else:
                        overflow = True
                else:
                    val = val * 10 + d
            i += 1
        is_float = False
        if i < n and line[i] == '.':
            is_float = True
            i += 1
            if i >= n or line[i] < '0' or line[i] > '9':
                raise JSONError("expected digit after '.' at pos %d" % i)
            while i < n and '0' <= line[i] <= '9':
                i += 1
        if i < n and (line[i] == 'e' or line[i] == 'E'):
            is_float = True
            i += 1
            if i < n and (line[i] == '+' or line[i] == '-'):
                i += 1
            if i >= n or line[i] < '0' or line[i] > '9':
                raise JSONError("expected exponent digit at pos %d" % i)
            while i < n and '0' <= line[i] <= '9':
                i += 1
        self.pos = i
        assert start >= 0
        if is_float:
            return JsonFloat(line[start:i])
        if overflow:
            return JsonBigInt(rbigint.fromstr(line[start:i]))
        if is_minint:
            return JsonInt(-sys.maxint - 1)
        res = -val if neg else val
        if 0 <= res < 64:
            return _SMALL_INTS[res]
        return JsonInt(res)

    def _prepare_value(self, depth):
        if depth > MAX_DEPTH:
            raise JSONError("JSON nesting depth exceeded")
        self.skip_ws()
        if self.pos >= self.length:
            raise JSONError("unexpected end of input")
        return self.line[self.pos]

    def _read_keyword(self, c):
        if c == 't':
            if self.match_lit("true"):
                return JSON_TRUE
            raise JSONError("expected true at pos %d" % self.pos)
        if c == 'f':
            if self.match_lit("false"):
                return JSON_FALSE
            raise JSONError("expected false at pos %d" % self.pos)
        if c == 'n':
            if self.match_lit("null"):
                return JSON_NULL
            raise JSONError("expected null at pos %d" % self.pos)
        raise JSONError(
            "unexpected value at pos %d in %s"
            % (self.pos, _snippet(self.line, self.pos, self.length))
        )

    def skip_value(self, depth=0):
        """Validate RFC 8259 syntax and skip any JSON value without building
        DOM nodes (object duplicate keys are not tracked)."""
        c = self._prepare_value(depth)
        if c == '{':
            if depth >= MAX_DEPTH:
                raise JSONError("JSON nesting depth exceeded")
            self.pos += 1
            if self.maybe('}'):
                return
            next_depth = depth + 1
            while True:
                ks, _ke = self.read_key_span()
                if ks < 0:
                    self.read_string()
                    self.expect(':')
                self.skip_value(next_depth)
                if self.maybe('}'):
                    return
                self.expect(',')
        if c == '[':
            if depth >= MAX_DEPTH:
                raise JSONError("JSON nesting depth exceeded")
            self.pos += 1
            if self.maybe(']'):
                return
            next_depth = depth + 1
            while True:
                self.skip_value(next_depth)
                if self.maybe(']'):
                    return
                self.expect(',')
        if c == '"':
            self.skip_string()
            return
        if c == '-' or ('0' <= c <= '9'):
            if self._try_fast_uint() >= 0:
                return
            self._read_number_value_slow()
            return
        self._read_keyword(c)

    def read_array(self, depth=0):
        if depth >= MAX_DEPTH:
            raise JSONError("JSON nesting depth exceeded")
        self.expect('[')
        items = []
        if self.maybe(']'):
            return JsonArray(items)
        next_depth = depth + 1
        while True:
            items.append(self.read_value(next_depth))
            if self.maybe(']'):
                return JsonArray(items)
            self.expect(',')

    def read_object(self, depth=0):
        if depth >= MAX_DEPTH:
            raise JSONError("JSON nesting depth exceeded")
        self.expect('{')
        fields = {}
        if self.maybe('}'):
            return JsonObject(fields)
        next_depth = depth + 1
        while True:
            key = self.read_string()
            self.expect(':')
            prev_len = len(fields)
            fields[key] = self.read_value(next_depth)
            if len(fields) == prev_len:
                raise JSONError("duplicate key %s" % key)
            if self.maybe('}'):
                return JsonObject(fields)
            self.expect(',')

    def read_value(self, depth=0):
        c = self._prepare_value(depth)
        if c == '{':
            return self.read_object(depth)
        if c == '[':
            return self.read_array(depth)
        if c == '"':
            return JsonStr(self.read_string())
        if c == '-' or ('0' <= c <= '9'):
            return self.read_number_value()
        return self._read_keyword(c)


def loads(line, start=0, end=-1):
    """Parse a complete JSON value from ``line[start:end]``."""
    cursor = Cursor(line, start, end)
    val = cursor.read_value()
    cursor.expect_eof()
    return val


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
                if 0xD800 <= code <= 0xDBFF:
                    if (
                        i + 11 > end
                        or line[i + 5] != '\\'
                        or line[i + 6] != 'u'
                    ):
                        raise JSONError("lone high surrogate in \\u escape")
                    low = _parse_hex4(line, i + 7)
                    if not (0xDC00 <= low <= 0xDFFF):
                        raise JSONError("lone high surrogate in \\u escape")
                    code = (
                        0x10000
                        + ((code - 0xD800) << 10)
                        + (low - 0xDC00)
                    )
                    i += 6
                elif 0xDC00 <= code <= 0xDFFF:
                    raise JSONError("lone low surrogate in \\u escape")
                unichr_as_utf8_append(builder, code, allow_surrogates=False)
                i += 4
            else:
                raise JSONError("bad escape \\%s" % ec)
            i += 1
        elif ord(c) >= 0x80:
            raw_start = i
            i += 1
            while i < end and line[i] != '\\':
                i += 1
            _validate_utf8_span(line, raw_start, i)
            builder.append_slice(line, raw_start, i)
        else:
            builder.append(c)
            i += 1
    return builder.build()


def _validate_utf8_span(line, start, end):
    try:
        check_utf8(line, False, start, end)
    except CheckError:
        raise JSONError("invalid UTF-8 in string at pos %d" % start)
