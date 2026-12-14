"""
Tests for ``rpylean._rlib`` extra RPython standard library modules.
"""

from io import BytesIO
import os
import signal
import sys

import pytest
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._rlib import (
    count,
    r_dict_eq,
    rcli,
    rdynload,
    rgcstats,
    rjson,
    rlineedit,
    rposix,
    rraw,
    rrawmap,
    rsignal,
    rstack,
    rterminal,
    rutf8,
    rzstd,
)
from rpylean._rlib.rjson import (
    Cursor,
    JSON_FALSE,
    JSON_NULL,
    JSON_TRUE,
    JSONError,
    JsonArray,
    JsonBigInt,
    JsonBool,
    JsonFloat,
    JsonInt,
    JsonNull,
    JsonObject,
    JsonStr,
    MAX_DEPTH,
    loads,
)


# ---- rjson ----------------------------------------------------------------

class TestRJsonEncoding(object):
    def test_escape_and_encode_str(self):
        assert rjson.escape("plain") == "plain"
        assert rjson.encode_str('a"b\\c\n\x01') == '"a\\"b\\\\c\\n\\u0001"'
        assert rjson.encode_str("\r\t\x1f") == '"\\r\\t\\u001f"'
        assert rjson.escape("\xe2\x89\xa4") == "\xe2\x89\xa4"

    def test_encode_bool(self):
        assert rjson.encode_bool(True) == "true"
        assert rjson.encode_bool(False) == "false"

    def test_decode_escapes_defaults(self):
        assert rjson.decode_escapes(r'a\nb\u00e9') == "a\nb\xc3\xa9"
        assert rjson.decode_escapes(r'XXa\tbYY', 2, 6) == "a\tb"


class TestRJsonCursor(object):
    def test_read_string_simple_and_empty(self):
        c = Cursor('"hello"')
        assert c.read_string() == "hello"
        assert c.pos == 7

        c.reset('""')
        assert c.read_string() == ""
        assert c.pos == 2

    def test_read_string_unicode_and_escapes(self):
        c = Cursor('"\xce\xb1"')  # alpha as raw UTF-8
        assert c.read_string() == "\xce\xb1"

        c.reset(r'"a\nb\tc\"d\\e\/f\bg\fh\ri"')
        assert c.read_string() == 'a\nb\tc"d\\e/f\bg\fh\ri'

        c.reset(r'"\u00e9"')
        assert c.read_string() == "\xc3\xa9"

        c.reset(r'"\uD83D\uDE00"')  # U+1F600 surrogate pair
        assert c.read_string() == "\xf0\x9f\x98\x80"

    def test_read_string_malformed(self):
        for raw in (
            '"oops',
            '"oops\\"',
            r'"\uZZZZ"',
            r'"\u-001"',
            r'"\u+001"',
            r'"\u00 1"',
            r'"\u12"',
            r'"\q"',
            '"\x00"',
            '"a\nb"',
            '"a\tb"',
            '"\x1f"',
            '"a\\n\x01"',
        ):
            c = Cursor(raw)
            with pytest.raises(JSONError):
                c.read_string()

    def test_match_lit_expect_maybe_and_reset(self):
        c = Cursor("true,false")
        assert c.match_lit("true") is True
        assert c.match_lit("nope") is False
        assert c.match_lit(",false") is True
        assert c.match_lit("x") is False

        c.reset("{abc}")
        c.expect("{")
        assert c.pos == 1
        with pytest.raises(JSONError):
            c.expect("[")

        c.reset("[]")
        c.expect("[")
        assert c.maybe("]") is True
        assert c.pos == 2

        c.reset("[1]")
        c.expect("[")
        assert c.maybe("]") is False
        assert c.pos == 1

        c.reset("xxx[1]yyy", 3, 6)
        assert c.read_array().as_int_list() == [1]
        c.expect_eof()

    def test_expect_eof_accepts_ws_and_rejects_trailing(self):
        c = Cursor("  42  \t\r\n")
        assert c.read_value().as_int() == 42
        c.expect_eof()

        c = Cursor("42 trailing")
        assert c.read_value().as_int() == 42
        with pytest.raises(JSONError):
            c.expect_eof()

    def test_long_line_error_snippet_is_bounded(self):
        huge = "x" * 1000
        c = Cursor(huge)
        with pytest.raises(JSONError) as exc:
            c.expect("{")
        assert len(str(exc.value)) < 120

    def test_streaming_read_int_key_span_and_skip_value(self):
        # read_int: fast uint path, 0, -0, small-int boundary, safe-digits,
        # slow positive/negative, maxint, minint
        safe_max = 10 ** rjson._SAFE_DIGITS - 1
        slow_pos = sys.maxint - 7
        for raw, expected in (
            ("0", 0),
            ("-0", 0),
            (" 63 ", 63),
            ("64", 64),
            (str(safe_max), safe_max),
            (str(slow_pos), slow_pos),
            ("-42", -42),
            (str(sys.maxint), sys.maxint),
            (str(-sys.maxint - 1), -sys.maxint - 1),
        ):
            c = Cursor(raw)
            assert c.read_int() == expected
            c.expect_eof()

        for bad in (
            "", "00", "01", "0.5", "0e1", "1.5", "1e2",
            str(safe_max) + ".5", '"7"', str(sys.maxint + 1),
        ):
            c = Cursor(bad)
            with pytest.raises(JSONError):
                c.read_int()

        # skip_ws must not skip non-whitespace control chars (< 0x20), and
        # UTF-8 bytes >= 0x80 must pass through cleanly.
        for ctrl in ("\x0b42", "\x0c42", "\x0042"):
            c = Cursor(ctrl)
            c.skip_ws()
            assert c.pos == 0
            with pytest.raises(JSONError):
                c.read_int()
        c = Cursor('"\xc3\xa9"')
        assert c.read_string() == "\xc3\xa9"
        c = Cursor('"\xc3\xa9"')
        c.skip_value()
        c.expect_eof()

        # read_key_span + span_eq: plain keys vs escaped key fallback + control char
        c = Cursor('{"type":42,"\\u0072hs":7}')
        c.expect("{")
        s, e = c.read_key_span()
        assert s >= 0 and c.span_eq(s, e, "type") and not c.span_eq(s, e, "typ")
        assert c.read_int() == 42
        c.expect(",")
        s, e = c.read_key_span()
        assert s == -1 and e == -1
        assert c.read_string() == "rhs"
        c.expect(":")
        assert c.read_int() == 7
        c.expect("}")
        c.expect_eof()

        with pytest.raises(JSONError):
            Cursor('"a\nb":1').read_key_span()

        # skip_value: arbitrary nested valid JSON + malformed rejections + depth cap
        sample = '{"a":[1,0,-3,1.5,1e2,true,false,null,"hi","a\\nb\\u0020",{"k":[]}]}'
        c = Cursor(sample)
        c.skip_value()
        c.expect_eof()

        for bad in (
            '{"a":01}',
            '["unterminated',
            '["a\x01b"]',
            '["\\x"]',
            "[true,tru]",
            "[" * (MAX_DEPTH + 1) + "]" * (MAX_DEPTH + 1),
            '{"a":' * MAX_DEPTH + "{}" + "}" * MAX_DEPTH,
        ):
            with pytest.raises(JSONError):
                Cursor(bad).skip_value()


class TestRJsonDom(object):
    def test_null_and_bool_singletons_and_type_separation(self):
        v_null = loads("null")
        assert v_null is JSON_NULL
        assert isinstance(v_null, JsonNull)
        for method in (
            "as_int", "as_uint", "as_uint_or_bigint", "as_str",
            "as_bool", "as_list", "as_int_list", "as_uint_list", "as_obj",
        ):
            with pytest.raises(JSONError):
                getattr(v_null, method)()

        v_true = loads("  true ")
        v_false = loads("false")
        assert v_true is JSON_TRUE
        assert v_false is JSON_FALSE
        assert isinstance(v_true, JsonBool)
        assert not isinstance(v_true, JsonInt)
        assert v_true.as_bool() is True
        assert v_false.as_bool() is False
        # Bool must NEVER silently coerce to int/uint/bigint.
        for v in (v_true, v_false):
            for method in ("as_int", "as_uint", "as_uint_or_bigint", "as_str", "as_list", "as_obj"):
                with pytest.raises(JSONError):
                    getattr(v, method)()

    def test_int_and_boundaries(self):
        for raw, expected in (
            ("0", 0),
            ("-0", 0),
            ("123", 123),
            ("-42", -42),
            (str(sys.maxint), sys.maxint),
            (str(-sys.maxint - 1), -sys.maxint - 1),
        ):
            v = loads(raw)
            assert isinstance(v, JsonInt)
            assert v.as_int() == expected
            if expected >= 0:
                assert v.as_uint() == expected
                small, big = v.as_uint_or_bigint()
                assert small == expected and big is None
            else:
                with pytest.raises(JSONError):
                    v.as_uint()
                with pytest.raises(JSONError):
                    v.as_uint_or_bigint()
            with pytest.raises(JSONError):
                v.as_bool()

    def test_bigint_overflow_and_sign(self):
        for raw in (
            str(sys.maxint + 1),
            "18446744073709551616",
            "123456789012345678901234567890",
        ):
            v = loads(raw)
            assert isinstance(v, JsonBigInt)
            with pytest.raises(JSONError) as exc_i:
                v.as_int()
            assert "overflow" in str(exc_i.value)
            with pytest.raises(JSONError) as exc_u:
                v.as_uint()
            assert "overflow" in str(exc_u.value)
            small, big = v.as_uint_or_bigint()
            assert small == -1 and big.str() == raw

        for raw in (
            str(-sys.maxint - 2),
            str(-sys.maxint - 1) + "0",
            "-18446744073709551616",
            "-123456789012345678901234567890",
        ):
            v = loads(raw)
            assert isinstance(v, JsonBigInt)
            with pytest.raises(JSONError):
                v.as_int()
            with pytest.raises(JSONError):
                v.as_uint()
            with pytest.raises(JSONError):
                v.as_uint_or_bigint()

    def test_float_variants_and_malformed_numbers(self):
        for raw in (
            "0.5",
            "-0.5",
            "0e1",
            "1.5",
            "3.14",
            "-0.5e+10",
            "1E-3",
            "-2e+3",
            "1e500",
            str(-sys.maxint - 1) + ".5",
            "123456789012345678901234567890.5",
        ):
            v = loads(" " + raw + " ")
            assert isinstance(v, JsonFloat)
            assert v.raw == raw
            with pytest.raises(JSONError):
                v.as_int()
            with pytest.raises(JSONError):
                v.as_uint()
            with pytest.raises(JSONError):
                v.as_uint_or_bigint()

        for bad in (
            "", "-", "1.", "1e", "1e+", "-.5", "abc", "123abc",
            "00", "01", "-00", "-01", "00.5", "01e2",
        ):
            with pytest.raises(JSONError):
                loads(bad)

    def test_arrays_and_int_list(self):
        assert loads("[]").as_list() == []
        assert loads("[]").as_int_list() == []
        assert loads("[]").as_uint_list() == []
        assert loads("[42]").as_int_list() == [42]
        assert loads("[42]").as_uint_list() == [42]
        assert loads("[ 1 , -2 , 3 ]").as_int_list() == [1, -2, 3]
        assert loads("[ 0 , 1 , 2 ]").as_uint_list() == [0, 1, 2]
        with pytest.raises(JSONError):
            loads("[ 1 , -2 , 3 ]").as_uint_list()

        mixed = loads('[1, true, false, null, "x\\ny", -2.5e1, {"k": 7}]')
        assert isinstance(mixed, JsonArray)
        items = mixed.as_list()
        assert len(items) == 7
        assert items[0].as_int() == 1
        assert items[1] is JSON_TRUE
        assert items[2] is JSON_FALSE
        assert items[3] is JSON_NULL
        assert items[4].as_str() == "x\ny"
        assert isinstance(items[5], JsonFloat)
        assert items[6].as_obj().get_int("k") == 7

        for bad_int_arr in ("[true]", '["1"]', "[1.5]", "[null]", "[18446744073709551616]"):
            with pytest.raises(JSONError):
                loads(bad_int_arr).as_int_list()
            with pytest.raises(JSONError):
                loads(bad_int_arr).as_uint_list()

    def test_object_typed_getters_and_escaped_keys(self):
        raw = (
            '{"i":-7,"u":9,"b":true,"s":"hi","a":[1,2],"na":[1,-2],"o":{"k":3},'
            '"n":null,"esc\\"k":"v","\\u0061\\nb":42}'
        )
        obj = loads(raw).as_obj()
        assert isinstance(obj, JsonObject)
        assert obj.get("missing") is None
        assert obj.get("n") is JSON_NULL

        assert obj.get_int("i") == -7
        assert obj.get_int("missing") == 0
        assert obj.get_int("missing", 5) == 5
        with pytest.raises(JSONError):
            obj.get_int("b")
        with pytest.raises(JSONError):
            obj.get_int("n")

        assert obj.get_uint("u") == 9
        assert obj.get_uint("missing") == 0
        with pytest.raises(JSONError):
            obj.get_uint("i")

        assert obj.get_bool("b") is True
        assert obj.get_bool("missing") is False
        assert obj.get_bool("missing", True) is True
        with pytest.raises(JSONError):
            obj.get_bool("u")

        assert obj.get_str("s") == "hi"
        assert obj.get_str("missing") == ""
        assert obj.get_str('esc"k') == "v"
        assert obj.get_int("a\nb") == 42
        with pytest.raises(JSONError):
            obj.get_str("u")

        assert len(obj.get_list("a")) == 2
        assert obj.get_list("missing") == []
        with pytest.raises(JSONError):
            obj.get_list("s")

        assert obj.get_int_list("a") == [1, 2]
        assert obj.get_int_list("na") == [1, -2]
        assert obj.get_int_list("missing") == []
        assert obj.get_opt_int_list("a") == [1, 2]
        assert obj.get_opt_int_list("missing") is None
        with pytest.raises(JSONError):
            obj.get_opt_int_list("n")

        assert obj.get_uint_list("a") == [1, 2]
        assert obj.get_uint_list("missing") == []
        assert obj.get_opt_uint_list("a") == [1, 2]
        assert obj.get_opt_uint_list("missing") is None
        with pytest.raises(JSONError):
            obj.get_uint_list("na")
        with pytest.raises(JSONError):
            obj.get_opt_uint_list("na")
        with pytest.raises(JSONError):
            obj.get_opt_uint_list("n")

        assert obj.get_obj("o").get_int("k") == 3
        with pytest.raises(JSONError):
            obj.get_obj("missing")
        with pytest.raises(JSONError):
            obj.get_obj("n")
        assert obj.get_opt_obj("o").get_int("k") == 3
        assert obj.get_opt_obj("missing") is None
        with pytest.raises(JSONError):
            obj.get_opt_obj("n")

    def test_loads_slice_and_invalid_json(self):
        v = loads('xxx{"a":1}yyy', 3, 10)
        assert v.as_obj().get_int("a") == 1

        for bad in (
            "",
            "   ",
            "tru",
            "fals",
            "nul",
            "undefined",
            "true1",
            "true false",
            "{} {}",
            "[1,]",
            '{"a":1,}',
            '{"a" 1}',
            "{1:2}",
            "[1 2]",
            "[1",
            '{"a":1',
            '{"a":1,"a":2}',
            '{"a":1,"\\u0061":2}',
            '{"outer":{"k":"bad","k":1}}',
        ):
            with pytest.raises(JSONError):
                loads(bad)

    def test_nesting_depth_limit(self):
        # Exact MAX_DEPTH boundary succeeds for empty and non-empty containers.
        assert isinstance(loads("[" * MAX_DEPTH + "]" * MAX_DEPTH), JsonArray)
        assert isinstance(loads("[" * MAX_DEPTH + "1" + "]" * MAX_DEPTH), JsonArray)
        assert isinstance(
            loads('{"a":' * (MAX_DEPTH - 1) + "{}" + "}" * (MAX_DEPTH - 1)),
            JsonObject,
        )
        assert isinstance(
            loads('{"a":' * MAX_DEPTH + "1" + "}" * MAX_DEPTH),
            JsonObject,
        )

        # MAX_DEPTH + 1 fails cleanly for both empty and non-empty containers.
        for deep in (
            "[" * (MAX_DEPTH + 1) + "]" * (MAX_DEPTH + 1),
            "[" * (MAX_DEPTH + 1) + "1" + "]" * (MAX_DEPTH + 1),
            '{"a":' * MAX_DEPTH + "{}" + "}" * MAX_DEPTH,
            '{"a":' * (MAX_DEPTH + 1) + "1" + "}" * (MAX_DEPTH + 1),
            '{"a":[' * (MAX_DEPTH // 2 + 1) + "0" + "]}" * (MAX_DEPTH // 2 + 1),
        ):
            with pytest.raises(JSONError) as exc:
                loads(deep)
            assert "depth" in str(exc.value)


# ---- rposix ---------------------------------------------------------------

class TestRPosix(object):
    def test_cpu_count(self):
        assert rposix.cpu_count() >= 1

    def test_pipe_write_all_read_all_and_read_exact(self):
        rfd, wfd = os.pipe()
        try:
            assert rposix.read_exact(rfd, 0) == ""
            rposix.write_all(wfd, "abcdef")
            rposix.close_quiet(wfd)
            wfd = -1
            assert rposix.read_exact(rfd, 2) == "ab"
            assert rposix.read_all(rfd) == "cdef"
            assert rposix.read_exact(rfd, 1) is None
        finally:
            rposix.close_quiet(rfd)
            rposix.close_quiet(wfd)

    def test_read_exact_multi_chunk(self):
        rfd, wfd = os.pipe()
        try:
            pid = os.fork()
            if pid == 0:
                os.close(rfd)
                try:
                    os.write(wfd, "hel")
                    os.write(wfd, "lo!")
                finally:
                    os.close(wfd)
                    os._exit(0)
            os.close(wfd)
            wfd = -1
            assert rposix.read_exact(rfd, 6) == "hello!"
            wpid, status = rposix.waitpid(pid)
            assert wpid == pid
            assert os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0
        finally:
            rposix.close_quiet(rfd)
            rposix.close_quiet(wfd)

    def test_raw_read_into_ccharp(self):
        rfd, wfd = os.pipe()
        buf = lltype.malloc(rffi.CCHARP.TO, 16, flavor='raw')
        try:
            rposix.write_all(wfd, "xyz123")
            rposix.close_quiet(wfd)
            wfd = -1
            n = rposix.raw_read(rfd, buf, 16)
            assert n == 6
            assert rraw.slice_buf(buf, 0, n) == "xyz123"
            assert rposix.raw_read(rfd, buf, 16) == 0
        finally:
            lltype.free(buf, flavor='raw')
            rposix.close_quiet(rfd)
            rposix.close_quiet(wfd)

    def test_close_quiet_handles_negative_and_closed(self):
        rposix.close_quiet(-1)
        rfd, wfd = os.pipe()
        os.close(rfd)
        os.close(wfd)
        rposix.close_quiet(rfd)

    def test_flush_stdio(self):
        rposix.flush_stdio()

    def test_redirect_fd_normal_and_on_exception(self, tmpdir):
        target = str(tmpdir.join("dst.txt"))
        other = str(tmpdir.join("src.txt"))
        dst_fd = os.open(target, os.O_RDWR | os.O_CREAT | os.O_TRUNC, 0o644)
        src_fd = os.open(other, os.O_RDWR | os.O_CREAT | os.O_TRUNC, 0o644)
        try:
            os.write(src_fd, "before\n")
            with rposix.redirect_fd(src_fd, dst_fd):
                os.write(src_fd, "during\n")
            try:
                with rposix.redirect_fd(src_fd, dst_fd):
                    os.write(src_fd, "exc\n")
                    raise RuntimeError("boom")
            except RuntimeError:
                pass
            os.write(src_fd, "after\n")
        finally:
            rposix.close_quiet(src_fd)
            rposix.close_quiet(dst_fd)
        with open(other) as f:
            assert f.read() == "before\nafter\n"
        with open(target) as f:
            assert f.read() == "during\nexc\n"

    def test_user_cache_dir_and_ensure_dir(self, tmpdir, monkeypatch):
        home = str(tmpdir.join("home"))
        rposix.ensure_dir(home)
        rposix.ensure_dir(home)  # idempotent
        monkeypatch.setenv("HOME", home)
        if sys.platform != "darwin":
            monkeypatch.delenv("XDG_CACHE_HOME", raising=False)
        app_dir = rposix.user_cache_dir("testapp", create=True)
        assert app_dir.endswith("/testapp")
        assert os.path.isdir(app_dir)
        monkeypatch.delenv("HOME", raising=False)
        if sys.platform != "darwin":
            monkeypatch.delenv("XDG_CACHE_HOME", raising=False)
        assert rposix.user_cache_dir("testapp") == ""


# ---- rraw -----------------------------------------------------------------

class TestRRaw(object):
    def test_ctz64(self):
        from rpython.rlib.rarithmetic import r_uint

        for bit in range(64):
            assert rraw.ctz64(r_uint(1) << bit) == bit
            if bit < 63:
                assert rraw.ctz64((r_uint(1) << bit) | (r_uint(1) << 63)) == bit

    def test_make_raw_array_ops(self):
        u32_arr = rffi.CArray(rffi.UINT)
        alloc, alloc_uninit, free, zero, grow, grow_uninit = (
            rraw.make_raw_array_ops(
                u32_arr, rffi.UINT, rffi.cast(rffi.UINT, 0), "test_u32",
                with_uninit=True,
            )
        )
        buf = alloc(4)
        try:
            assert rffi.cast(lltype.Signed, buf[0]) == 0
            buf[0] = rffi.cast(rffi.UINT, 11)
            buf[3] = rffi.cast(rffi.UINT, 44)
            buf = grow(buf, 4, 8)
            assert rffi.cast(lltype.Signed, buf[0]) == 11
            assert rffi.cast(lltype.Signed, buf[3]) == 44
            assert rffi.cast(lltype.Signed, buf[7]) == 0
            zero(buf, 8)
            assert rffi.cast(lltype.Signed, buf[0]) == 0
            assert rffi.cast(lltype.Signed, buf[3]) == 0
        finally:
            free(buf)

        ubuf = alloc_uninit(2)
        try:
            ubuf[0] = rffi.cast(rffi.UINT, 7)
            ubuf[1] = rffi.cast(rffi.UINT, 9)
            ubuf = grow_uninit(ubuf, 2, 4)
            assert rffi.cast(lltype.Signed, ubuf[0]) == 7
            assert rffi.cast(lltype.Signed, ubuf[1]) == 9
        finally:
            free(ubuf)

    def test_raw_buf_copy_grow_move_and_slice(self):
        buf = lltype.malloc(rffi.CCHARP.TO, 8, flavor='raw')
        try:
            rraw.copy_str_to_raw_buf(buf, 0, "abcdefgh")
            assert rraw.slice_buf(buf, 0, 8) == "abcdefgh"
            assert rraw.slice_buf(buf, 2, 5) == "cde"
            assert rraw.slice_buf(buf, 4, 4) == ""
            # Overlapping shift left
            rraw.move_raw_buf(buf, 0, 3, 5)
            assert rraw.slice_buf(buf, 0, 5) == "defgh"
            # Overlapping shift right
            rraw.move_raw_buf(buf, 2, 0, 4)
            assert rraw.slice_buf(buf, 0, 6) == "dedefg"
            # Grow preserves bytes
            buf = rraw.grow_raw_buf(buf, 6, 16)
            assert rraw.slice_buf(buf, 0, 6) == "dedefg"
        finally:
            lltype.free(buf, flavor='raw')

    def test_move_raw_buf_overlap_and_edge_cases(self):
        buf = lltype.malloc(rffi.CCHARP.TO, 16, flavor='raw')
        try:
            # Backward overlap (dst < src)
            rraw.copy_str_to_raw_buf(buf, 0, "0123456789abcdef")
            rraw.move_raw_buf(buf, 1, 3, 10)
            assert rraw.slice_buf(buf, 0, 16) == "03456789abcbcdef"

            # Forward overlap (dst > src)
            rraw.copy_str_to_raw_buf(buf, 0, "0123456789abcdef")
            rraw.move_raw_buf(buf, 5, 2, 9)
            assert rraw.slice_buf(buf, 0, 16) == "0123423456789aef"

            # Non-overlapping left and right
            rraw.copy_str_to_raw_buf(buf, 0, "0123456789abcdef")
            rraw.move_raw_buf(buf, 0, 12, 4)
            assert rraw.slice_buf(buf, 0, 16) == "cdef456789abcdef"
            rraw.move_raw_buf(buf, 8, 0, 4)
            assert rraw.slice_buf(buf, 0, 16) == "cdef4567cdefcdef"

            # No-op edge cases: count <= 0 and dst == src
            snap = rraw.slice_buf(buf, 0, 16)
            rraw.move_raw_buf(buf, 0, 4, 0)
            rraw.move_raw_buf(buf, 0, 4, -5)
            rraw.move_raw_buf(buf, 3, 3, 6)
            assert rraw.slice_buf(buf, 0, 16) == snap
        finally:
            lltype.free(buf, flavor='raw')

    def test_unaligned_loads_on_str_and_raw_buf(self):
        data = "\x01\x02\x03\x04\x05\x06\x07\x08"
        raw = lltype.malloc(rffi.CCHARP.TO, 8, flavor='raw')
        try:
            rraw.copy_str_to_raw_buf(raw, 0, data)
            for src in (data, raw):
                assert rraw.load_u8(src, 0) == 0x01
                if rraw.IS_LITTLE_ENDIAN:
                    assert rraw.load_u16(src, 0) == 0x0201
                    assert rraw.load_u32(src, 0) == 0x04030201
                    if rraw.IS_64BIT:
                        assert rraw.load_u64(src, 0) == 0x0807060504030201
                assert rraw.slice_buf(src, 2, 5) == "\x03\x04\x05"
                assert rraw.slice_buf(src, 3, 3) == ""
        finally:
            lltype.free(raw, flavor='raw')

    def test_pack_and_unpack_u32_le(self):
        for val in (0, 1, 0x12345678, 0xFFFFFFFF):
            packed = rraw.pack_u32_le(val)
            assert len(packed) == 4
            assert rraw.unpack_u32_le(packed, 0) == val
        assert rraw.unpack_u32_le("xx" + rraw.pack_u32_le(42), 2) == 42


# ---- rrawmap --------------------------------------------------------------

class TestRRawMap(object):
    def test_int_map_basic_grow_clear_and_limit(self):
        with rrawmap.IntMap(capacity=4, keep_cap=4) as m:
            assert m.get(1, -1) == -1
            for k in range(1, 20):
                m.set(k, k * 10)
            for k in range(1, 20):
                assert m.get(k, -1) == k * 10
            m.set(5, 999)
            assert m.get(5, -1) == 999
            m.clear()
            assert m.size == 0
            assert m.get(1, -1) == -1
            # Sparse clear shrinks back to keep_cap
            m.set(1, 42)
            m.clear()
            assert m.mask + 1 == 4
        with rrawmap.IntMap(capacity=4, keep_cap=4, limit=8) as bounded:
            for k in range(1, 20):
                bounded.set(k, k)
            assert bounded.mask + 1 <= 8
        # Non-power-of-two keep_cap must round up to power of two on shrink
        with rrawmap.IntMap(capacity=4, keep_cap=10) as non_pow2:
            assert non_pow2.keep_cap == 16
            for k in range(1, 20):
                non_pow2.set(k, k)
            non_pow2.clear()
            non_pow2.set(1, 1)
            non_pow2.clear()
            assert non_pow2.mask + 1 == 16
            for k in range(1, 20):
                non_pow2.set(k, k * 2)
            assert non_pow2.get(15, -1) == 30
        # capacity=1, limit=1 must still keep at least 2 slots (no infinite probe)
        with rrawmap.IntMap(capacity=1, keep_cap=1, limit=1) as tiny:
            assert tiny.mask + 1 >= 2
            tiny.set(1, 10)
            tiny.set(2, 20)
            assert tiny.get(99, -1) == -1

    def test_int_set_basic_grow_clear_and_limit(self):
        with rrawmap.IntSet(capacity=4, keep_cap=4, limit=8) as s:
            assert not s.contains(1)
            s.add(1)
            s.add(1)
            assert s.contains(1)
            assert s.size == 1
            for k in range(1, 15):
                s.add(k)
            assert s.mask + 1 <= 8
            s.clear()
            assert s.size == 0
            assert not s.contains(1)

    def test_u32_map_and_overflow(self):
        with rrawmap.U32Map(capacity=4, keep_cap=4) as m:
            for k in range(1, 10):
                m.set(k, k + 100)
            for k in range(1, 10):
                assert m.get(k, -1) == k + 100
            big_key = (1 << 31) + 5
            assert m.get(big_key, -1) == -1
            m.set(big_key, 777)
            assert m.get(big_key, -1) == 777
            m.clear()
            assert m.get(1, -1) == -1
            assert m.get(big_key, -1) == -1

    def test_pair_map_basic_grow_clear_and_limit(self):
        with rrawmap.PairMap(capacity=4, keep_cap=4) as m:
            assert m.get(1, 2, -1) == -1
            # k2 == 0 and updates to existing keys
            m.set(1, 0, 77)
            assert m.get(1, 0, -1) == 77
            m.set(1, 0, 88)
            assert m.get(1, 0, -1) == 88
            assert m.size == 1
            # Sparse dirty-list clear (no resize yet)
            assert m._dirty_count == 1
            m.clear()
            assert m.size == 0
            assert m._dirty_count == 0
            assert m.get(1, 0, -1) == -1

            # Resize preserving all pairs, then shrink back to keep_cap
            for i in range(1, 16):
                m.set(i, i * 3, i * 100)
                m.set(i, 0, i * 10)
            assert m.mask + 1 >= 64
            for i in range(1, 16):
                assert m.get(i, i * 3, -1) == i * 100
                assert m.get(i, 0, -1) == i * 10
            m.clear()
            assert m.size == 0
            assert m.get(1, 3, -1) == -1
            # Sparse population clear shrinks back to keep_cap
            m.set(1, 9, 42)
            assert m._dirty_count == 1
            m.clear()
            assert m.mask + 1 == 4
            assert m.get(1, 9, -1) == -1

        # Full clear when dirty list overflows _DIRTY_CAP without resizing
        cap = 16384
        assert rrawmap._DIRTY_CAP * 2 < cap
        with rrawmap.PairMap(capacity=cap, keep_cap=cap) as big:
            n = rrawmap._DIRTY_CAP + 5
            for i in range(1, n + 1):
                big.set(i, i + 1, i * 7)
            assert big._dirty_count == -1
            assert big.get(1, 2, -1) == 7
            assert big.get(n, n + 1, -1) == n * 7
            big.clear()
            assert big.size == 0
            assert big._dirty_count == 0
            assert big.get(1, 2, -1) == -1
            assert big.get(n // 2, n // 2 + 1, -1) == -1
            assert big.get(n, n + 1, -1) == -1

        # Limit enforcement caps capacity and resets dirty tracking
        with rrawmap.PairMap(capacity=4, keep_cap=4, limit=8) as bounded:
            for i in range(1, 20):
                bounded.set(i, i + 100, i)
            assert bounded.mask + 1 <= 8
            assert bounded.get(19, 119, -1) == 19
        # capacity=1, limit=1 still keeps >= 2 slots
        with rrawmap.PairMap(capacity=1, keep_cap=1, limit=1) as tiny:
            assert tiny.mask + 1 >= 2
            tiny.set(1, 2, 10)
            tiny.set(3, 4, 20)
            assert tiny.get(99, 100, -1) == -1

        # Non-power-of-two keep_cap rounds up to power of two on shrink
        with rrawmap.PairMap(capacity=4, keep_cap=10) as non_pow2:
            assert non_pow2.keep_cap == 16
            for i in range(1, 20):
                non_pow2.set(i, i, i * 2)
            non_pow2.clear()
            non_pow2.set(1, 1, 9)
            non_pow2.clear()
            assert non_pow2.mask + 1 == 16
            assert non_pow2.get(1, 1, -1) == -1

        # Context manager frees on both normal exit and exception
        with rrawmap.PairMap(capacity=4) as cm:
            cm.set(1, 2, 3)
        assert cm.mask == -1
        with pytest.raises(RuntimeError):
            with rrawmap.PairMap(capacity=4) as cm2:
                cm2.set(1, 2, 3)
                raise RuntimeError("boom")
        assert cm2.mask == -1


# ---- rutf8 ----------------------------------------------------------------

class TestRUtf8(object):
    def test_codepoint_count(self):
        assert rutf8.codepoint_count("") == 0
        assert rutf8.codepoint_count("abc") == 3
        # "∀ → ↦" = 3 multi-byte codepoints + 2 ASCII spaces
        assert rutf8.codepoint_count("\xe2\x88\x80 \xe2\x86\x92 \xe2\x86\xa6") == 5
        # 4-byte emoji U+1F600
        assert rutf8.codepoint_count("\xf0\x9f\x98\x80") == 1

    def test_decode_codepoints_and_rfc3629_invalid_fallback(self):
        assert rutf8.decode_codepoints("A") == [65]
        # é (U+00E9), ∀ (U+2200), 😀 (U+1F600)
        s = "\xc3\xa9\xe2\x88\x80\xf0\x9f\x98\x80"
        assert rutf8.decode_codepoints(s) == [0xE9, 0x2200, 0x1F600]
        # Invalid byte falls back to raw byte value
        assert rutf8.decode_codepoints("\xffa") == [0xFF, ord("a")]
        # Overlong '/' (\xc0\xaf) must not decode to 0x2f
        assert rutf8.decode_codepoints("\xc0\xaf") == [0xC0, 0xAF]
        # Overlong 3-byte (\xe0\x80\xaf) and UTF-16 surrogate (\xed\xa0\x80)
        assert rutf8.decode_codepoints("\xe0\x80\xaf") == [0xE0, 0x80, 0xAF]
        assert rutf8.decode_codepoints("\xed\xa0\x80") == [0xED, 0xA0, 0x80]
        # Out-of-range > U+10FFFF (\xf4\x90\x80\x80)
        assert rutf8.decode_codepoints("\xf4\x90\x80\x80") == [
            0xF4, 0x90, 0x80, 0x80,
        ]


# ---- rsignal, rgcstats, rterminal, rdynload, rstack, rcli, core -----------

class TestMiscRlib(object):
    def test_rgcstats_untranslated_zeros(self):
        assert rgcstats.gc_time_seconds() == 0.0
        assert rgcstats.bytes_allocated() == 0
        assert rgcstats.peak_allocated_memory() == 0
        assert rgcstats.live_memory() == 0
        assert rgcstats.arena_memory() == 0
        assert rgcstats.rawmalloced_memory() == 0
        assert rgcstats.peak_memory() == 0

    def test_rsignal_install_poll_and_multi_signal_preservation(self):
        assert rsignal.poll_flag(-1) is False
        if rsignal.STATUS_SIGNAL >= 0 and hasattr(signal, "SIGUSR2"):
            prev_status = signal.getsignal(rsignal.STATUS_SIGNAL)
            prev_usr2 = signal.getsignal(signal.SIGUSR2)
            try:
                rsignal.install_flag(rsignal.STATUS_SIGNAL)
                rsignal.install_flag(signal.SIGUSR2)
                # Clear any stale pending state
                rsignal.poll_flag(rsignal.STATUS_SIGNAL)
                rsignal.poll_flag(signal.SIGUSR2)
                os.kill(os.getpid(), rsignal.STATUS_SIGNAL)
                os.kill(os.getpid(), signal.SIGUSR2)
                # Polling STATUS_SIGNAL must not discard pending SIGUSR2
                assert rsignal.poll_flag(rsignal.STATUS_SIGNAL) is True
                assert rsignal.poll_flag(rsignal.STATUS_SIGNAL) is False
                assert rsignal.poll_flag(signal.SIGUSR2) is True
                assert rsignal.poll_flag(signal.SIGUSR2) is False
            finally:
                signal.signal(rsignal.STATUS_SIGNAL, prev_status)
                signal.signal(signal.SIGUSR2, prev_usr2)

    def test_rterminal_ansi_fg_rgb_and_pipe_width(self):
        assert rterminal.ansi_fg_rgb(None) is None
        assert rterminal.ansi_fg_rgb("569cd6") == "\033[38;2;86;156;214m"
        assert rterminal.ansi_fg_rgb("569cd6", bold=True) == "\033[1;38;2;86;156;214m"
        assert rterminal.ANSI_RESET == "\033[0m"
        with pytest.raises(ValueError):
            rterminal.ansi_fg_rgb("12345")
        with pytest.raises(ValueError):
            rterminal.ansi_fg_rgb("1234567")
        rfd, wfd = os.pipe()
        try:
            assert rterminal.terminal_width(rfd) == -1
        finally:
            rposix.close_quiet(rfd)
            rposix.close_quiet(wfd)

    def test_rdynload_shared_library_name(self):
        name = rdynload.shared_library_name("foo")
        if sys.platform == "darwin":
            assert name == "libfoo.dylib"
            assert rdynload.shared_library_name("foo", prefix="") == "foo.dylib"
        elif sys.platform == "win32":
            assert name == "libfoo.dll"
            assert rdynload.shared_library_name("foo", prefix="") == "foo.dll"
        else:
            assert name == "libfoo.so"
            assert rdynload.shared_library_name("foo", prefix="") == "foo.so"

    def test_rstack_constants_and_rlineedit_history_path(self):
        assert rstack.WANTED > 0
        assert callable(rstack.grow)
        assert rlineedit._resolve_history_path("/tmp/h", "ignored") == "/tmp/h"
        assert rlineedit._resolve_history_path("", None) == ""

    def test_rlineedit_close_resets_completion_and_guards_double_close(self):
        editor = rlineedit.try_open()
        if editor is not None:
            editor.enable_completion(lambda prefix: [prefix + "_x"])
            rlineedit._completion.matches = ["stale"]
            editor.close()
            assert editor._closed is True
            assert rlineedit._completion.matcher is rlineedit._no_matches
            assert rlineedit._completion.matches == []
            # Calling close() twice must be a safe no-op.
            editor.close()

    def test_rcli_default_version_isolated(self):
        cli = rcli.CLI()
        stderr = BytesIO()
        rc = cli.main(["prog", "--version"], (BytesIO(), BytesIO(), stderr))
        assert rc == 0
        assert stderr.getvalue() == "cli unknown\n"

    def test_rcli_usage_error_formats_executable_and_help_returns(self):
        cli = rcli.CLI(executable="mytool")
        grp = cli.subcli("grp", help="Group help.")

        @cli.subcommand(["ARG"], help="Check help.")
        def check(self, args, stdin, stdout, stderr):
            self.usage_error("Bad arg")

        @grp.subcommand([], help="Leaf help.")
        def leaf(self, args, stdin, stdout, stderr):
            return 0

        # Command.help / SubCLI.help return UsageError instead of raising directly.
        cmd_help = check.help("mytool/__main__.py")
        assert isinstance(cmd_help, rcli.UsageError)
        assert cmd_help.exit_code == 0
        assert "pypy -m mytool check ARG" in cmd_help.message
        grp_help = grp.help("/usr/local/bin/mytool")
        assert isinstance(grp_help, rcli.UsageError)
        assert grp_help.exit_code == 0
        assert "mytool grp <subcommand>" in grp_help.message

        # usage_error formats invoked executable via _format_executable.
        stderr = BytesIO()
        rc = cli.main(
            ["mytool/__main__.py", "check", "x"],
            (BytesIO(), BytesIO(), stderr),
        )
        assert rc == 1
        assert "pypy -m mytool check ARG" in stderr.getvalue()

        stderr2 = BytesIO()
        rc2 = cli.main(
            ["/usr/local/bin/mytool", "check"],
            (BytesIO(), BytesIO(), stderr2),
        )
        assert rc2 == 1
        assert "  mytool check ARG" in stderr2.getvalue()

    def test_count_and_r_dict_eq(self):
        c = count()
        assert c.next() == 0
        assert c.next() == 1
        c2 = count(10)
        assert c2.next() == 10
        assert c2.next() == 11
        assert r_dict_eq({"a": 1}, {"a": 1})
        assert not r_dict_eq({"a": 1}, {"a": 2})


# ---- rzstd ----------------------------------------------------------------

class TestRZstd(object):
    def test_compress_decompress_roundtrip_and_stream_primitives(self):
        import struct
        from rpython.rlib.rarithmetic import r_uint

        payload = (
            struct.pack("<BHBhIiQq", 0xAB, 0x1234, 0xFE, -12345, 0xCAFEBABE,
                        -123456789, 0x0102030405060708, -987654321012345)
            + "hello world\x00"
            + ("xyz" * 4000)
        )
        comp = rzstd.compress_bytes(payload)
        assert rzstd.decompress_bytes(comp) == payload

        # Exercise tiny output buffer to test cross-boundary slow paths.
        with rzstd.ZstdStreamReader.from_bytes(comp, out_cap=19) as zr:
            assert zr.peek_dict_id() == r_uint(0)
            assert zr.read_u8() == 0xAB
            assert zr.read_u16_le() == 0x1234
            assert zr.read_i8() == -2
            assert zr.read_i16_le() == -12345
            assert zr.read_u32_le() == r_uint(0xCAFEBABE)
            assert zr.read_i32_le() == -123456789
            assert zr.read_u64_le() == r_uint(0x0102030405060708)
            assert zr.read_i64_le() == -987654321012345
            assert zr.read_cstr() == "hello world"
            zr.skip(3000)
            assert zr.read_bytes(9000) == "xyz" * 3000
            zr.refill()
            assert zr.eof
            with pytest.raises(rzstd.ZstdError):
                zr.read_bytes(-1)
            with pytest.raises(rzstd.ZstdError):
                zr.skip(-1)

    def test_stream_from_fd_bounded_and_concatenated(self, tmpdir):
        p1 = "alpha " * 5000
        p2 = "beta " * 3000
        c1 = rzstd.compress_bytes(p1)
        c2 = rzstd.compress_bytes(p2)
        path = str(tmpdir.join("stream.zst"))
        with open(path, "wb") as f:
            f.write(c1)
            f.write(c2)
            f.write("TRAILING")

        fd = os.open(path, os.O_RDONLY)
        try:
            # Read only frame 1 using bounded comp_size.
            with rzstd.ZstdStreamReader(fd, comp_size=len(c1), in_cap=64, out_cap=97) as zr:
                assert zr.read_all() == p1
            # Next bytes on fd must be frame 2 cleanly aligned.
            with rzstd.ZstdStreamReader(fd, comp_size=len(c2), in_cap=64, out_cap=64) as zr:
                assert zr.read_all() == p2
            assert os.read(fd, 16) == "TRAILING"
        finally:
            os.close(fd)

        # Exercise unbounded streaming (comp_size=-1) on a pipe.
        rfd, wfd = os.pipe()
        try:
            rposix.write_all(wfd, c1)
            rposix.close_quiet(wfd)
            wfd = -1
            with rzstd.ZstdStreamReader(rfd, comp_size=-1, in_cap=64, out_cap=67) as zr:
                assert zr.read_bytes(128) == p1[:128]
                assert zr.read_all() == p1[128:]
        finally:
            rposix.close_quiet(rfd)
            rposix.close_quiet(wfd)

        # Concatenated frames in a single reader.
        with rzstd.ZstdStreamReader.from_bytes(c1 + c2, out_cap=128) as zr:
            assert zr.read_all() == p1 + p2

    def test_stream_with_dictionary_and_short_prefill_peek(self, tmpdir):
        import struct
        from rpython.rlib.rarithmetic import r_uint

        # 1. Raw-content dictionary round-trip.
        dict_data = "Lean.Expr.app Lean.Name.str ConstantInfo " * 64
        payload = "Lean.Expr.app Lean.Name.str " * 200 + "unique tail"
        comp = rzstd.compress_bytes(payload, dict_bytes=dict_data)
        with rzstd.ZstdDDict.from_bytes(dict_data) as ddict:
            assert rzstd.decompress_bytes(comp, ddict=ddict) == payload
            with rzstd.ZstdStreamReader.from_bytes(comp, out_cap=64) as zr:
                zr.set_ddict(ddict)
                assert zr.read_all() == payload

        # 2. Regression test: zstd frame header with explicit 4-byte dict ID
        #    prefilled with only 4 bytes (< 18-byte max frame header).
        #    peek_dict_id() must top up from fd before querying libzstd.
        expected_did = 0x12345678
        # Zstd magic (4B) + FHD 0x23 (SingleSegment=1, DictID_Flag=3 -> 4B)
        # + 4B dictID + 1B FCS (0) + 3B empty last raw block = 13B valid frame.
        hdr_frame = (
            "\x28\xb5\x2f\xfd\x23"
            + struct.pack("<I", expected_did)
            + "\x00\x01\x00\x00"
        )
        p = str(tmpdir.join("short_prefill.zst"))
        with open(p, "wb") as f:
            f.write(hdr_frame)
        fd = os.open(p, os.O_RDONLY)
        raw = lltype.malloc(rffi.CCHARP.TO, 4, flavor='raw')
        try:
            head = os.read(fd, 4)
            rraw.copy_str_to_raw_buf(raw, 0, head)
            with rzstd.ZstdStreamReader(fd, comp_size=len(hdr_frame) - 4) as zr:
                zr.prefill_raw(raw, 0, 4)
                assert zr.peek_dict_id() == r_uint(expected_did)
        finally:
            lltype.free(raw, flavor='raw')
            os.close(fd)

    def test_corrupted_and_truncated_frames_raise(self):
        with pytest.raises(rzstd.ZstdError):
            rzstd.decompress_bytes("not a zstd frame")
        comp = rzstd.compress_bytes("hello " * 1000)
        with pytest.raises(rzstd.ZstdError):
            rzstd.decompress_bytes(comp[:len(comp) // 2])

    def test_candidate_library_paths_env_var(self, monkeypatch):
        monkeypatch.setenv("RPYLEAN_LIBZSTD", "/should/not/be/read")
        monkeypatch.setenv("CUSTOM_LIBZSTD_PATH", "/custom/libzstd.so")
        assert "/should/not/be/read" not in rzstd._candidate_library_paths()
        paths = rzstd._candidate_library_paths(env_var="CUSTOM_LIBZSTD_PATH")
        assert paths[0] == "/custom/libzstd.so"
