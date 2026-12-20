"""
Tests for ``rpylean._rlib`` extra RPython standard library modules.
"""

from io import BytesIO
import errno
import os
import signal
import sys

from rpython.rtyper.lltypesystem import lltype, rffi
import pytest

from rpylean._rlib import (
    attach_methods,
    count,
    fill_fixed_list,
    grow_fixed_list,
    new_fixed_list,
    r_dict_eq,
    rarithmetic,
    ratomic,
    rbigint,
    rbufio,
    rcli,
    rdynload,
    rforkpool,
    rformat,
    rgcstats,
    rhex,
    rjson,
    rlineedit,
    rposix,
    rraw,
    rrawmap,
    rrawvec,
    rrepl,
    rsignal,
    rstack,
    rswar,
    rterminal,
    rtokens,
    rutf8,
    rzstd,
    set_padded,
)
from rpylean._rlib.rjson import (
    JSON_FALSE,
    JSON_NULL,
    JSON_TRUE,
    MAX_DEPTH,
    Cursor,
    JsonArray,
    JsonBigInt,
    JsonBool,
    JSONError,
    JsonFloat,
    JsonInt,
    JsonNull,
    JsonObject,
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
        with pytest.raises(RuntimeError), rrawmap.PairMap(capacity=4) as cm2:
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


# ---- rsignal, rgcstats, rterminal, rdynload, rstack, rcli, core -----------

class TestMiscRlib(object):
    def test_rgcstats_untranslated_zeros_and_floor_nursery(self):
        from rpython.memory.gc import env as gc_env

        assert rgcstats.gc_time_seconds() == 0.0
        assert rgcstats.bytes_allocated() == 0
        assert rgcstats.peak_allocated_memory() == 0
        assert rgcstats.live_memory() == 0
        assert rgcstats.arena_memory() == 0
        assert rgcstats.rawmalloced_memory() == 0
        assert rgcstats.peak_memory() == 0

        samples = [4 * 1024 * 1024]
        orig = gc_env.estimate_best_nursery_size
        try:
            gc_env.estimate_best_nursery_size = lambda: samples[0]
            prev = rgcstats.floor_nursery_size(32 * 1024 * 1024)
            assert prev is not None
            # Small positive estimate is floored
            assert gc_env.estimate_best_nursery_size() == 32 * 1024 * 1024
            # Larger estimate is preserved
            samples[0] = 64 * 1024 * 1024
            assert gc_env.estimate_best_nursery_size() == 64 * 1024 * 1024
            # Estimate failure (<= 0) is preserved
            samples[0] = -1
            assert gc_env.estimate_best_nursery_size() == -1
            samples[0] = 0
            assert gc_env.estimate_best_nursery_size() == 0
        finally:
            gc_env.estimate_best_nursery_size = orig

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

    def test_skip_cstr_and_from_fd_reader(self, tmpdir):
        payload = "prefix\x00" + ("a" * 300) + "\x00TAIL"
        comp = rzstd.compress_bytes(payload)
        with rzstd.ZstdStreamReader.from_bytes(comp, out_cap=64) as zr:
            assert zr.read_cstr() == "prefix"
            zr.skip_cstr()
            assert zr.read_bytes(4) == "TAIL"

        path = str(tmpdir.join("handoff.bin"))
        with open(path, "wb") as f:
            f.write("HDR!" + comp + "END")
        fd = os.open(path, os.O_RDONLY)
        try:
            with rbufio.BufferedFdReader(fd, cap=64) as fr:
                assert fr.read_bytes(4) == "HDR!"
                # Negative comp_size raises without mutating reader position
                saved_pos = fr.pos
                with pytest.raises(rzstd.ZstdError):
                    rzstd.ZstdStreamReader.from_fd_reader(fr, -1)
                assert fr.pos == saved_pos
                with rzstd.ZstdStreamReader.from_fd_reader(fr, len(comp)) as zr:
                    assert zr.read_all() == payload
                assert fr.read_bytes(3) == "END"
        finally:
            os.close(fd)

        # Failed prefill_raw closes zr and leaves reader.pos untouched
        fd2 = os.open(path, os.O_RDONLY)
        try:
            with rbufio.BufferedFdReader(fd2, cap=64) as fr2:
                assert fr2.read_bytes(4) == "HDR!"
                saved_pos = fr2.pos
                orig_prefill = rzstd.ZstdStreamReader.prefill_raw

                def _boom(self, src, src_off, n):
                    raise RuntimeError("prefill failed")

                rzstd.ZstdStreamReader.prefill_raw = _boom
                try:
                    with pytest.raises(RuntimeError):
                        rzstd.ZstdStreamReader.from_fd_reader(fr2, len(comp))
                finally:
                    rzstd.ZstdStreamReader.prefill_raw = orig_prefill
                assert fr2.pos == saved_pos
        finally:
            os.close(fd2)


# ---- core _rlib helpers ---------------------------------------------------

class TestCoreRlibHelpers(object):
    def test_count_next_bounded(self):
        c = count(1)
        assert c.next_bounded(3) == 1
        assert c.next_bounded(3) == 2
        assert c.next_bounded(3) == -1
        assert c.next_bounded(3) == -1

    def test_fixed_list_helpers(self):
        lst = new_fixed_list(4, 0)
        assert lst == [0, 0, 0, 0]
        lst[0] = 10
        lst[1] = 20
        grown = grow_fixed_list(lst, 2, -1)
        assert grown == [10, 20, -1, -1, -1, -1, -1, -1]
        assert grow_fixed_list([], 0, None) == [None]
        fill_fixed_list(grown, 4, 7, start=1)
        assert grown[:5] == [10, 7, 7, 7, -1]

    def test_set_padded(self):
        tbl = []
        set_padded(tbl, 0, "a", "")
        set_padded(tbl, 3, "d", "")
        set_padded(tbl, 1, "b", "")
        assert tbl == ["a", "b", "", "d"]
        with pytest.raises(IndexError):
            set_padded(tbl, -1, "x", "")

    def test_attach_methods(self):
        class Target(object):
            _attrs_ = ['x']

        class Methods(object):
            _attrs_ = ['bad']
            _immutable_fields_ = ['bad']

            def greet(self):
                return "hi"

        attach_methods(Target, Methods)
        assert Target().greet() == "hi"
        assert Target._attrs_ == ['x']
        assert not hasattr(Target, '_immutable_fields_')


# ---- rtokens & rformat ----------------------------------------------------

class TestRTokensAndRFormat(object):
    def test_tokens_theme_and_diagnostic(self):
        kw = rtokens.Token("kw", default_color="ff0000", bold=True)
        theme = rtokens.build_theme([kw, rtokens.PLAIN])
        assert "kw" in theme and "plain" not in theme
        fmt_color = rtokens.make_color_formatter(theme)
        assert fmt_color([kw.emit("x"), rtokens.PLAIN.emit("y")]) == (
            "\033[1;38;2;255;0;0mx\033[0my"
        )
        d = rtokens.Diagnostic(
            [rtokens.PLAIN.emit("a "), kw.emit("bad"), rtokens.PLAIN.emit(" b")],
            (1, 2),
            [rtokens.PLAIN.emit("\nmsg")],
        )
        assert str(d) == "a bad b\n  ^^^\n  msg"
        buf = rtokens.BufferTokenWriter(fmt_color)
        buf.writeline_diagnostic(d)
        assert "^^^" in buf.getvalue()

        out = BytesIO()
        w_no = rtokens.writer_from_arg("no", out, fmt_color)
        assert w_no.formatter is rtokens.FORMAT_PLAIN
        w_yes = rtokens.writer_from_arg("yes", out, fmt_color)
        assert w_yes.formatter is fmt_color
        with pytest.raises(rcli.UsageError):
            rtokens.writer_from_arg("bogus", out, fmt_color)

        # Inverted span (end < start) must not emit bogus extents
        d_inv = rtokens.Diagnostic(
            [rtokens.PLAIN.emit("a"), rtokens.PLAIN.emit("b")],
            (2, 1),
            [rtokens.PLAIN.emit("m")],
        )
        assert str(d_inv) == "abm"

    def test_rformat_layout_and_tags(self):
        kw = rtokens.Token("kw", default_color="569cd6")
        doc = rformat.group(
            rformat.nest(
                2,
                rformat.join(
                    rformat.LINE,
                    [
                        rformat.text(kw, "let"),
                        rformat.tag(rformat.text_tag("id", "alpha")),
                        rformat.text(rtokens.PLAIN, "beta"),
                    ],
                ),
            ),
        )
        assert rformat.pretty(doc, width=80) == "let alpha beta"
        assert rformat.pretty(doc, width=6) == "let\n  alpha\n  beta"
        toks, span = rformat.render(doc, width=80)
        assert rtokens.FORMAT_PLAIN(toks[span[0]:span[1]]) == "alpha"
        # Negative nest indent clamps cleanly to 0
        neg_doc = rformat.nest(-5, rformat.append(rformat.text(rtokens.PLAIN, "a"), rformat.append(rformat.LINE, rformat.text(rtokens.PLAIN, "b"))))
        assert rformat.pretty(neg_doc, width=1) == "a\nb"


# ---- rforkpool, rposix extensions & rcli extensions -----------------------

class TestRForkPoolAndRPosixRCli(object):
    def test_build_chunks_grouped_and_parallel_batch(self):
        # jobs == 0 must not ZeroDivisionError
        s0, e0 = rforkpool.build_chunks(10, 0)
        assert s0[0] == 0 and e0[-1] == 10

        grp = [-1, 1, 1, 1, 1, -1, 2, 2, -1, -1]
        starts, ends = rforkpool.build_chunks(10, 4, groups=grp)
        # Group 1 (indices 1..4) and group 2 (indices 6..7) must not be split.
        for s, e in zip(starts, ends):
            if s <= 1 < e:
                assert e >= 5
            if s <= 6 < e:
                assert e >= 8

        class _EchoRunner(rforkpool.ChunkRunner):
            def group_of(self, idx):
                return grp[idx]

            def run_chunk(self, start, end, sink):
                for i in range(start, end):
                    sink.record_done()
                    if i % 3 == 0:
                        sink.record_output(i, "out:%d" % i)
                    if i == 7:
                        sink.record_error(i, "err:7")

        # group_source callback produces identical chunks with zero list alloc
        s_cb, e_cb = rforkpool.build_chunks(10, 4, group_source=_EchoRunner())
        assert (s_cb, e_cb) == (starts, ends)

        # Serial fallback when below min_fork_items
        inf_s = rforkpool.start_parallel_batch(
            10, 2, _EchoRunner(), min_fork_items=100,
        )
        assert inf_s.work_r == -1
        res_s = rforkpool.finish_parallel_batch(inf_s)
        assert res_s.total_done == 10
        assert res_s.worker_errors is None
        assert res_s.outputs[0] == "out:0" and res_s.outputs[9] == "out:9"
        assert res_s.errors[7] == "err:7"
        # Double finish is a safe no-op
        res_dup = rforkpool.finish_parallel_batch(inf_s)
        assert res_dup.total_done == 0

        # Forked execution matches serial output exactly (both parent_participates modes)
        for pp in (True, False):
            inf_p = rforkpool.start_parallel_batch(
                10, 2, _EchoRunner(), has_groups=True, parent_participates=pp,
            )
            res_p = rforkpool.finish_parallel_batch(inf_p)
            assert res_p.total_done == 10
            assert res_p.worker_errors is None
            assert res_p.outputs == res_s.outputs
            assert res_p.errors == res_s.errors

        # Abort followed by finish must not re-run chunks
        inf_a = rforkpool.start_parallel_batch(10, 2, _EchoRunner())
        rforkpool.abort_parallel_batch(inf_a)
        res_a = rforkpool.finish_parallel_batch(inf_a)
        assert res_a.total_done == 0

        # Worker raising an exception reports worker_errors
        if rforkpool.HAVE_FORK:
            class _FailRunner(rforkpool.ChunkRunner):
                def run_chunk(self, start, end, sink):
                    raise RuntimeError("boom")

            inf_f = rforkpool.start_parallel_batch(
                4, 2, _FailRunner(), parent_participates=False,
            )
            res_f = rforkpool.finish_parallel_batch(inf_f)
            assert res_f.worker_errors is not None and len(res_f.worker_errors) >= 1

        # Malformed child payload decoding
        sink = rforkpool.WorkerSink(False, 5)
        _, err_hdr = rforkpool._merge_child_payload("ab", sink, 5)
        assert "truncated" in err_hdr
        _, err_rec = rforkpool._merge_child_payload(rraw.pack_u32_le(1) + "E123", sink, 5)
        assert "truncated" in err_rec
        bad_len = rraw.pack_u32_le(1) + "O" + rraw.pack_u32_le(0) + rraw.pack_u32_le(99) + "hi"
        _, err_len = rforkpool._merge_child_payload(bad_len, sink, 5)
        assert "malformed" in err_len
        bad_idx = rraw.pack_u32_le(1) + "O" + rraw.pack_u32_le(9) + rraw.pack_u32_le(1) + "x"
        _, err_idx = rforkpool._merge_child_payload(bad_idx, sink, 5)
        assert "malformed" in err_idx
        bad_tag = rraw.pack_u32_le(1) + "Z" + rraw.pack_u32_le(0) + rraw.pack_u32_le(1) + "x"
        _, err_tag = rforkpool._merge_child_payload(bad_tag, sink, 5)
        assert "unknown" in err_tag

    def test_rposix_file_popen_wait_status_and_probe(self, tmpdir, monkeypatch):
        p = str(tmpdir.join("atomic.bin"))
        rposix.write_file_atomic(p, "hello\x00world")
        assert rposix.read_file_bytes(p) == "hello\x00world"
        assert rposix.write_file_atomic_quiet(p, "updated") is True
        assert rposix.read_file_bytes(p) == "updated"
        assert rposix.read_file_bytes(str(tmpdir)) is None
        assert rposix.read_file_bytes(str(tmpdir.join("missing"))) is None

        # Failure during write_file_atomic cleans up sibling .tmp.<pid>
        fail_path = str(tmpdir.join("fail.bin"))
        tmp_path = "%s.tmp.%d" % (fail_path, os.getpid())

        def _fail_write(fd, data):
            raise OSError(errno.ENOSPC, "no space")

        monkeypatch.setattr(rposix, "write_all", _fail_write)
        with pytest.raises(OSError):
            rposix.write_file_atomic(fail_path, "abc")
        assert not os.path.exists(tmp_path)
        assert not os.path.exists(fail_path)
        monkeypatch.undo()

        assert rposix.popen_first_line("echo rlib_ok", quiet_stderr=True) == "rlib_ok"
        assert rposix.popen_first_line("false", quiet_stderr=True) is None

        if rposix.HAVE_FORK:
            assert rposix.describe_wait_status(0) is None
            assert "exited with code 3" in rposix.describe_wait_status(3 << 8)
            assert "killed by signal 9" in rposix.describe_wait_status(9)

        from rpython.rlib import streamio
        s = streamio.open_file_as_stream(p, "r", 0)
        try:
            s.read(2)
            start_pos, total_end, rem = rposix.probe_seekable_stream(s)
            assert (start_pos, total_end, rem) == (2, 7, 5)
            assert s.tell() == 2
        finally:
            s.close()

    def test_rcli_parsers_and_input_stream(self, tmpdir):
        assert rcli.parse_int("42", label="--n", min_value=1) == 42
        with pytest.raises(rcli.UsageError):
            rcli.parse_int("0", label="--n", min_value=1)
        assert rcli.parse_seconds("250ms") == 0.25
        assert rcli.parse_seconds("2m") == 120.0
        assert rcli.parse_bytes("4KB") == 4096
        assert rcli.parse_bytes("2M") == 2 * 1024 * 1024
        with pytest.raises(rcli.UsageError):
            rcli.parse_bytes("99999999999999999G")
        assert rcli.parse_jobs("auto") == rposix.cpu_count()
        assert rcli.parse_jobs_spec("3") == (3, False)

        # resolve_width
        class _FakeStream(object):
            def __init__(self, tty, fd=-1):
                self._tty = tty
                self._fd = fd

            def isatty(self):
                return self._tty

            def fileno(self):
                return self._fd

        assert rcli.resolve_width("80", _FakeStream(False), 120) == 80
        assert rcli.resolve_width(None, _FakeStream(False), 120) == 120
        with pytest.raises(rcli.UsageError):
            rcli.resolve_width("", _FakeStream(False), 120)

        p = str(tmpdir.join("in.txt"))
        with open(p, "wb") as f:
            f.write("stream payload")
        assert rcli.read_input_stream(p, BytesIO()) == "stream payload"
        with pytest.raises(rcli.UsageError):
            rcli.open_input_stream(str(tmpdir.join("nope.txt")), BytesIO())

        # "-" reads from stdin fd
        rfd, wfd = os.pipe()
        try:
            rposix.write_all(wfd, "from-stdin")
            rposix.close_quiet(wfd)
            wfd = -1
            assert rcli.read_input_stream("-", _FakeStream(False, rfd)) == "from-stdin"
        finally:
            rposix.close_quiet(rfd)
            rposix.close_quiet(wfd)


# ---- rrepl & rlineedit stateful Completer ---------------------------------

class TestRReplAndCompleter(object):
    def test_rlineedit_stateful_completer(self):
        class _PrefixCompleter(rlineedit.Completer):
            def __init__(self, items):
                self.items = items

            def complete(self, prefix):
                return [x for x in self.items if x.startswith(prefix)]

        editor = rlineedit.try_open()
        if editor is not None:
            comp = _PrefixCompleter(["alpha", "beta", "apricot"])
            editor.enable_completer(comp)
            assert rlineedit._completion.completer is comp
            # Drive the C completion generator directly for state 0, 1, 2
            with rffi.scoped_str2charp("a") as ll_pref:
                got = []
                state = 0
                while True:
                    res = rlineedit._completion_generator(
                        ll_pref, rffi.cast(rffi.INT, state),
                    )
                    if not res:
                        break
                    got.append(rffi.charp2str(res))
                    rlineedit.c_free(rffi.cast(rffi.VOIDP, res))
                    state += 1
            assert got == ["alpha", "apricot"]
            assert rlineedit._completion.matches == []
            editor.close()
            assert rlineedit._completion.completer is None

    def test_rrepl_commands_dispatch_and_interact(self):
        repl = rrepl.REPL(prompt=">> ")
        log = []

        @repl.command(["echo", "e"], nargs=1, help="Echo argument.")
        def echo_cmd(ctx, args, stdin, stdoutw, stderrw):
            ctx.append(args[0])
            stdoutw.write_plain("ECHO:" + args[0] + "\n")

        @repl.command(["opt"], nargs=rrepl.OPTIONAL, help="Optional arg.")
        def opt_cmd(ctx, args, stdin, stdoutw, stderrw):
            stdoutw.write_plain("OPT:%d\n" % len(args))

        @repl.command(["bye"], nargs=0, help="Quit with code 7.")
        def bye_cmd(ctx, args, stdin, stdoutw, stderrw):
            raise rrepl.Quit(7)

        with pytest.raises(AssertionError):
            repl.command(["bad"], nargs=2, help="Too many args.")

        out = rtokens.BufferTokenWriter()
        err = rtokens.BufferTokenWriter()
        assert repl.dispatch(log, "echo hello", BytesIO(), out, err) == 0
        assert out.getvalue() == "ECHO:hello\n"
        assert log == ["hello"]

        assert repl.dispatch(log, "echo", BytesIO(), out, err) == 0
        assert "echo takes 1 arguments, got 0." in err.getvalue()

        assert repl.dispatch(log, "unknown", BytesIO(), out, err) == 1
        assert "Unknown command: unknown" in err.getvalue()

        # help prints sorted primary commands
        hout = rtokens.BufferTokenWriter()
        assert repl.dispatch(log, "help", BytesIO(), hout, err) == 0
        hkeys = [line.split(":", 1)[0] for line in hout.getvalue().splitlines()]
        assert hkeys == sorted(hkeys)

        assert sorted(repl.matching_commands("e")) == ["e", "echo", "exit"]

        # Interactive pipe loop (stdin.isatty() is False)
        class _PipeStream(BytesIO):
            def isatty(self):
                return False

        pin = _PipeStream("opt\nopt x\n\nquit\n")
        pout = _PipeStream()
        perr = _PipeStream()
        assert repl.interact(log, color="no", stdio=(pin, pout, perr)) == 0
        assert "OPT:0\n" in pout.getvalue()
        assert pout.getvalue().count("OPT:1\n") == 2  # repeated on blank line

        # Quit exit_code propagates from interact(), and default_command=None skips blanks
        repl2 = rrepl.REPL(prompt="> ", default_command=None)

        @repl2.command(["q7"], help="Exit 7.")
        def _q7(ctx, args, stdin, stdoutw, stderrw):
            raise rrepl.Quit(7)

        assert repl2.interact(
            None, color="no",
            stdio=(_PipeStream("\n\nq7\n"), _PipeStream(), _PipeStream()),
        ) == 7
        assert repl2.interact(
            None, color="no",
            stdio=(_PipeStream(""), _PipeStream(), _PipeStream()),
        ) == 0


# ---- rswar & rbufio -------------------------------------------------------

class TestRSwarAndRBufio(object):
    def test_rswar_on_str_and_raw_buf(self):
        from rpython.rlib.rarithmetic import r_uint

        assert rswar.pack_word("A") == r_uint(0x41)
        assert rswar.pack_word("ABCD") == r_uint(0x44434241)
        if rswar.USE_FAST_WORDS:
            assert rswar.pack_word("12345678") == r_uint(0x3837363534333231)
        with pytest.raises(AssertionError):
            rswar.pack_word("")
        with pytest.raises(AssertionError):
            rswar.pack_word("123456789")

        sample = '12345,9876543210,"plain"\r\nnext\n'
        raw = rraw.alloc_raw_buf(len(sample))
        try:
            rraw.copy_str_to_raw_buf(raw, 0, sample)
            for buf in (sample, raw):
                n = len(sample)
                assert rswar.find_nl(buf, 0, n) == sample.index('\n') + 1
                assert rswar.rfind_nl(buf, 0, n) == n - 1
                v1, p1 = rswar.read_uint(buf, 0, n)
                assert v1 == 12345 and p1 == 5
                assert rswar.skip_uint(buf, 0, n) == 5
                v2, p2 = rswar.read_uint(buf, 6, n)
                assert v2 == 9876543210 and p2 == 16
                if rswar.USE_FAST_WORDS:
                    v3, p3 = rswar.read_uint_u64(buf, 6)
                    assert v3 == 9876543210 and p3 == 16
                assert rswar.scan_plain_str(buf, 18, n) == 23
                assert rswar.at_eol_pos(buf, 24, n) == 26
                assert rswar.at_eol_pos(buf, n, n) == n
        finally:
            rraw.free_raw_buf(raw)

        # Edge cases: 0, 11+ digits, overflow, non-digit, escapes/control/non-ASCII, bare \r
        assert rswar.read_uint("0 ", 0, 2) == (0, 1)
        assert rswar.read_uint("12345678901x", 0, 12) == (12345678901, 11)
        assert rswar.read_uint("999999999999999999999999", 0, 24) == (-1, 0)
        assert rswar.read_uint("abc", 0, 3) == (-1, 0)
        assert rswar.skip_uint("abc", 0, 3) == -1
        assert rswar.scan_plain_str('a\\b"', 0, 4) == -1
        assert rswar.scan_plain_str('a\x01"', 0, 3) == -1
        assert rswar.scan_plain_str('a\x80"', 0, 3) == -1
        assert rswar.scan_plain_str('unterminated', 0, 12) == -1
        assert rswar.at_eol_pos("\rx", 0, 2) == -1
        assert rswar.at_eol_pos("x", 0, 1) == -1

    def test_rbufio_reader_splits_and_range_reader(self, tmpdir):
        import struct

        from rpython.rlib import streamio
        from rpython.rlib.rarithmetic import r_uint, r_ulonglong

        # 1. BufferedFdReader binary primitives + skip + take_buffered guards
        bin_path = str(tmpdir.join("data.bin"))
        with open(bin_path, "wb") as f:
            f.write(
                struct.pack("<BHIQ", 0x7F, 0x1234, 0x89ABCDEF, 0x0102030405060708)
                + "hello\x00"
                + ("X" * 200)
                + "END"
            )
        fd = os.open(bin_path, os.O_RDONLY)
        try:
            with rbufio.BufferedFdReader(fd, cap=64) as fr:
                assert fr.read_u8() == 0x7F
                saved_pos = fr.pos
                _, p0, c0 = fr.take_buffered(-5)
                assert c0 == 0 and p0 == saved_pos and fr.pos == saved_pos
                _, p0, c0 = fr.take_buffered(0)
                assert c0 == 0 and fr.pos == saved_pos
                assert fr.read_u16_le() == 0x1234
                assert fr.read_u32_le() == r_uint(0x89ABCDEF)
                assert fr.read_u64_le() == r_ulonglong(0x0102030405060708)
                assert fr.read_cstr_or_eof() == "hello"
                with pytest.raises(rbufio.StreamError):
                    fr.read_bytes(-1)
                with pytest.raises(rbufio.StreamError):
                    fr.skip(-1)
                fr.skip(200)
                assert fr.read_bytes(3) == "END"
                assert fr.read_u8_or_eof() == -1
                assert fr.read_cstr_or_eof() is None
                with pytest.raises(rbufio.StreamError):
                    fr.read_u8()
            assert fr.pos == 0 and fr.end == 0
            fr.free()  # double-free safe
        finally:
            os.close(fd)

        # Non-seekable pipe skip + EOF & unterminated cstr
        rfd, wfd = os.pipe()
        try:
            rposix.write_all(wfd, "0123456789abc")
            rposix.close_quiet(wfd)
            wfd = -1
            with rbufio.BufferedFdReader(rfd, cap=64) as pr:
                pr.skip(10)
                assert pr.read_bytes(3) == "abc"
                with pytest.raises(rbufio.StreamError):
                    pr.skip(1)
        finally:
            rposix.close_quiet(rfd)
            rposix.close_quiet(wfd)

        rfd2, wfd2 = os.pipe()
        try:
            rposix.write_all(wfd2, "no_nul")
            rposix.close_quiet(wfd2)
            wfd2 = -1
            with rbufio.BufferedFdReader(rfd2, cap=64) as pr2, pytest.raises(rbufio.StreamError):
                pr2.read_cstr_or_eof()
        finally:
            rposix.close_quiet(rfd2)
            rposix.close_quiet(wfd2)

        # disk_file_fd on unbuffered vs buffered streamio
        s_unbuf = streamio.open_file_as_stream(bin_path, "rb", 0)
        s_buf = streamio.open_file_as_stream(bin_path, "rb", 4096)
        try:
            assert rbufio.disk_file_fd(s_unbuf) >= 0
            assert rbufio.disk_file_fd(s_buf) == -1
        finally:
            s_unbuf.close()
            s_buf.close()

        # 2. find_line_splits + make_raw_fd_range_reader + slice_raw_line (LF + CRLF)
        txt_path = str(tmpdir.join("lines.txt"))
        expected = ["line-%03d" % i for i in range(40)]
        with open(txt_path, "wb") as f:
            f.write("\r\n".join(expected))  # CRLF + last line without newline
        size = os.path.getsize(txt_path)
        fd = os.open(txt_path, os.O_RDONLY)
        try:
            starts, ends = rbufio.find_line_splits(fd, 0, size, 4)
            assert starts[0] == 0 and ends[-1] == size
            got = []

            def on_lines(buf, last_nl, state):
                limit = last_nl + 1
                pos = 0
                while pos <= last_nl:
                    line, pos = rbufio.slice_raw_line(buf, pos, limit)
                    state.append(line)
                return pos

            def on_eof(buf, rem, state):
                line, _ = rbufio.slice_raw_line(buf, 0, rem)
                state.append(line)

            reader = rbufio.make_raw_fd_range_reader(on_lines, on_eof, buf_cap=32)
            for s, e in zip(starts, ends):
                reader(fd, s, e, got)
            assert got == expected

            # Early stop when on_lines returns -1
            seen = []

            def stop_early(buf, last_nl, state):
                state.append(1)
                return -1

            early_reader = rbufio.make_raw_fd_range_reader(stop_early, on_eof, buf_cap=64)
            early_reader(fd, 0, size, seen)
            assert seen == [1]

            # OverflowError on single line exceeding max_cap
            long_path = str(tmpdir.join("long.txt"))
            with open(long_path, "wb") as lf:
                lf.write("x" * 200 + "\n")
            lfd = os.open(long_path, os.O_RDONLY)
            try:
                ovf_reader = rbufio.make_raw_fd_range_reader(
                    on_lines, on_eof, buf_cap=64, max_cap=128,
                )
                with pytest.raises(OverflowError):
                    ovf_reader(lfd, 0, 201, [])
            finally:
                os.close(lfd)
        finally:
            os.close(fd)


# ---- rjson extensions -----------------------------------------------------

class TestRJsonExtensions(object):
    def test_key_span_or_str_and_object_validation(self):
        c = Cursor(r'{"plain":1,"esc\n":2}')
        c.expect('{')
        ks, ke, dec = c.read_key_span_or_str()
        assert ks >= 0 and c.key_eq(ks, ke, dec, "plain")
        assert c.read_int() == 1
        c.expect(',')
        ks2, ke2, dec2 = c.read_key_span_or_str()
        assert ks2 == -1 and c.key_eq(ks2, ke2, dec2, "esc\n")
        assert c.read_int() == 2

        empty = loads("{}").as_obj()
        with pytest.raises(JSONError):
            empty.require_nonempty("obj")
        obj = loads('{"a":1,"b":2}').as_obj()
        obj.check_keys({"a": None, "b": None}, "pair")
        with pytest.raises(JSONError):
            obj.check_keys({"a": None}, "pair")


# ---- rhex, rbigint, rarithmetic, ratomic, rdynload ------------------------

class TestRHexRBigintRArithmeticRAtomicRDynload(object):
    def test_rhex(self):
        assert rhex.hexlify("") == ""
        assert rhex.hexlify("\x00\xab\xff") == "00abff"
        assert rhex.unhexlify("00ABff") == "\x00\xab\xff"
        assert rhex.unhexlify("00abff", lowercase_only=True) == "\x00\xab\xff"
        assert rhex.hex_u32(0x005F4737) == "005f4737"
        with pytest.raises(ValueError):
            rhex.unhexlify("abc")
        with pytest.raises(ValueError):
            rhex.unhexlify("AB", lowercase_only=True)
        with pytest.raises(ValueError):
            rhex.unhexlify("zz")

    def test_rbigint_limbs_to_bigint(self):
        from rpython.rlib.rarithmetic import r_ulonglong

        assert rbigint.limbs_to_bigint([], 0, 0).str() == "0"
        limbs = [r_ulonglong(0xFFFFFFFFFFFFFFFF), r_ulonglong(1), r_ulonglong(3)]
        expected = ((1 << 64) - 1) + (1 << 64) + (3 << 128)
        assert rbigint.limbs_to_bigint(limbs, 0, 3).str() == str(expected)
        assert rbigint.limbs_to_bigint(limbs, 1, 3).str() == str(1 + (3 << 64))

        # Raw C array specialization
        raw = lltype.malloc(rffi.ULONGLONGP.TO, 3, flavor='raw')
        try:
            for i in range(3):
                raw[i] = limbs[i]
            assert rbigint.limbs_to_bigint(raw, 0, 3).str() == str(expected)
        finally:
            lltype.free(raw, flavor='raw')

    def test_rarithmetic(self):
        assert rarithmetic.gcd(48, 18) == 6
        assert rarithmetic.gcd(0, 7) == 7
        assert rarithmetic.pow_nonneg_ovf(2, 10) == 1024
        assert rarithmetic.pow_nonneg_ovf(5, 0) == 1
        assert rarithmetic.pow_nonneg_ovf(0, 5) == 0
        assert rarithmetic.pow_nonneg_ovf(2, 100) == -1

    def test_ratomic(self):
        iarr = lltype.malloc(rffi.CArray(rffi.INT), 1, flavor='raw')
        parr = lltype.malloc(rffi.CArray(rffi.VOIDP), 1, flavor='raw')
        try:
            iarr[0] = rffi.cast(rffi.INT, -5)
            assert ratomic.atomic_load_i32_relaxed(iarr) == -5
            prev = ratomic.atomic_fetch_sub_i32_relaxed(iarr, 1)
            assert prev == -5
            assert ratomic.atomic_load_i32_relaxed(iarr) == -6

            sentinel = rffi.cast(rffi.VOIDP, iarr)
            parr[0] = sentinel
            assert ratomic.atomic_load_ptr_acquire(parr) == sentinel
        finally:
            lltype.free(iarr, flavor='raw')
            lltype.free(parr, flavor='raw')

    def test_rdynload_helpers_and_rollback(self, monkeypatch):
        from rpython.rlib.rdynload import DLOpenError

        # Verify transactional rollback closes previously opened handles in reverse
        opened = []
        closed = []

        def _fake_dlopen(path, mode):
            if path == "fail":
                raise DLOpenError("boom")
            h = "handle:" + path
            opened.append(h)
            return h

        def _fake_dlclose(handle):
            closed.append(handle)

        monkeypatch.setattr(rdynload, "dlopen", _fake_dlopen)
        monkeypatch.setattr(rdynload, "dlclose", _fake_dlclose)
        with pytest.raises(DLOpenError):
            rdynload.dlopen_all(["a", "b", "fail", "c"])
        assert opened == ["handle:a", "handle:b"]
        assert closed == ["handle:b", "handle:a"]

        # Verify dlclose_all reverse order on success
        del opened[:]
        del closed[:]
        handles = rdynload.dlopen_all(["x", "y"])
        rdynload.dlclose_all(handles)
        assert closed == ["handle:y", "handle:x"]
        monkeypatch.undo()

        # Verify has_symbol / dlsym_as / dlsym_slot / dlsym_global against real lib
        lib = rzstd.get_lib()
        assert rdynload.has_symbol(lib.handle, "ZSTD_versionNumber") is True
        assert rdynload.has_symbol(lib.handle, "ZSTD_definitely_not_a_symbol") is False
        ver_fn = rdynload.dlsym_as(
            lib.handle,
            lltype.Ptr(lltype.FuncType([], rffi.UINT)),
            "ZSTD_versionNumber",
        )
        assert rffi.cast(lltype.Signed, ver_fn()) > 0

        slot_arr = lltype.malloc(rffi.CArray(rffi.INT), 1, flavor='raw')
        try:
            slot_arr[0] = rffi.cast(rffi.INT, 12345)
            monkeypatch.setattr(
                rdynload, "dlsym",
                lambda h, name: rffi.cast(rffi.VOIDP, slot_arr),
            )
            slot = rdynload.dlsym_slot(lib.handle, rffi.INT, "fake_global")
            assert rffi.cast(lltype.Signed, slot[0]) == 12345
            assert rffi.cast(
                lltype.Signed,
                rdynload.dlsym_global(lib.handle, rffi.INT, "fake_global"),
            ) == 12345
        finally:
            monkeypatch.undo()
            lltype.free(slot_arr, flavor='raw')


# ---- rraw extensions, rrawvec, and rrawmap extensions ---------------------

class TestRRawRRawVecAndRRawMapExtensions(object):
    def test_rraw_2bit_slice_copy_grow_and_trim_mmap(self):
        arr = rraw.alloc_u8(4)
        try:
            for i in range(16):
                rraw.set_2bit(arr, i, i & 3)
            for i in range(16):
                assert rraw.get_2bit(arr, i) == (i & 3)
            # Values > 3 are masked so adjacent 2-bit slots are never clobbered
            rraw.set_2bit(arr, 1, 7)
            assert rraw.get_2bit(arr, 1) == 3
            assert rraw.get_2bit(arr, 2) == 2
        finally:
            rraw.free_u8(arr)

        dst = rraw.alloc_raw_buf(16)
        src = rraw.alloc_raw_buf(8)
        try:
            rraw.copy_slice_to_raw_buf(dst, 2, "xxHELLOyy", 2, 5)
            assert rraw.slice_buf(dst, 2, 7) == "HELLO"
            rraw.copy_str_to_raw_buf(src, 0, "abcdefgh")
            rraw.copy_slice_to_raw_buf(dst, 7, src, 3, 4)
            assert rraw.slice_buf(dst, 2, 11) == "HELLOdefg"
        finally:
            rraw.free_raw_buf(dst)
            rraw.free_raw_buf(src)

        u = rraw.alloc_u32_uninit(4)
        try:
            u[0] = rraw.u32(11)
            u[1] = rraw.u32(22)
            # need <= cap is a safe no-op
            u_same, cap_same = rraw.grow_u32_to(u, 2, 4, 4)
            assert u_same == u and cap_same == 4
            u, cap = rraw.grow_u32_to(u, 2, 4, 20)
            assert cap == 32
            assert rraw.s32(u[0]) == 11 and rraw.s32(u[1]) == 22
            with pytest.raises(MemoryError):
                rraw.grow_u32_to(u, 2, cap, (sys.maxint >> 1) + 10)
        finally:
            rraw.free_u32(u)

        # trim_mmap_raw: valid tail trim + safety guards (keep_elems <= 0, overflow)
        if rposix.HAVE_MMAP_SHARED:
            m_arr, m_bytes = rraw.alloc_u32_mmap(131072, min_mmap_bytes=262144)
            assert m_bytes == 131072 * 4
            try:
                m_arr[0] = rraw.u32(99)
                m_arr[65535] = rraw.u32(77)
                # Guard: keep_elems == 0, < 0, >= cap, overflow must NOT unmap
                assert rraw.trim_mmap_raw(m_arr, 0, m_bytes) == m_bytes
                assert rraw.trim_mmap_raw(m_arr, -1, m_bytes) == m_bytes
                assert rraw.trim_mmap_raw(m_arr, 131072, m_bytes) == m_bytes
                assert rraw.trim_mmap_raw(m_arr, sys.maxint, m_bytes) == m_bytes
                # Valid page-aligned trim from 512 KiB -> 256 KiB
                m_bytes = rraw.trim_mmap_raw(m_arr, 65536, m_bytes)
                assert m_bytes == 65536 * 4
                assert rraw.s32(m_arr[0]) == 99 and rraw.s32(m_arr[65535]) == 77
            finally:
                rraw.free_u32_mmap(m_arr, m_bytes)

        packed = rraw.pack_u64_le(0x0102030405060708)
        assert int(rraw.unpack_u32_le_uint(packed, 0)) == 0x05060708
        assert int(rraw.unpack_u64_le_u64(packed, 0)) == 0x0102030405060708

    def test_rrawvec_containers(self):
        with rrawvec.SatU8Table(64) as t1, rrawvec.SatU8Table(64) as t2:
            for _ in range(300):
                t1.bump(5)
            assert t1.get(5) == rrawvec.U8_SAT
            # Grow past initial cap
            t1.bump(200)
            assert t1.get(200) == 1
            t2.bump(5)
            t2.bump(10)
            t1.merge_from(t2.data, t2.length)
            assert t1.get(5) == rrawvec.U8_SAT and t1.get(10) == 1
            assert t1 != t2
            with pytest.raises(ValueError):
                t1.bump(-1)
        assert t1.length == 0 and t1.cap == 0 and not t1.data
        t1.free()  # double-free safe

        raw = rraw.alloc_u8(4)
        try:
            fixed = rrawvec.SatU8Table.from_fixed_buffer(raw, 4)
            fixed.bump(3)
            assert fixed.get(3) == 1
            with pytest.raises(rrawvec.BufferOverflowError):
                fixed.bump(4)
            fixed.free()  # no-op on fixed buffer
        finally:
            rraw.free_u8(raw)

        with rrawvec.RawWordStack(16) as st:
            with pytest.raises(AssertionError):
                st.pop()
            for i in range(40):
                st.push(i * 3)
            assert st.top == 40
            for i in range(39, -1, -1):
                assert st.pop() == i * 3
        st.free()  # double-free safe

        with rrawvec.TaggedU32Vec(1024, max_fallback_bytes=4096) as vec:
            assert vec._max_fallback_bytes == 4096
            for i in range(1100):
                vec.push(i & 0xFF, i * 7)
            assert vec.length == 1100
            assert vec.get_kind(1099) == (1099 & 0xFF)
            assert vec.get_val(1099) == 1099 * 7
            with pytest.raises(IndexError):
                vec.get_kind(1100)
            with pytest.raises(AssertionError):
                vec.get_val(1100)
        vec.free()  # double-free safe

    def test_rrawmap_triple_epoch_hash_and_open_index(self):
        assert rrawmap.pack_pair_31(3, 5) == (3 << 31) | 5
        assert rrawmap.pack_sym_pair_31(5, 3) == rrawmap.pack_sym_pair_31(3, 5)
        assert rrawmap.pack_pair_31(1 << 31, 0) == 0
        # Negative inputs rejected by unsigned range checks
        assert rrawmap.pack_pair_31(-1, 5) == 0
        assert rrawmap.pack_sym_pair_31(5, -1) == 0
        assert rrawmap.pack_triple(-1, 2, 3) == 0
        assert rrawmap.pack_triple(1, -2, 3) == 0
        assert rrawmap.pack_triple(1, 2, -3) == 0

        with rrawmap.TripleMap(capacity=4, keep_cap=4, limit=16) as tm:
            k = rrawmap.pack_triple(7, 9, 2)
            assert k != 0
            tm.set_packed(k, 7, 9, 2, 123)
            assert tm.get_packed(k, 7, 9, 2) == 123
            # Wide spill when component exceeds packed bits
            kw = rrawmap.pack_triple(1 << 26, 5, 3)
            assert kw == 0
            tm.set_packed(kw, 1 << 26, 5, 3, 456)
            assert tm.get_packed(kw, 1 << 26, 5, 3) == 456
            assert tm.wide.mask + 1 <= 16
            assert tm.count() == 2
            # Out-of-bounds wide triples are safely skipped (cache semantics)
            tm.set_wide(1 << 26, -1, 3, 999)
            assert tm.get_wide(1 << 26, -1, 3) == 0
            tm.set_wide(1 << 26, 5, 1 << 24, 999)
            assert tm.get_wide(1 << 26, 5, 1 << 24) == 0
            if rraw.IS_64BIT:
                tm.set_wide(1 << 26, 1 << 39, 3, 999)
                assert tm.get_wide(1 << 26, 1 << 39, 3) == 0
            tm.clear()
            assert tm.count() == 0

        tbl = rraw.alloc_words(16)
        try:
            k1 = (1 << 32) | 10
            k2 = (2 << 32) | 20
            k3 = (2 << 32) | 30
            k4 = (2 << 32) | 40
            rrawmap.epoch_cache2_put(tbl, 0, k1, 1, 100)
            rrawmap.epoch_cache2_put(tbl, 0, k2, 1, 200)
            assert rrawmap.epoch_cache2_get(tbl, 0, k1) == 100
            assert rrawmap.epoch_cache2_get(tbl, 0, k2) == 200
            # Updating k2 in slot 1 while slot 0 (k1) is stale must update slot 1
            # in place (never duplicating k2 into slot 0)
            rrawmap.epoch_cache2_put(tbl, 0, k2, 2, 250)
            assert rrawmap.epoch_cache2_get(tbl, 0, k2) == 250
            assert tbl[0] == k1 and tbl[2] == k2 and tbl[3] == 250
            # Inserting k3 overwrites stale k1 in slot 0
            rrawmap.epoch_cache2_put(tbl, 0, k3, 2, 300)
            assert rrawmap.epoch_cache2_get(tbl, 0, k3) == 300
            assert rrawmap.epoch_cache2_get(tbl, 0, k2) == 250
            # Inserting k4 with both slots live evicts slot 1 (k2) and shifts k3 -> slot 1
            rrawmap.epoch_cache2_put(tbl, 0, k4, 2, 400)
            assert rrawmap.epoch_cache2_get(tbl, 0, k4) == 400
            assert rrawmap.epoch_cache2_get(tbl, 0, k3) == 300
            assert rrawmap.epoch_cache2_get(tbl, 0, k2) == 0
        finally:
            rraw.free_words(tbl)

        u = rraw.alloc_u32_uninit(5)
        try:
            for i in range(5):
                u[i] = rraw.u32(i + 1)
            h2 = rrawmap.hash_u32_slice(7, u, 0, 2)
            h3 = rrawmap.hash_u32_slice(7, u, 0, 3)
            h5 = rrawmap.hash_u32_slice(7, u, 0, 5)
            assert len({h2, h3, h5}) == 3
            assert rrawmap.mix_3ints(1, 2, 3) != rrawmap.mix_3ints(1, 2, 4)
            assert rrawmap.mix_int_fast(42) != 0
        finally:
            rraw.free_u32(u)

        ot = rrawmap.OpenIndexTable(4)
        pairs = [((idx * 2654435761) & 0x7FFFFFFF, idx) for idx in range(20)]
        pairs.append((0x7FFFFFFF, 20))
        for h, idx in pairs:
            ot.insert_index(h, idx)
        assert ot.mask + 1 >= 64
        # Verify every inserted entry is discoverable by probing after resizes
        for h, idx in pairs:
            slot = (h ^ (h >> 15)) & ot.mask
            expected = (h << 32) | (idx + 1)
            found = False
            while ot.indexes[slot] != 0:
                if ot.indexes[slot] == expected:
                    found = True
                    break
                slot = (slot + 1) & ot.mask
            assert found
