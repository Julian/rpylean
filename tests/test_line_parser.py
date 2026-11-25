"""
Tests for the direct byte-level NDJSON line parser.
"""

import pytest

from rpylean._line_parser import LineCursor
from rpylean.exceptions import MalformedLine


def test_read_int_simple():
    c = LineCursor("123")
    assert c.read_int() == 123
    assert c.pos == 3


def test_read_int_zero():
    c = LineCursor("0")
    assert c.read_int() == 0
    assert c.pos == 1


def test_read_int_negative():
    c = LineCursor("-42")
    assert c.read_int() == -42
    assert c.pos == 3


def test_read_int_then_more():
    c = LineCursor("123,456")
    assert c.read_int() == 123
    assert c.line[c.pos] == ","


def test_read_int_skips_whitespace():
    c = LineCursor("  42")
    assert c.read_int() == 42


def test_read_int_no_digits():
    c = LineCursor("abc")
    with pytest.raises(MalformedLine):
        c.read_int()


def test_read_string_simple():
    c = LineCursor('"hello"')
    assert c.read_string() == "hello"
    assert c.pos == 7


def test_read_string_empty():
    c = LineCursor('""')
    assert c.read_string() == ""
    assert c.pos == 2


def test_read_string_with_unescaped_unicode_bytes():
    s = '"\xce\xb1"'  # alpha as raw UTF-8
    c = LineCursor(s)
    assert c.read_string() == "\xce\xb1"


def test_read_string_with_escapes():
    c = LineCursor(r'"a\nb\tc\"d\\e"')
    assert c.read_string() == "a\nb\tc\"d\\e"


def test_read_string_with_unicode_escape():
    c = LineCursor(r'"é"')  # é
    assert c.read_string() == "\xc3\xa9"


def test_read_string_with_surrogate_pair():
    c = LineCursor(r'"\uD83D\uDE00"')  # 😀 (U+1F600)
    assert c.read_string() == "\xf0\x9f\x98\x80"


def test_read_string_with_bad_unicode_escape():
    c = LineCursor(r'"\uZZZZ"')
    with pytest.raises(MalformedLine):
        c.read_string()


def test_read_string_unterminated():
    c = LineCursor('"oops')
    with pytest.raises(MalformedLine):
        c.read_string()


def test_read_key():
    c = LineCursor('"name":')
    assert c.read_key() == "name"
    assert c.pos == 7


def test_read_key_with_whitespace():
    c = LineCursor('  "name"  :  ')
    assert c.read_key() == "name"


def test_expect_key_matches():
    c = LineCursor('"name":')
    c.expect_key("name")


def test_expect_key_matches_with_whitespace():
    c = LineCursor('  "name"  :  ')
    c.expect_key("name")


def test_expect_key_mismatch():
    c = LineCursor('"other":')
    with pytest.raises(MalformedLine):
        c.expect_key("name")


def test_read_int_array_empty():
    c = LineCursor("[]")
    assert c.read_int_array() == []


def test_read_int_array_single():
    c = LineCursor("[42]")
    assert c.read_int_array() == [42]


def test_read_int_array_multiple():
    c = LineCursor("[1,2,3,4,5]")
    assert c.read_int_array() == [1, 2, 3, 4, 5]


def test_read_int_array_with_whitespace():
    c = LineCursor("[ 1 , 2 , 3 ]")
    assert c.read_int_array() == [1, 2, 3]


def test_expect_consumes():
    c = LineCursor("{abc}")
    c.expect("{")
    assert c.pos == 1


def test_expect_mismatch():
    c = LineCursor("{abc}")
    with pytest.raises(MalformedLine):
        c.expect("[")


def test_maybe_present():
    c = LineCursor("[]")
    c.expect("[")
    assert c.maybe("]") is True
    assert c.pos == 2


def test_maybe_absent():
    c = LineCursor("[1]")
    c.expect("[")
    assert c.maybe("]") is False
    assert c.pos == 1


def test_read_bool_true():
    c = LineCursor("true")
    assert c.read_bool() is True
    assert c.pos == 4


def test_read_bool_false():
    c = LineCursor("false")
    assert c.read_bool() is False
    assert c.pos == 5


def test_read_bool_with_whitespace():
    c = LineCursor("  true ")
    assert c.read_bool() is True
    assert c.pos == 6


def test_read_bool_neither():
    c = LineCursor("null")
    with pytest.raises(MalformedLine):
        c.read_bool()


def test_skip_number_variants():
    for raw in ("0", "-42", "3.14", "-0.5e+10", "1E-3"):
        c = LineCursor(" " + raw + ",")
        c.skip_number()
        assert c.line[c.pos] == ","


def test_skip_number_malformed():
    for raw in ("", "-", "1.", "1e", "1e+", "abc"):
        c = LineCursor(raw)
        with pytest.raises(MalformedLine):
            c.skip_number()


def test_read_string_bad_unicode_escape_and_desync():
    # Negative hex sign in \u-001 used to crash RPython's unicode helper
    for raw in (r'"\u-001"', r'"\u+001"', r'"\u00 1"', r'"\u12"', r'"\u12"'):
        c = LineCursor(raw)
        with pytest.raises(MalformedLine):
            c.read_string()

    # skip_string must not jump past closing quote on truncated \u escape
    c = LineCursor(r'"\u12","after"')
    c.skip_string()
    assert c.line[c.pos] == ","
    c.expect(",")
    assert c.read_string() == "after"


def test_read_int_and_uint_overflow():
    import sys

    c = LineCursor(str(sys.maxint))
    assert c.read_int() == sys.maxint

    c = LineCursor(str(-sys.maxint - 1))
    assert c.read_int() == -sys.maxint - 1

    # 2^64 and maxint + 1 must raise MalformedLine, never wrap
    for raw in (str(sys.maxint + 1), "18446744073709551616", str(-sys.maxint - 2)):
        c = LineCursor(raw)
        with pytest.raises(MalformedLine):
            c.read_int()

    c = LineCursor("-1")
    with pytest.raises(MalformedLine):
        c.read_uint()

    c = LineCursor("18446744073709551616")
    with pytest.raises(MalformedLine):
        c.read_uint()


def test_read_nat_bigint():
    c = LineCursor("42")
    small, big = c.read_nat_bigint()
    assert small == 42 and big is None

    c = LineCursor("123456789012345678901234567890")
    small, big = c.read_nat_bigint()
    assert small == -1 and big.str() == "123456789012345678901234567890"

    c = LineCursor("-5")
    with pytest.raises(MalformedLine):
        c.read_nat_bigint()
