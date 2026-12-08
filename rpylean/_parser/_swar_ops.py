"""
Word-at-a-time (SWAR) constants and low-level integer/string/EOL/binder/array
parsing primitives for compact lean4export NDJSON streams.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rarithmetic import intmask, r_uint

from rpylean._objects import _decls, _exprs
from rpylean import objects
from rpylean._parser._refcount import (
    _MAX_DIV10,
    _MAX_MOD10,
    _get_name,
    _raise_bad_index,
)
from rpylean._rlib.rraw import (
    IS_64BIT as _IS_64BIT,
    IS_LITTLE_ENDIAN as _IS_LITTLE_ENDIAN,
    ctz64 as _ctz64,
    load_u8 as _load_u8,
    load_u16 as _load_u16,
    load_u32 as _load_u32,
    load_u64 as _load_u64,
)

# ---- SWAR word-at-a-time compact record parsing & prescanning ------------

_USE_FAST_WORDS = _IS_LITTLE_ENDIAN and _IS_64BIT
_STREAM_BUF_CAP = 262144


def _w(s):
    if len(s) > 4 and not _IS_64BIT:
        return r_uint(0)
    val = r_uint(0)
    for i, ch in enumerate(s):
        val |= r_uint(ord(ch)) << (8 * i)
    return val


_w2 = _w4 = _w6 = _w8 = _w


_MASK48 = r_uint(0xffffffffffff) if _IS_64BIT else r_uint(0)
_MASK56 = r_uint(0xffffffffffffff) if _IS_64BIT else r_uint(0)
_U64_NL = r_uint(0x0a0a0a0a0a0a0a0a) if _IS_64BIT else r_uint(0)
_U64_01 = r_uint(0x0101010101010101) if _IS_64BIT else r_uint(0)
_U64_06 = r_uint(0x0606060606060606) if _IS_64BIT else r_uint(0)
_U64_30 = r_uint(0x3030303030303030) if _IS_64BIT else r_uint(0)
_U64_80 = r_uint(0x8080808080808080) if _IS_64BIT else r_uint(0)
_U64_F0 = r_uint(0xf0f0f0f0f0f0f0f0) if _IS_64BIT else r_uint(0)
_U64_00FF = r_uint(0x00ff00ff00ff00ff) if _IS_64BIT else r_uint(0)
_U64_0000FFFF = r_uint(0x0000ffff0000ffff) if _IS_64BIT else r_uint(0)

# Compile-time packed little-endian word literals for canonical compact lines.
_W8_APP_0 = _w8('{"app":{')
_W8_APP_1 = _w8(':{"arg":')
_W6_FN = _w6(',"fn":')
_W2_COLON = _w2('":')
_W7_IE = _w('},"ie":')
_W2_CLOSE_NL = _w2('}\n')
_W3_CLOSE2_NL = _w('}}\n')

_W6_IE = _w6('{"ie":')
_W6_IN = _w6('{"in":')
_W6_IL = _w6('{"il":')

_W8_LAM_0 = _w8(',"lam":{')
_W8_LAM_1 = _w8('"binderI')
_W8_LAM_2 = _w8('rInfo":"')

_W8_FORALL_0 = _w8('{"forall')
_W8_FORALL_1 = _w8('E":{"bin')
_W8_FORALL_2 = _w8('derInfo"')
_W2_COL_Q = _w2(':"')

_W8_BINFO_DEF = _w8('default"')
_W8_BINFO_IMP = _w8('implicit')
_W8_BINFO_INST0 = _w8('instImpl')
_W8_BINFO_INST1 = _w8('mplicit"')
_W8_BINFO_STR0 = _w8('strictIm')

_W8_BODY = _w8(',"body":')
_W8_NAME = _w8(',"name":')
_W8_TYPE = _w8(',"type":')
_W8_VAL0 = _w8(',"value"')

_W8_CONST_0 = _w8('{"const"')
_W8_CONST_1 = _w8(':{"name"')
_W4_US_0 = _w4(',"us')
_W4_US_1 = _w4('s":[')

_W8_IN_STR_0 = _w8(',"str":{')
_W8_IN_STR_1 = _w8(':{"pre":')
_W8_IN_STR_2 = _w8(',"str":"')
_W8_IN_NUM_0 = _w8(',"num":{')
_W4_IN_NUM_1 = _w4('"i":')
_W4_PRE_0 = _w4(',"pr')
_W4_PRE_1 = _w4('re":')
_W2_CLOSE2 = _w2('}}')

_W8_THM_0 = _w8('{"thm":{')
_W8_DEF_0 = _w8('{"def":{')
_W8_OPQ_0 = _w8('{"opaque')
_W4_OPQ_1 = _w4('e":{')
_W4_ALL_0 = _w4('"all')
_W4_ALL_1 = _w4('l":[')
_W8_LPAR_0 = _w8('"levelPa')
_W8_LPAR_1 = _w8('arams":[')
_W8_CLPAR_0 = _w8(',"levelP')
_W8_CLPAR_1 = _w8('Params":')

_W8_HINTS_0 = _w8(',"hints"')
_W8_H_ABBREV = _w8('"abbrev"')
_W8_H_OPAQUE = _w8('"opaque"')
_W8_H_REG_0 = _w8('{"regula')
_W4_H_REG_1 = _w4('ar":')
_W8_SAF_0 = _w8(',"safety')
_W4_SAF_1 = _w4('y":"')
_W4_SAFE = _w4('safe')
_W8_PARTIAL = _w8('partial"')
_W4_UNSA = _w4('unsa')
_W4_AFE_Q = _w4('afe"')

_W8_ISUN_0 = _w8('"isUnsaf')
_W4_ISUN_1 = _w4('fe":')
_W4_ALSE = _w4('alse')
_W4_TRUE = _w4('true')

_W8_BVAR_0 = _w8('{"bvar":')
_W4_BVAR_IE0 = _w4(',"ie')
_W8_SORT = _w8(',"sort":')
_W8_LETE_0 = _w8(',"letE":')
_W8_LETE_1 = _w8('{"body":')
_W8_NDEP_0 = _w8(',"nondep')
_W8_NDEP_F = _w8('":false,')
_W8_NDEP_T = _w8('":true,"')
_W8_PROJ_0 = _w8(',"proj":')
_W8_PROJ_1 = _w8(':{"idx":')
_W8_STRUCT_0 = _w8(',"struct')
_W4_STRUCT_1 = _w4('ct":')
_W8_TNAME_0 = _w8(',"typeNa')
_W4_TNAME_1 = _w4('me":')
_W8_STRV_0 = _w8(',"strVal')
_W8_NATV_0 = _w8(',"natVal')
_W4_VAL_Q = _w4('l":"')

_W8_SUCC = _w8(',"succ":')
_W8_PARAM_0 = _w8(',"param"')
_W8_MAX = _w8(',"max":[')
_W8_IMAX_0 = _w8(',"imax":')


@always_inline
def _rfind_nl(buf, start, end):
    """Return index of the last '\\n' in buf[start:end], or ``-1``."""
    p = end - 1
    while p >= start:
        if _load_u8(buf, p) == 10:
            return p
        p -= 1
    return -1


@always_inline
def _first_msb_byte_idx(mask):
    """Return byte index ``0..7`` of the lowest byte with bit 7 set in ``mask``."""
    return _ctz64(mask) >> 3


def _find_nl(line, p, end):
    """Return the index right after the next '\\n' in line[p:end], or ``end``."""
    if _USE_FAST_WORDS:
        while p + 8 <= end:
            x = _load_u64(line, p) ^ _U64_NL
            m = (x - _U64_01) & (~x) & _U64_80
            if m != r_uint(0):
                return p + _first_msb_byte_idx(m) + 1
            p += 8
    while p < end:
        if _load_u8(line, p) == 10:
            return p + 1
        p += 1
    return end


@dont_inline
def _read_uint_tail_val(line, p, end):
    """Scalar fallback returning the parsed uint (or ``-1``) for the last 7
    bytes of a buffer or >=9-digit integers. Returning a bare scalar keeps
    `_read_uint`'s 2-tuple return 100% unboxed by RPython malloc_removal."""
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
def _read_uint(line, p, end):
    """Parse an unsigned ASCII decimal integer starting at ``p``.

    On 64-bit little-endian targets with >= 8 bytes remaining, uses a
    branchless SWAR 8-byte detector and parallel decimal multiply-add
    conversion (eliminating variable-length loop exit mispredictions).
    """
    if _USE_FAST_WORDS and p + 8 <= end:
        w = _load_u64(line, p)
        a = w ^ _U64_30
        non_digit = (a | (a + _U64_06)) & _U64_F0
        if non_digit != r_uint(0):
            if (non_digit & r_uint(0xF0)) != r_uint(0):
                return -1, p
            k = _first_msb_byte_idx(non_digit)
            a = a << ((8 - k) << 3)
            p += k
            ok = True
        elif p + 8 == end or r_uint(_load_u8(line, p + 8) - 48) > r_uint(9):
            p += 8
            ok = True
        else:
            ok = False
        if ok:
            v = ((a * r_uint(0x0A01)) >> 8) & _U64_00FF
            v = ((v * r_uint(0x00640001)) >> 16) & _U64_0000FFFF
            return intmask((v & r_uint(0xFFFF)) * r_uint(10000) + (v >> 32)), p
    val = _read_uint_tail_val(line, p, end)
    if val < 0:
        return -1, p
    return val, _skip_uint_tail(line, p, end)


@dont_inline
def _skip_uint_tail(line, p, end):
    if p >= end or r_uint(_load_u8(line, p) - 48) > r_uint(9):
        return -1
    p += 1
    while p < end and r_uint(_load_u8(line, p) - 48) <= r_uint(9):
        p += 1
    return p


@always_inline
def _skip_uint(line, p, end):
    """Skip one or more ASCII decimal digits starting at ``p``.
    Returns the new position, or ``-1`` if ``p`` is not a digit."""
    if _USE_FAST_WORDS and p + 8 <= end:
        w = _load_u64(line, p)
        a = w ^ _U64_30
        non_digit = (a | (a + _U64_06)) & _U64_F0
        if non_digit != r_uint(0):
            if (non_digit & r_uint(0xF0)) != r_uint(0):
                return -1
            return p + _first_msb_byte_idx(non_digit)
        p += 8
        while p < end and r_uint(_load_u8(line, p) - 48) <= r_uint(9):
            p += 1
        return p
    return _skip_uint_tail(line, p, end)


@always_inline
def _at_eol_pos(line, p, end):
    if p < end:
        c = _load_u8(line, p)
        if c == 10:
            return p + 1
        if c == 13 and p + 1 < end and _load_u8(line, p + 1) == 10:
            return p + 2
        return -1
    return p


@always_inline
def _match_close2_eol(line, q, end):
    """Match ``}}\\n`` (or ``}}\\r\\n`` / ``}}`` at EOF) starting at ``q``."""
    if q + 4 <= end and (_load_u32(line, q) & r_uint(0xffffff)) == _W3_CLOSE2_NL:
        return q + 3
    if q + 2 <= end and _load_u16(line, q) == _W2_CLOSE2:
        return _at_eol_pos(line, q + 2, end)
    return -1


@always_inline
def _match_binfo_at(line, p, end):
    if p + 8 > end:
        return -1, p
    w = _load_u64(line, p)
    if w == _W8_BINFO_DEF:
        return _exprs._BINDER_DEFAULT, p + 8
    if w == _W8_BINFO_IMP:
        if p + 9 <= end and _load_u8(line, p + 8) == 34:
            return _exprs._BINDER_IMPLICIT, p + 9
    elif w == _W8_BINFO_INST0:
        if p + 13 <= end and _load_u64(line, p + 5) == _W8_BINFO_INST1:
            return _exprs._BINDER_INSTANCE, p + 13
    elif w == _W8_BINFO_STR0:
        if p + 15 <= end and _load_u64(line, p + 7) == _W8_BINFO_INST1:
            return _exprs._BINDER_STRICT_IMPLICIT, p + 15
    return -1, p


@always_inline
def _match_close_ie_eol(line, q, end):
    """Match ``},"ie":E}\\n`` starting at ``q``. Returns ``(eidx, next_pos)`` or ``(q, -1)``."""
    if q + 8 <= end and (_load_u64(line, q) & _MASK56) == _W7_IE:
        eidx, q = _read_uint(line, q + 7, end)
        if eidx >= 0:
            if q + 2 <= end and _load_u16(line, q) == _W2_CLOSE_NL:
                return eidx, q + 2
            if q < end and _load_u8(line, q) == 125:
                np = _at_eol_pos(line, q + 1, end)
                if np >= 0:
                    return eidx, np
    # Include dynamic `q` so RPython doesn't constant-fold the failure tuple
    # (merging a static constant tuple with a fresh one defeats malloc_removal).
    return q, -1


@always_inline
def _swar_parse_8(a):
    v = ((a * r_uint(0x0A01)) >> 8) & _U64_00FF
    v = ((v * r_uint(0x00640001)) >> 16) & _U64_0000FFFF
    return intmask((v & r_uint(0xFFFF)) * r_uint(10000) + (v >> 32))


@dont_inline
def _read_uint_swar_u64_9_10(line, p, a, d8):
    """Outlined 9..10-digit tail (`>= 10^8`) for `_read_uint_swar_u64`
    (returns bare packed `(val << 1) | is_10_digit`, or `-1` on >=11 digits)."""
    val = _swar_parse_8(a) * 10 + d8
    d9 = _load_u8(line, p) - 48
    if r_uint(d9) > r_uint(9):
        return val << 1
    val = val * 10 + d9
    if r_uint(_load_u8(line, p + 1) - 48) <= r_uint(9):
        return -1
    return (val << 1) | 1


@always_inline
def _read_uint_swar_u64(line, p):
    """Unchecked 1..10-digit SWAR uint parser for callers guaranteeing
    ``p + 11 <= end`` (inside the ``pos + 64 <= end`` `App` hot loop)."""
    w = _load_u64(line, p)
    a = w ^ _U64_30
    non_digit = (a | (a + _U64_06)) & _U64_F0
    if non_digit != r_uint(0):
        if (non_digit & r_uint(0xF0)) != r_uint(0):
            return -1, p
        k = _first_msb_byte_idx(non_digit)
        a = a << ((8 - k) << 3)
        return _swar_parse_8(a), p + k
    d8 = _load_u8(line, p + 8) - 48
    if r_uint(d8) > r_uint(9):
        return _swar_parse_8(a), p + 8
    r = _read_uint_swar_u64_9_10(line, p + 9, a, d8)
    if r < 0:
        return -1, p
    return r >> 1, p + 9 + (r & 1)


@dont_inline
def _read_uint_swar_9_10(line, p, end, a, d8):
    """Outlined 9..10-digit tail (`>= 10^8`) for `_read_uint_swar`."""
    val = _swar_parse_8(a) * 10 + d8
    if p >= end:
        return val << 1
    d9 = _load_u8(line, p) - 48
    if r_uint(d9) > r_uint(9):
        return val << 1
    val = val * 10 + d9
    p += 1
    if p < end and r_uint(_load_u8(line, p) - 48) <= r_uint(9):
        return -1
    return (val << 1) | 1


@always_inline
def _read_uint_swar(line, p, end):
    """Pure SWAR parser for 1..10 digit unsigned integers when ``p + 8 <= end``.
    Covers 9- and 10-digit `mathlib` indices (`>= 10^8`) with zero loops and
    returns ``(-1, p)`` otherwise so hot chunk loops never inline scalar tails."""
    if _USE_FAST_WORDS and p + 8 <= end:
        w = _load_u64(line, p)
        a = w ^ _U64_30
        non_digit = (a | (a + _U64_06)) & _U64_F0
        if non_digit != r_uint(0):
            if (non_digit & r_uint(0xF0)) != r_uint(0):
                return -1, p
            k = _first_msb_byte_idx(non_digit)
            a = a << ((8 - k) << 3)
            return _swar_parse_8(a), p + k
        p8 = p + 8
        if p8 == end:
            return _swar_parse_8(a), p8
        d8 = _load_u8(line, p8) - 48
        if r_uint(d8) > r_uint(9):
            return _swar_parse_8(a), p8
        r = _read_uint_swar_9_10(line, p8 + 1, end, a, d8)
        if r < 0:
            return -1, p
        return r >> 1, p8 + 1 + (r & 1)
    return -1, p


@dont_inline
def _skip_uint_swar_9_10(line, p, end):
    if p < end and r_uint(_load_u8(line, p) - 48) <= r_uint(9):
        p += 1
        if p < end and r_uint(_load_u8(line, p) - 48) <= r_uint(9):
            return -1
    return p


@always_inline
def _skip_uint_swar(line, p, end):
    """Pure SWAR digit skipper for 1..10 digit unsigned integers in hot prescan
    loops; returns ``-1`` when ``p + 8 > end`` or >= 11 digits need fallback."""
    if _USE_FAST_WORDS and p + 8 <= end:
        w = _load_u64(line, p)
        a = w ^ _U64_30
        non_digit = (a | (a + _U64_06)) & _U64_F0
        if non_digit != r_uint(0):
            if (non_digit & r_uint(0xF0)) != r_uint(0):
                return -1
            return p + _first_msb_byte_idx(non_digit)
        p8 = p + 8
        if p8 == end or r_uint(_load_u8(line, p8) - 48) > r_uint(9):
            return p8
        return _skip_uint_swar_9_10(line, p8 + 1, end)
    return -1


@always_inline
def _match_close_ie_eol_swar(line, q, end):
    """Hot-loop variant of `_match_close_ie_eol` using pure-SWAR `_read_uint_swar`."""
    if q + 8 <= end and (_load_u64(line, q) & _MASK56) == _W7_IE:
        eidx, q = _read_uint_swar(line, q + 7, end)
        if eidx >= 0:
            if q + 2 <= end and _load_u16(line, q) == _W2_CLOSE_NL:
                return eidx, q + 2
            if q < end and _load_u8(line, q) == 125:
                np = _at_eol_pos(line, q + 1, end)
                if np >= 0:
                    return eidx, np
    return q, -1


def _make_match_binder_fields(prescan, swar_only=False):
    """Generate `_match_binder_fields` (reads ``name``) and
    `_match_binder_fields_prescan` (skips ``name`` digits)."""
    read_u = _read_uint_swar if swar_only else _read_uint
    skip_u = _skip_uint_swar if swar_only else _skip_uint

    @always_inline
    def _match(line, q, end):
        if q + 8 <= end and _load_u64(line, q) == _W8_BODY:
            body_eidx, q = read_u(line, q + 8, end)
            if body_eidx >= 0 and q + 8 <= end and _load_u64(line, q) == _W8_NAME:
                if prescan:
                    q = skip_u(line, q + 8, end)
                    name_idx = 0
                else:
                    name_idx, q = read_u(line, q + 8, end)
                if (q >= 0 and name_idx >= 0 and q + 8 <= end
                        and _load_u64(line, q) == _W8_TYPE):
                    type_eidx, q = read_u(line, q + 8, end)
                    if type_eidx >= 0:
                        return body_eidx, name_idx, type_eidx, q
        return q, -1, -1, -1

    suffix = "_swar" if swar_only else ""
    _match.__name__ = (
        ("_match_binder_fields_prescan" if prescan else "_match_binder_fields")
        + suffix
    )
    return _match


_match_binder_fields = _make_match_binder_fields(False, False)
_match_binder_fields_prescan = _make_match_binder_fields(True, False)
_match_binder_fields_swar = _make_match_binder_fields(False, True)
_match_binder_fields_prescan_swar = _make_match_binder_fields(True, True)


@always_inline
def _match_type_value_eol(line, q, end):
    """Match ``,"type":T,"value":V}}\\n`` starting at ``q``.
    Returns ``(type_eidx, value_eidx, next_pos)`` or ``(q, -1, -1)``."""
    if q + 8 <= end and _load_u64(line, q) == _W8_TYPE:
        type_eidx, q = _read_uint(line, q + 8, end)
        if (type_eidx >= 0 and q + 9 <= end
                and _load_u64(line, q) == _W8_VAL0
                and _load_u8(line, q + 8) == 58):
            value_eidx, q = _read_uint(line, q + 9, end)
            if value_eidx >= 0:
                np = _match_close2_eol(line, q, end)
                if np >= 0:
                    return type_eidx, value_eidx, np
    return q, -1, -1


@always_inline
def _skip_optional_all(line, q, end):
    """Skip optional ``"all":[...],`` prefix. Returns next pos or ``-1`` on mismatch."""
    if (q + 7 <= end and _load_u32(line, q) == _W4_ALL_0
            and _load_u32(line, q + 3) == _W4_ALL_1):
        q = _skip_uint_array(line, q + 7, end)
        if q < 0 or q >= end or _load_u8(line, q) != 44:
            return -1
        q += 1
    return q


@always_inline
def _match_pair_close_eol(line, q, end):
    """Match ``L,R]}\\n`` starting at ``q``. Returns ``(lhs, rhs, next_pos)`` or ``(q, -1, -1)``."""
    lhs, q = _read_uint(line, q, end)
    if lhs >= 0 and q < end and _load_u8(line, q) == 44:
        rhs, q = _read_uint(line, q + 1, end)
        if (rhs >= 0 and q + 2 <= end
                and _load_u8(line, q) == 93
                and _load_u8(line, q + 1) == 125):
            np = _at_eol_pos(line, q + 2, end)
            if np >= 0:
                return lhs, rhs, np
    return q, -1, -1


@always_inline
def _skip_uint_array(line, q, end):
    """Skip ``]`` or ``N(,N)*]`` starting just after ``[``.
    Returns position right after ``]``, or -1 on mismatch."""
    if q < end and _load_u8(line, q) == 93:
        return q + 1
    while True:
        q = _skip_uint(line, q, end)
        if q < 0 or q >= end:
            return -1
        ch = _load_u8(line, q)
        if ch == 93:
            return q + 1
        if ch != 44:
            return -1
        q += 1


@dont_inline
def _read_level_names_many(line, q, end, builder, n0, n1):
    """Read 3+ level-parameter name indices into a fixed-size list of Names."""
    levels = [n0, n1]
    while True:
        lidx, q = _read_uint(line, q, end)
        if lidx < 0 or q >= end:
            return None, q
        levels.append(builder.get_name(lidx))
        ch = _load_u8(line, q)
        if ch == 93:
            return _decls._freeze_level_names(levels), q + 1
        if ch != 44:
            return None, q
        q += 1


@always_inline
def _read_level_names(line, q, end, builder):
    """Read ``]`` or ``N(,N)*]`` of name indices into a fixed-size list of Names."""
    if q < end and _load_u8(line, q) == 93:
        return _decls._EMPTY_LEVEL_NAMES, q + 1
    l0, q = _read_uint(line, q, end)
    if l0 < 0 or q >= end:
        return None, q
    ch = _load_u8(line, q)
    if ch == 93:
        return _decls._level_name1(builder.get_name(l0)), q + 1
    if ch != 44:
        return None, q
    l1, q = _read_uint(line, q + 1, end)
    if l1 < 0 or q >= end:
        return None, q
    ch = _load_u8(line, q)
    if ch == 93:
        return _decls._level_name2(
            builder.get_name(l0),
            builder.get_name(l1),
        ), q + 1
    if ch != 44:
        return None, q
    return _read_level_names_many(
        line, q + 1, end, builder,
        builder.get_name(l0),
        builder.get_name(l1),
    )

__all__ = [
    '_MASK48',
    '_MASK56',
    '_STREAM_BUF_CAP',
    '_U64_0000FFFF',
    '_U64_00FF',
    '_U64_01',
    '_U64_06',
    '_U64_30',
    '_U64_80',
    '_U64_F0',
    '_U64_NL',
    '_USE_FAST_WORDS',
    '_W2_CLOSE2',
    '_W2_CLOSE_NL',
    '_W2_COLON',
    '_W2_COL_Q',
    '_W3_CLOSE2_NL',
    '_W4_AFE_Q',
    '_W4_ALL_0',
    '_W4_ALL_1',
    '_W4_ALSE',
    '_W4_BVAR_IE0',
    '_W4_H_REG_1',
    '_W4_IN_NUM_1',
    '_W4_ISUN_1',
    '_W4_OPQ_1',
    '_W4_PRE_0',
    '_W4_PRE_1',
    '_W4_SAFE',
    '_W4_SAF_1',
    '_W4_STRUCT_1',
    '_W4_TNAME_1',
    '_W4_TRUE',
    '_W4_UNSA',
    '_W4_US_0',
    '_W4_US_1',
    '_W4_VAL_Q',
    '_W6_FN',
    '_W6_IE',
    '_W6_IL',
    '_W6_IN',
    '_W7_IE',
    '_W8_APP_0',
    '_W8_APP_1',
    '_W8_BINFO_DEF',
    '_W8_BINFO_IMP',
    '_W8_BINFO_INST0',
    '_W8_BINFO_INST1',
    '_W8_BINFO_STR0',
    '_W8_BODY',
    '_W8_BVAR_0',
    '_W8_CLPAR_0',
    '_W8_CLPAR_1',
    '_W8_CONST_0',
    '_W8_CONST_1',
    '_W8_DEF_0',
    '_W8_FORALL_0',
    '_W8_FORALL_1',
    '_W8_FORALL_2',
    '_W8_HINTS_0',
    '_W8_H_ABBREV',
    '_W8_H_OPAQUE',
    '_W8_H_REG_0',
    '_W8_IMAX_0',
    '_W8_IN_NUM_0',
    '_W8_IN_STR_0',
    '_W8_IN_STR_1',
    '_W8_IN_STR_2',
    '_W8_ISUN_0',
    '_W8_LAM_0',
    '_W8_LAM_1',
    '_W8_LAM_2',
    '_W8_LETE_0',
    '_W8_LETE_1',
    '_W8_LPAR_0',
    '_W8_LPAR_1',
    '_W8_MAX',
    '_W8_NAME',
    '_W8_NATV_0',
    '_W8_NDEP_0',
    '_W8_NDEP_F',
    '_W8_NDEP_T',
    '_W8_OPQ_0',
    '_W8_PARAM_0',
    '_W8_PARTIAL',
    '_W8_PROJ_0',
    '_W8_PROJ_1',
    '_W8_SAF_0',
    '_W8_SORT',
    '_W8_STRUCT_0',
    '_W8_STRV_0',
    '_W8_SUCC',
    '_W8_THM_0',
    '_W8_TNAME_0',
    '_W8_TYPE',
    '_W8_VAL0',
    '_at_eol_pos',
    '_find_nl',
    '_first_msb_byte_idx',
    '_make_match_binder_fields',
    '_match_binder_fields',
    '_match_binder_fields_prescan',
    '_match_binder_fields_prescan_swar',
    '_match_binder_fields_swar',
    '_match_binfo_at',
    '_match_close2_eol',
    '_match_close_ie_eol',
    '_match_close_ie_eol_swar',
    '_match_pair_close_eol',
    '_match_type_value_eol',
    '_read_level_names',
    '_read_level_names_many',
    '_read_uint',
    '_read_uint_swar',
    '_read_uint_swar_9_10',
    '_read_uint_swar_u64',
    '_read_uint_swar_u64_9_10',
    '_read_uint_tail_val',
    '_rfind_nl',
    '_skip_optional_all',
    '_skip_uint',
    '_skip_uint_array',
    '_skip_uint_swar',
    '_skip_uint_swar_9_10',
    '_skip_uint_tail',
    '_swar_parse_8',
    '_w',
    '_w2',
    '_w4',
    '_w6',
    '_w8',
]
