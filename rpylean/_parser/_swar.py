"""
Word-at-a-time (SWAR) compact NDJSON record parser and expression refcount
prescanner for lean4export streams.
"""

from rpython.rlib.objectmodel import (
    always_inline, dont_inline, we_are_translated,
)
from rpython.rlib.rarithmetic import intmask, r_uint
from rpython.rlib.rbigint import rbigint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean import objects
from rpylean._parser._refcount import (
    _MAX_DIV10,
    _MAX_MOD10,
    _PrescanOverflow,
    _RC_SAT,
    _get_level,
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
    slice_buf as _slice_buf,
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
        return objects._BINDER_DEFAULT, p + 8
    if w == _W8_BINFO_IMP:
        if p + 9 <= end and _load_u8(line, p + 8) == 34:
            return objects._BINDER_IMPLICIT, p + 9
    elif w == _W8_BINFO_INST0:
        if p + 13 <= end and _load_u64(line, p + 5) == _W8_BINFO_INST1:
            return objects._BINDER_INSTANCE, p + 13
    elif w == _W8_BINFO_STR0:
        if p + 15 <= end and _load_u64(line, p + 7) == _W8_BINFO_INST1:
            return objects._BINDER_STRICT_IMPLICIT, p + 15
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
            return objects._freeze_level_names(levels), q + 1
        if ch != 44:
            return None, q
        q += 1


@always_inline
def _read_level_names(line, q, end, builder):
    """Read ``]`` or ``N(,N)*]`` of name indices into a fixed-size list of Names."""
    if q < end and _load_u8(line, q) == 93:
        return objects._EMPTY_LEVEL_NAMES, q + 1
    l0, q = _read_uint(line, q, end)
    if l0 < 0 or q >= end:
        return None, q
    ch = _load_u8(line, q)
    if ch == 93:
        return objects._level_name1(builder.get_name(l0)), q + 1
    if ch != 44:
        return None, q
    l1, q = _read_uint(line, q + 1, end)
    if l1 < 0 or q >= end:
        return None, q
    ch = _load_u8(line, q)
    if ch == 93:
        return objects._level_name2(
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


@always_inline
def _ref_expr_rc(exprs, exprs_len, rc_data, eidx):
    # Caller invariant (maintained by `set_refcount` and `register_expr`):
    # `exprs_len == len(exprs) <= counts.length` and `eidx >= 0`.
    if r_uint(eidx) >= r_uint(exprs_len):
        _raise_bad_index("expr", eidx)
    assert eidx >= 0
    e = exprs[eidx]
    if e is None:
        _raise_bad_index("expr", eidx)
    c = rffi.cast(lltype.Signed, rc_data[eidx]) - 1
    if r_uint(c) < r_uint(_RC_SAT - 1):
        rc_data[eidx] = rffi.cast(rffi.UCHAR, c)
        if c == 0:
            exprs[eidx] = None
    elif c < 0:
        _raise_bad_index("expr", eidx)
    return e


@dont_inline
def _reg_app_slow(builder, eidx, fn_expr, arg_expr):
    builder.register_expr(eidx, objects.App(fn_expr, arg_expr))


@dont_inline
def _reg_lam_slow(builder, eidx, bname, bcode, type_expr, body_expr):
    builder.register_expr(
        eidx, objects._mk_lambda_flat(bname, bcode, type_expr, body_expr),
    )


@dont_inline
def _reg_forall_slow(builder, eidx, bname, bcode, type_expr, body_expr):
    builder.register_expr(
        eidx, objects._mk_forall_flat(bname, bcode, type_expr, body_expr),
    )


@always_inline
def _scan_plain_str(line, start, end):
    """Scan an unescaped single-line JSON string body starting at ``start``.
    Returns the index of the closing ``"``, or ``-1`` on escape/newline/EOF."""
    q = start
    while q < end:
        ch = _load_u8(line, q)
        if ch == 34:
            return q
        if ch == 92 or ch == 10:
            return -1
        q += 1
    return -1


@always_inline
def _match_def_hint(line, q, end):
    if q + 8 > end:
        return q, -1
    hw = _load_u64(line, q)
    if hw == _W8_H_ABBREV:
        return objects.HINT_ABBREV, q + 8
    if hw == _W8_H_OPAQUE:
        return objects.HINT_OPAQUE, q + 8
    if (hw == _W8_H_REG_0 and q + 11 <= end
            and _load_u32(line, q + 7) == _W4_H_REG_1):
        hint, q = _read_uint(line, q + 11, end)
        if hint >= 0 and q < end and _load_u8(line, q) == 125:
            return hint, q + 1
    return q, -1


@always_inline
def _match_def_safety(line, q, end):
    if q + 5 <= end and _load_u32(line, q) == _W4_SAFE and _load_u8(line, q + 4) == 34:
        return objects.SAFETY_SAFE, q + 5
    if q + 8 <= end and _load_u64(line, q) == _W8_PARTIAL:
        return objects.SAFETY_PARTIAL, q + 8
    if (q + 7 <= end and _load_u32(line, q) == _W4_UNSA
            and _load_u32(line, q + 3) == _W4_AFE_Q):
        return objects.SAFETY_UNSAFE, q + 7
    return q, -1


@always_inline
def _parse_compact_in(line, pos, end, builder):
    # {"in":N,"str":{"pre":P,"str":"..."}} or {"in":N,"num":{"i":I,"pre":P}}
    nidx, q = _read_uint(line, pos + 6, end)
    if nidx < 0 or q + 12 > end:
        return -1
    dw = _load_u64(line, q)
    if (dw == _W8_IN_STR_0 and q + 14 <= end
            and _load_u64(line, q + 6) == _W8_IN_STR_1):
        pre, q = _read_uint(line, q + 14, end)
        if pre >= 0 and q + 8 <= end and _load_u64(line, q) == _W8_IN_STR_2:
            s = q + 8
            q = _scan_plain_str(line, s, end)
            if q >= 0 and q + 3 <= end and _load_u16(line, q + 1) == _W2_CLOSE2:
                np = _at_eol_pos(line, q + 3, end)
                if np >= 0:
                    assert s >= 0 and q >= s
                    fn = builder.flat_names
                    if fn is not None and nidx > 0 and (q - s) < 0x10000000:
                        fn.set_str(nidx, pre, line, s, q - s)
                    else:
                        builder.register_name(
                            nidx,
                            builder.get_name(pre).child(
                                _slice_buf(line, s, q),
                            ),
                        )
                    return np << 1
    elif dw == _W8_IN_NUM_0 and _load_u32(line, q + 8) == _W4_IN_NUM_1:
        id_val, q = _read_uint(line, q + 12, end)
        if (id_val >= 0 and q + 7 <= end
                and _load_u32(line, q) == _W4_PRE_0
                and _load_u32(line, q + 3) == _W4_PRE_1):
            pre, q = _read_uint(line, q + 7, end)
            if pre >= 0 and q + 2 <= end and _load_u16(line, q) == _W2_CLOSE2:
                np = _at_eol_pos(line, q + 2, end)
                if np >= 0:
                    fn = builder.flat_names
                    if fn is not None and nidx > 0:
                        fn.set_num(nidx, pre, id_val)
                    else:
                        builder.register_name(
                            nidx,
                            builder.get_name(pre).num_child_int(id_val),
                        )
                    return np << 1
    return -1


@always_inline
def _parse_compact_il(line, pos, end, builder):
    # {"il":U,"succ":P | "param":N | "max":[L,R] | "imax":[L,R]}
    uidx, q = _read_uint(line, pos + 6, end)
    if uidx < 0 or q + 8 > end:
        return -1
    dw = _load_u64(line, q)
    if dw == _W8_SUCC:
        parent, q = _read_uint(line, q + 8, end)
        if parent >= 0 and q < end and _load_u8(line, q) == 125:
            np = _at_eol_pos(line, q + 1, end)
            if np >= 0:
                builder.register_level(
                    uidx, _get_level(builder.levels, parent).succ(),
                )
                return np << 1
    elif dw == _W8_PARAM_0 and q + 9 <= end and _load_u8(line, q + 8) == 58:
        nidx, q = _read_uint(line, q + 9, end)
        if nidx >= 0 and q < end and _load_u8(line, q) == 125:
            np = _at_eol_pos(line, q + 1, end)
            if np >= 0:
                builder.register_level(
                    uidx, builder.get_name(nidx).as_level_param(),
                )
                return np << 1
    elif dw == _W8_MAX:
        lhs, rhs, np = _match_pair_close_eol(line, q + 8, end)
        if np >= 0:
            builder.register_level(
                uidx,
                objects.level_max(
                    _get_level(builder.levels, lhs),
                    _get_level(builder.levels, rhs),
                ),
            )
            return np << 1
    elif dw == _W8_IMAX_0 and q + 9 <= end and _load_u8(line, q + 8) == 91:
        lhs, rhs, np = _match_pair_close_eol(line, q + 9, end)
        if np >= 0:
            builder.register_level(
                uidx,
                objects.level_imax(
                    _get_level(builder.levels, lhs),
                    _get_level(builder.levels, rhs),
                ),
            )
            return np << 1
    return -1


@always_inline
def _parse_compact_ie_leaf(line, q, end, dw, eidx, builder):
    if dw == _W8_STRV_0:
        # ,"strVal":"..."}
        if q + 11 <= end and _load_u32(line, q + 7) == _W4_VAL_Q:
            s = q + 11
            q = _scan_plain_str(line, s, end)
            if q >= 0 and q + 2 <= end and _load_u8(line, q + 1) == 125:
                np = _at_eol_pos(line, q + 2, end)
                if np >= 0:
                    assert s >= 0 and q >= s
                    lit = objects._mk_litstr(_slice_buf(line, s, q))
                    if builder.dag is not None:
                        sbit = builder._dag_sbit(eidx)
                        if sbit >= 0:
                            builder.dag.set_lit(eidx, lit, sbit)
                    else:
                        builder.register_expr(eidx, lit)
                    return np << 1
        return -1
    if dw == _W8_SORT:
        # ,"sort":L}
        lidx, q = _read_uint(line, q + 8, end)
        if lidx >= 0 and q < end and _load_u8(line, q) == 125:
            np = _at_eol_pos(line, q + 1, end)
            if np >= 0:
                lvl = _get_level(builder.levels, lidx)
                if builder.dag is not None:
                    sbit = builder._dag_sbit(eidx)
                    if sbit >= 0:
                        builder.dag.set_sort(eidx, lidx, lvl.has_param, sbit)
                else:
                    builder.register_expr(eidx, lvl.sort())
                return np << 1
        return -1
    if dw == _W8_NATV_0:
        # ,"natVal":"..."}
        if q + 11 <= end and _load_u32(line, q + 7) == _W4_VAL_Q:
            q2 = q + 11
            val = 0
            digits = 0
            while q2 < end and digits < 18:
                dd = _load_u8(line, q2) - 48
                if r_uint(dd) > r_uint(9):
                    break
                val = val * 10 + dd
                q2 += 1
                digits += 1
            if (digits > 0 and q2 + 2 <= end
                    and _load_u8(line, q2) == 34
                    and _load_u8(line, q2 + 1) == 125):
                np = _at_eol_pos(line, q2 + 2, end)
                if np >= 0:
                    lit = objects._mk_litnat(rbigint.fromint(val))
                    if builder.dag is not None:
                        sbit = builder._dag_sbit(eidx)
                        if sbit >= 0:
                            builder.dag.set_lit(eidx, lit, sbit)
                    else:
                        builder.register_expr(eidx, lit)
                    return np << 1
    return -1


def _make_compact_rare(prescan):
    """Import-time factory generating the monomorphic SWAR rare-record parser
    (``prescan=False``, target is ``EnvironmentBuilder``) and prescanner
    (``prescan=True``, target is ``RefCountTable``)."""

    @dont_inline
    def _compact_rare(line, pos, end, target):
        if pos + 8 > end:
            return -1
        w0 = _load_u64(line, pos)
        w6 = w0 & _MASK48
        if not prescan and w6 == _W6_IN:
            return _parse_compact_in(line, pos, end, target)
        if w0 == _W8_CONST_0:
            # {"const":{"name":N,"us":[...]},"ie":E}
            if (pos + 17 <= end
                    and _load_u64(line, pos + 8) == _W8_CONST_1
                    and _load_u8(line, pos + 16) == 58):
                if prescan:
                    q = _skip_uint(line, pos + 17, end)
                    nidx = 0
                else:
                    nidx, q = _read_uint(line, pos + 17, end)
                if (q >= 0 and nidx >= 0 and q + 7 <= end
                        and _load_u32(line, q) == _W4_US_0
                        and _load_u32(line, q + 3) == _W4_US_1):
                    q += 7
                    if prescan:
                        q = _skip_uint_array(line, q, end)
                        if q >= 0:
                            eidx, np = _match_close_ie_eol(line, q, end)
                            if np >= 0:
                                target.ensure(eidx)
                                return np
                        return -1
                    nlev = 0
                    l0 = 0
                    l1 = 0
                    levels = None
                    level_idxs = None
                    use_dag = target.dag is not None
                    if q < end and _load_u8(line, q) == 93:
                        q += 1
                    else:
                        l0, q = _read_uint(line, q, end)
                        if l0 < 0 or q >= end:
                            return -1
                        ch = _load_u8(line, q)
                        if ch == 93:
                            nlev = 1
                            q += 1
                        elif ch == 44:
                            l1, q = _read_uint(line, q + 1, end)
                            if l1 < 0 or q >= end:
                                return -1
                            ch = _load_u8(line, q)
                            if ch == 93:
                                nlev = 2
                                q += 1
                            elif ch == 44:
                                nlev = 3
                                q += 1
                                if use_dag:
                                    level_idxs = [l0, l1]
                                else:
                                    levels = [
                                        _get_level(target.levels, l0),
                                        _get_level(target.levels, l1),
                                    ]
                                while True:
                                    lidx, q = _read_uint(line, q, end)
                                    if lidx < 0 or q >= end:
                                        return -1
                                    if use_dag:
                                        assert level_idxs is not None
                                        level_idxs.append(lidx)
                                    else:
                                        assert levels is not None
                                        levels.append(_get_level(target.levels, lidx))
                                    ch = _load_u8(line, q)
                                    if ch == 93:
                                        q += 1
                                        break
                                    if ch != 44:
                                        return -1
                                    q += 1
                            else:
                                return -1
                        else:
                            return -1
                    eidx, np = _match_close_ie_eol(line, q, end)
                    if np >= 0:
                        if use_dag:
                            dag = target.dag
                            assert dag is not None
                            target.get_name(nidx)
                            sbit = target._dag_sbit(eidx)
                            if nlev == 0:
                                if sbit >= 0:
                                    dag.set_const0(eidx, nidx, sbit)
                            elif nlev == 1:
                                lv0 = _get_level(target.levels, l0)
                                if sbit >= 0:
                                    dag.set_const1(
                                        eidx, nidx, l0, lv0.has_param, sbit,
                                    )
                            elif nlev == 2:
                                lv0 = _get_level(target.levels, l0)
                                lv1 = _get_level(target.levels, l1)
                                if sbit >= 0:
                                    dag.set_const2(
                                        eidx, nidx, l0, l1,
                                        lv0.has_param or lv1.has_param, sbit,
                                    )
                            else:
                                assert level_idxs is not None
                                has_lp = False
                                for li in level_idxs:
                                    if _get_level(target.levels, li).has_param:
                                        has_lp = True
                                if sbit >= 0:
                                    dag.set_const_many(
                                        eidx, nidx, level_idxs, has_lp, sbit,
                                    )
                            return np << 1
                        name = target.get_name(nidx)
                        if nlev == 0:
                            const = name.const_empty()
                        elif nlev == 1:
                            const = objects._mk_const1(
                                name, _get_level(target.levels, l0),
                            )
                        elif nlev == 2:
                            const = objects._mk_const2(
                                name,
                                _get_level(target.levels, l0),
                                _get_level(target.levels, l1),
                            )
                        else:
                            assert levels is not None
                            const = name.const(objects._freeze_levels(levels))
                        target.register_expr(eidx, const)
                        return np << 1
            return -1
        if w0 == _W8_THM_0:
            # {"thm":{"all":[...],"levelParams":[...],"name":N,"type":T,"value":V}}
            q = _skip_optional_all(line, pos + 8, end)
            if (q >= 0 and q + 15 <= end and _load_u64(line, q) == _W8_LPAR_0
                    and _load_u64(line, q + 7) == _W8_LPAR_1):
                if prescan:
                    q = _skip_uint_array(line, q + 15, end)
                    ok = q >= 0
                else:
                    levels, q = _read_level_names(line, q + 15, end, target)
                    ok = levels is not None
                if ok and q + 8 <= end and _load_u64(line, q) == _W8_NAME:
                    name_idx, q = _read_uint(line, q + 8, end)
                    if name_idx >= 0:
                        type_eidx, value_eidx, np = _match_type_value_eol(
                            line, q, end,
                        )
                        if np >= 0:
                            if prescan:
                                target.bump(type_eidx)
                                target.bump(value_eidx)
                                return np
                            if target.dag is not None:
                                decl = target.get_name(name_idx).theorem(
                                    levels=levels,
                                    type=None,
                                    value=None,
                                    value_id=target.ref_dag_id(value_eidx),
                                    type_id=target.ref_dag_id(type_eidx),
                                )
                            else:
                                decl = target.get_name(name_idx).theorem(
                                    levels=levels,
                                    type=target.ref_expr(type_eidx),
                                    value=target.ref_expr(value_eidx),
                                )
                            target.register_declaration(decl)
                            return (np << 1) | 1
            return -1
        if w6 == _W6_IE:
            eidx, q = _read_uint(line, pos + 6, end)
            if eidx < 0 or q + 8 > end:
                return -1
            dw = _load_u64(line, q)
            if dw == _W8_LETE_0:
                # ,"letE":{"body":B,"name":N,"nondep":false|true,"type":T,"value":V}}
                if q + 16 <= end and _load_u64(line, q + 8) == _W8_LETE_1:
                    body_eidx, q = _read_uint(line, q + 16, end)
                    if body_eidx >= 0 and q + 8 <= end and _load_u64(line, q) == _W8_NAME:
                        name_idx, q = _read_uint(line, q + 8, end)
                        if name_idx >= 0 and q + 22 <= end and _load_u64(line, q) == _W8_NDEP_0:
                            nw = _load_u64(line, q + 8)
                            if nw == _W8_NDEP_F:
                                q += 15
                            elif nw == _W8_NDEP_T:
                                q += 14
                            else:
                                return -1
                            type_eidx, value_eidx, np = _match_type_value_eol(
                                line, q, end,
                            )
                            if np >= 0:
                                if prescan:
                                    target.ensure(eidx)
                                    target.bump(type_eidx)
                                    target.bump(value_eidx)
                                    target.bump(body_eidx)
                                    return np
                                if target.dag is not None:
                                    target.check_name_exists(name_idx)
                                    target.ref_dag_id(type_eidx)
                                    target.ref_dag_id(value_eidx)
                                    target.ref_dag_id(body_eidx)
                                    sbit = target._dag_sbit(eidx)
                                    if sbit >= 0:
                                        target.dag.set_let(
                                            eidx, name_idx, type_eidx,
                                            value_eidx, body_eidx, sbit,
                                        )
                                else:
                                    target.register_expr(
                                        eidx,
                                        objects.Let(
                                            target.get_name(name_idx),
                                            target.ref_expr(type_eidx),
                                            target.ref_expr(value_eidx),
                                            target.ref_expr(body_eidx),
                                        ),
                                    )
                                return np << 1
                return -1
            if dw == _W8_PROJ_0:
                # ,"proj":{"idx":I,"struct":S,"typeName":N}}
                if q + 15 <= end and _load_u64(line, q + 7) == _W8_PROJ_1:
                    if prescan:
                        q = _skip_uint(line, q + 15, end)
                        idx = 0
                    else:
                        idx, q = _read_uint(line, q + 15, end)
                    if (q >= 0 and idx >= 0 and q + 10 <= end
                            and _load_u64(line, q) == _W8_STRUCT_0
                            and _load_u32(line, q + 6) == _W4_STRUCT_1):
                        struct_eidx, q = _read_uint(line, q + 10, end)
                        if (struct_eidx >= 0 and q + 12 <= end
                                and _load_u64(line, q) == _W8_TNAME_0
                                and _load_u32(line, q + 8) == _W4_TNAME_1):
                            if prescan:
                                q = _skip_uint(line, q + 12, end)
                                tname_idx = 0
                            else:
                                tname_idx, q = _read_uint(line, q + 12, end)
                            if q >= 0 and tname_idx >= 0:
                                np = _match_close2_eol(line, q, end)
                                if np >= 0:
                                    if prescan:
                                        target.ensure(eidx)
                                        target.bump(struct_eidx)
                                        return np
                                    if target.dag is not None:
                                        target.get_name(tname_idx)
                                        target.ref_dag_id(struct_eidx)
                                        sbit = target._dag_sbit(eidx)
                                        if sbit >= 0:
                                            target.dag.set_proj(
                                                eidx, tname_idx, idx,
                                                struct_eidx, sbit,
                                            )
                                    else:
                                        target.register_expr(
                                            eidx,
                                            target.get_name(tname_idx).proj(
                                                idx,
                                                target.ref_expr(struct_eidx),
                                            ),
                                        )
                                    return np << 1
                return -1
            if prescan:
                if dw == _W8_SORT or dw == _W8_STRV_0 or dw == _W8_NATV_0:
                    np = _find_nl(line, q + 8, end)
                    target.ensure(eidx)
                    return np
                return -1
            return _parse_compact_ie_leaf(line, q, end, dw, eidx, target)
        if w0 == _W8_DEF_0:
            # {"def":{"all":[...],"hints":...,"levelParams":[...],"name":N,"safety":"...","type":T,"value":V}}
            q = pos + 8
            if not (q + 7 <= end and _load_u32(line, q) == _W4_ALL_0
                    and _load_u32(line, q + 3) == _W4_ALL_1):
                return -1
            q += 7
            if prescan:
                q = _skip_uint_array(line, q, end)
                if q < 0:
                    return -1
            else:
                all_names = None
                if q < end and _load_u8(line, q) == 93:
                    q += 1
                else:
                    a0, q = _read_uint(line, q, end)
                    if a0 < 0 or q >= end:
                        return -1
                    ch = _load_u8(line, q)
                    if ch == 93:
                        q += 1
                    elif ch == 44:
                        all_names = [target.get_name(a0)]
                        q += 1
                        while True:
                            ak, q = _read_uint(line, q, end)
                            if ak < 0 or q >= end:
                                return -1
                            all_names.append(target.get_name(ak))
                            ch = _load_u8(line, q)
                            if ch == 93:
                                q += 1
                                break
                            if ch != 44:
                                return -1
                            q += 1
                    else:
                        return -1
            if not (q + 9 <= end and _load_u64(line, q) == _W8_HINTS_0
                    and _load_u8(line, q + 8) == 58):
                return -1
            hint, q = _match_def_hint(line, q + 9, end)
            if q < 0:
                return -1
            if not (q + 16 <= end and _load_u64(line, q) == _W8_CLPAR_0
                    and _load_u64(line, q + 7) == _W8_CLPAR_1
                    and _load_u8(line, q + 15) == 91):
                return -1
            if prescan:
                q = _skip_uint_array(line, q + 16, end)
                if q < 0:
                    return -1
            else:
                levels, q = _read_level_names(line, q + 16, end, target)
                if levels is None:
                    return -1
            if q + 8 > end or _load_u64(line, q) != _W8_NAME:
                return -1
            name_idx, q = _read_uint(line, q + 8, end)
            if (name_idx < 0 or q + 11 > end
                    or _load_u64(line, q) != _W8_SAF_0
                    or _load_u32(line, q + 7) != _W4_SAF_1):
                return -1
            safety, q = _match_def_safety(line, q + 11, end)
            if q < 0:
                return -1
            type_eidx, value_eidx, np = _match_type_value_eol(line, q, end)
            if np < 0:
                return -1
            if prescan:
                target.bump(type_eidx)
                target.bump(value_eidx)
                return np
            if target.dag is not None:
                decl = target.get_name(name_idx).definition(
                    levels=levels,
                    type=None,
                    value=None,
                    hint=hint,
                    safety=safety,
                    all=all_names,
                    value_id=target.ref_dag_id(value_eidx),
                    type_id=target.ref_dag_id(type_eidx),
                )
            else:
                decl = target.get_name(name_idx).definition(
                    levels=levels,
                    type=target.ref_expr(type_eidx),
                    value=target.ref_expr(value_eidx),
                    hint=hint,
                    safety=safety,
                    all=all_names,
                )
            target.register_declaration(decl)
            return (np << 1) | 1
        if w0 == _W8_OPQ_0:
            # {"opaque":{"all":[...],"isUnsafe":false|true,"levelParams":[...],"name":N,"type":T,"value":V}}
            if pos + 11 <= end and _load_u32(line, pos + 7) == _W4_OPQ_1:
                q = _skip_optional_all(line, pos + 11, end)
                if (q >= 0 and q + 11 <= end and _load_u64(line, q) == _W8_ISUN_0
                        and _load_u32(line, q + 7) == _W4_ISUN_1):
                    q += 11
                    if (q + 6 <= end and _load_u8(line, q) == 102
                            and _load_u32(line, q + 1) == _W4_ALSE
                            and _load_u8(line, q + 5) == 44):
                        is_unsafe = False
                        q += 6
                    elif (q + 5 <= end and _load_u32(line, q) == _W4_TRUE
                            and _load_u8(line, q + 4) == 44):
                        is_unsafe = True
                        q += 5
                    else:
                        return -1
                    if (q + 15 <= end and _load_u64(line, q) == _W8_LPAR_0
                            and _load_u64(line, q + 7) == _W8_LPAR_1):
                        if prescan:
                            q = _skip_uint_array(line, q + 15, end)
                            ok = q >= 0
                        else:
                            levels, q = _read_level_names(
                                line, q + 15, end, target,
                            )
                            ok = levels is not None
                        if ok and q + 8 <= end and _load_u64(line, q) == _W8_NAME:
                            name_idx, q = _read_uint(line, q + 8, end)
                            if name_idx >= 0:
                                type_eidx, value_eidx, np = _match_type_value_eol(
                                    line, q, end,
                                )
                                if np >= 0:
                                    if prescan:
                                        target.bump(type_eidx)
                                        target.bump(value_eidx)
                                        return np
                                    if target.dag is not None:
                                        decl = target.get_name(name_idx).opaque(
                                            levels=levels,
                                            type=None,
                                            value=None,
                                            is_unsafe=is_unsafe,
                                            value_id=target.ref_dag_id(value_eidx),
                                            type_id=target.ref_dag_id(type_eidx),
                                        )
                                    else:
                                        decl = target.get_name(name_idx).opaque(
                                            levels=levels,
                                            type=target.ref_expr(type_eidx),
                                            value=target.ref_expr(value_eidx),
                                            is_unsafe=is_unsafe,
                                        )
                                    target.register_declaration(decl)
                                    return (np << 1) | 1
            return -1
        if not prescan and w6 == _W6_IL:
            return _parse_compact_il(line, pos, end, target)
        if w0 == _W8_BVAR_0:
            # {"bvar":B,"ie":E}
            bidx, q = _read_uint(line, pos + 8, end)
            if (0 <= bidx < objects._LOOSE_MASK and q + 6 <= end
                    and _load_u32(line, q) == _W4_BVAR_IE0
                    and _load_u16(line, q + 4) == _W2_COLON):
                eidx, q = _read_uint(line, q + 6, end)
                if eidx >= 0 and q < end and _load_u8(line, q) == 125:
                    np = _at_eol_pos(line, q + 1, end)
                    if np >= 0:
                        if prescan:
                            target.ensure(eidx)
                            return np
                        if target.dag is not None:
                            sbit = target._dag_sbit(eidx)
                            if sbit >= 0:
                                target.dag.set_bvar(eidx, bidx, sbit)
                        else:
                            target.register_expr(eidx, objects._mk_bvar(bidx))
                        return np << 1
            return -1
        return -1

    _compact_rare.__name__ = (
        "_try_prescan_compact_rare" if prescan else "_try_parse_compact_rare"
    )
    return _compact_rare


_try_parse_compact_rare = _make_compact_rare(False)
_try_prescan_compact_rare = _make_compact_rare(True)

_CHUNK_RC = 0
_CHUNK_PLAIN = 1
_CHUNK_PRESCAN = 2
_CHUNK_DAG = 3
_CHUNK_PRESCAN_DAG = 4


@always_inline
def _pdag_write_node(nodes, nodes_cap, eidx, w0, w1, w2):
    """Write a raw 3-word node into `MAP_SHARED` `FlatDAG.nodes` during
    parallel pre-parsing (`lbr`, `lp_bit`, `shared` finalized later by parent)."""
    if r_uint(eidx) >= r_uint(nodes_cap):
        raise _PrescanOverflow()
    base = eidx * 3
    if rffi.cast(lltype.Signed, nodes[base]) != 0:
        raise _PrescanOverflow()
    nodes[base] = rffi.cast(rffi.UINT, w0)
    nodes[base + 1] = rffi.cast(rffi.UINT, w1)
    nodes[base + 2] = rffi.cast(rffi.UINT, w2)


@always_inline
def _prescan_dag_in_raw(line, pos, end, target):
    """Parse compact `{"in":...}` directly into `MAP_SHARED` `FlatNames`
    during parallel DAG prescan. Returns next line offset or -1 on fallback."""
    nidx, q = _read_uint(line, pos + 6, end)
    if nidx <= 0 or nidx >= target.names_cap or q + 12 > end:
        return -1
    dw = _load_u64(line, q)
    if (dw == _W8_IN_STR_0 and q + 14 <= end
            and _load_u64(line, q + 6) == _W8_IN_STR_1):
        pre, q = _read_uint(line, q + 14, end)
        if pre >= 0 and q + 8 <= end and _load_u64(line, q) == _W8_IN_STR_2:
            s = q + 8
            q = _scan_plain_str(line, s, end)
            if q >= 0 and q + 3 <= end and _load_u16(line, q + 1) == _W2_CLOSE2:
                np = _at_eol_pos(line, q + 3, end)
                if np >= 0:
                    slen = q - s
                    off = target.str_len
                    if slen < 0x10000000 and off + slen <= target.str_cap:
                        if slen > 0:
                            rffi.c_memcpy(
                                rffi.cast(rffi.VOIDP, rffi.ptradd(target.str_buf, off)),
                                rffi.cast(rffi.CONST_VOIDP, rffi.ptradd(line, s)),
                                rffi.cast(rffi.SIZE_T, slen),
                            )
                        target.str_len = off + slen
                        base = nidx * 3
                        nn = target.name_nodes
                        nn[base] = rffi.cast(rffi.UINT, (pre + 1) << 1)
                        nn[base + 1] = rffi.cast(
                            rffi.UINT, (target.slice_idx << 28) | slen,
                        )
                        nn[base + 2] = rffi.cast(rffi.UINT, off)
                        return np
    elif dw == _W8_IN_NUM_0 and _load_u32(line, q + 8) == _W4_IN_NUM_1:
        id_val, q = _read_uint(line, q + 12, end)
        if (id_val >= 0 and q + 7 <= end
                and _load_u32(line, q) == _W4_PRE_0
                and _load_u32(line, q + 3) == _W4_PRE_1):
            pre, q = _read_uint(line, q + 7, end)
            if pre >= 0 and q + 2 <= end and _load_u16(line, q) == _W2_CLOSE2:
                np = _at_eol_pos(line, q + 2, end)
                if np >= 0:
                    base = nidx * 3
                    nn = target.name_nodes
                    nn[base] = rffi.cast(rffi.UINT, ((pre + 1) << 1) | 1)
                    nn[base + 1] = rffi.cast(rffi.UINT, (id_val >> 32) & 0xFFFFFFFF)
                    nn[base + 2] = rffi.cast(rffi.UINT, id_val & 0xFFFFFFFF)
                    return np
    return -1


@dont_inline
def _prescan_dag_non_app_raw(line, pos, end, target):
    """Outlined non-`App` handler for `_prescan_dag_chunk_fast_raw`.
    Writes `lam`, `forallE`, `bvar`, `sort`, and 0/1-level `const` directly
    into `MAP_SHARED` `FlatDAG.nodes`; copies all other compact lines into
    `target.rem_buf` for the parent."""
    rc_data = target.data
    rc_len = target.length
    rc_cap = target.cap
    dag_nodes = target.nodes
    dag_cap = target.nodes_cap
    while pos + 8 <= end:
        w0 = _load_u64(line, pos)
        if w0 == _W8_APP_0:
            target.length = rc_len
            return pos
        w6 = w0 & _MASK48
        if w6 == _W6_IN:
            np = _prescan_dag_in_raw(line, pos, end, target)
            if np >= 0:
                pos = np
                continue
            np = _find_nl(line, pos + 6, end)
            target.append_rem_raw(line, pos, np)
            pos = np
            continue
        if w6 == _W6_IL:
            np = _find_nl(line, pos + 6, end)
            target.append_rem_raw(line, pos, np)
            pos = np
            continue
        is_binder = 0
        eidx = -1
        q = -1
        if w6 == _W6_IE:
            eidx, q = _read_uint_swar(line, pos + 6, end)
            if eidx >= 0 and q + 8 <= end:
                dw = _load_u64(line, q)
                if (dw == _W8_LAM_0 and q + 22 <= end
                        and _load_u64(line, q + 8) == _W8_LAM_1
                        and _load_u64(line, q + 14) == _W8_LAM_2):
                    q += 22
                    is_binder = 1
                elif dw == _W8_SORT:
                    # {"ie":E,"sort":L}
                    lidx, sq = _read_uint(line, q + 8, end)
                    if lidx >= 0 and sq < end and _load_u8(line, sq) == 125:
                        np = _at_eol_pos(line, sq + 1, end)
                        if np >= 0:
                            target.length = rc_len
                            target.ensure(eidx)
                            rc_data = target.data
                            rc_len = target.length
                            rc_cap = target.cap
                            _pdag_write_node(
                                dag_nodes, dag_cap, eidx,
                                objects.DAG_SORT, lidx, 0,
                            )
                            pos = np
                            continue
        elif w0 == _W8_FORALL_0:
            if (pos + 26 <= end
                    and _load_u64(line, pos + 8) == _W8_FORALL_1
                    and _load_u64(line, pos + 16) == _W8_FORALL_2
                    and _load_u16(line, pos + 24) == _W2_COL_Q):
                q = pos + 26
                is_binder = 2
            else:
                target.length = rc_len
                return ~pos
        elif w0 == _W8_BVAR_0:
            bidx, bq = _read_uint(line, pos + 8, end)
            if (0 <= bidx < objects._LOOSE_MASK and bq + 6 <= end
                    and _load_u32(line, bq) == _W4_BVAR_IE0
                    and _load_u16(line, bq + 4) == _W2_COLON):
                beidx, bq = _read_uint(line, bq + 6, end)
                if beidx >= 0 and bq < end and _load_u8(line, bq) == 125:
                    np = _at_eol_pos(line, bq + 1, end)
                    if np >= 0:
                        target.length = rc_len
                        target.ensure(beidx)
                        rc_data = target.data
                        rc_len = target.length
                        rc_cap = target.cap
                        _pdag_write_node(
                            dag_nodes, dag_cap, beidx,
                            objects.DAG_BVAR, bidx, 0,
                        )
                        pos = np
                        continue
        elif w0 == _W8_CONST_0:
            if (pos + 17 <= end
                    and _load_u64(line, pos + 8) == _W8_CONST_1
                    and _load_u8(line, pos + 16) == 58):
                nidx, cq = _read_uint(line, pos + 17, end)
                if (cq >= 0 and nidx >= 0 and cq + 7 <= end
                        and _load_u32(line, cq) == _W4_US_0
                        and _load_u32(line, cq + 3) == _W4_US_1):
                    cq += 7
                    if cq < end and _load_u8(line, cq) == 93:
                        ceidx, np = _match_close_ie_eol(line, cq + 1, end)
                        if np >= 0:
                            target.length = rc_len
                            target.ensure(ceidx)
                            rc_data = target.data
                            rc_len = target.length
                            rc_cap = target.cap
                            _pdag_write_node(
                                dag_nodes, dag_cap, ceidx,
                                objects.DAG_CONST, nidx, 0,
                            )
                            pos = np
                            continue
                    else:
                        l0, cq = _read_uint(line, cq, end)
                        if l0 >= 0 and cq < end and _load_u8(line, cq) == 93:
                            ceidx, np = _match_close_ie_eol(line, cq + 1, end)
                            if np >= 0:
                                target.length = rc_len
                                target.ensure(ceidx)
                                rc_data = target.data
                                rc_len = target.length
                                rc_cap = target.cap
                                _pdag_write_node(
                                    dag_nodes, dag_cap, ceidx,
                                    objects.DAG_CONST | (1 << objects.DAG_SUB_SHIFT),
                                    nidx, l0,
                                )
                                pos = np
                                continue
        if is_binder != 0:
            bcode, q = _match_binfo_at(line, q, end)
            if bcode >= 0:
                body_eidx, name_idx, type_eidx, q = (
                    _match_binder_fields_prescan_swar(line, q, end)
                )
                if q >= 0:
                    if is_binder == 1:
                        np = _match_close2_eol(line, q, end)
                    else:
                        eidx, np = _match_close_ie_eol_swar(line, q, end)
                    if np >= 0:
                        rc_data, rc_len, rc_cap = _prescan_record2(
                            target, rc_data, rc_len, rc_cap,
                            eidx, type_eidx, body_eidx,
                        )
                        tag = objects.DAG_LAM if is_binder == 1 else objects.DAG_FORALL
                        _pdag_write_node(
                            dag_nodes, dag_cap, eidx,
                            tag | (bcode << objects.DAG_SUB_SHIFT),
                            type_eidx, body_eidx,
                        )
                        pos = np
                        continue
            if is_binder == 2:
                target.length = rc_len
                return ~pos
        target.length = rc_len
        np = _try_prescan_compact_rare(line, pos, end, target)
        rc_data = target.data
        rc_len = target.length
        rc_cap = target.cap
        if np >= 0:
            target.append_rem_raw(line, pos, np)
            pos = np
            continue
        return ~pos
    target.length = rc_len
    return pos if pos >= end else ~pos


@dont_inline
def _prescan_dag_chunk_tail_raw(line, pos, end, target):
    """Bounded tail/CRLF fallback for `_prescan_dag_chunk_fast_raw`."""
    rc_data = target.data
    rc_len = target.length
    rc_cap = target.cap
    dag_nodes = target.nodes
    dag_cap = target.nodes_cap
    while pos < end:
        if pos + 8 > end:
            break
        w0 = _load_u64(line, pos)
        if w0 == _W8_APP_0:
            if pos + 14 <= end and _load_u64(line, pos + 6) == _W8_APP_1:
                arg_eidx, q = _read_uint_swar(line, pos + 14, end)
                if (arg_eidx >= 0 and q + 8 <= end
                        and (_load_u64(line, q) & _MASK48) == _W6_FN):
                    fn_eidx, q = _read_uint_swar(line, q + 6, end)
                    if fn_eidx >= 0:
                        eidx, np = _match_close_ie_eol_swar(line, q, end)
                        if np >= 0:
                            rc_data, rc_len, rc_cap = _prescan_record2(
                                target, rc_data, rc_len, rc_cap,
                                eidx, fn_eidx, arg_eidx,
                            )
                            _pdag_write_node(
                                dag_nodes, dag_cap, eidx,
                                objects.DAG_APP, fn_eidx, arg_eidx,
                            )
                            pos = np
                            continue
            break
        target.length = rc_len
        res = _prescan_dag_non_app_raw(line, pos, end, target)
        if res < 0:
            return res
        pos = res
        rc_data = target.data
        rc_len = target.length
        rc_cap = target.cap
    target.length = rc_len
    return pos if pos >= end else ~pos


@always_inline
def _dag_record_app(dag_nodes, dag_cap, rc_data, rc_len, eidx, fn_eidx, arg_eidx):
    if r_uint(fn_eidx) >= r_uint(dag_cap):
        _raise_bad_index("expr", fn_eidx)
    if r_uint(arg_eidx) >= r_uint(dag_cap):
        _raise_bad_index("expr", arg_eidx)
    fh = rffi.cast(lltype.Signed, dag_nodes[fn_eidx * 3])
    if (fh & objects.DAG_TAG_MASK) == 0:
        _raise_bad_index("expr", fn_eidx)
    ah = rffi.cast(lltype.Signed, dag_nodes[arg_eidx * 3])
    if (ah & objects.DAG_TAG_MASK) == 0:
        _raise_bad_index("expr", arg_eidx)
    if r_uint(eidx) < r_uint(rc_len):
        c = rffi.cast(lltype.Signed, rc_data[eidx])
        if c != 0:
            fl = fh >> objects.DAG_LBR_SHIFT
            al = ah >> objects.DAG_LBR_SHIFT
            lbr = fl if fl >= al else al
            sbit = 0 if c == 1 else objects.DAG_SHARED_BIT
            base = eidx * 3
            dag_nodes[base] = rffi.cast(
                rffi.UINT,
                objects.DAG_APP | ((fh | ah) & objects.DAG_LP_BIT)
                | sbit | (lbr << objects.DAG_LBR_SHIFT),
            )
            dag_nodes[base + 1] = rffi.cast(rffi.UINT, fn_eidx)
            dag_nodes[base + 2] = rffi.cast(rffi.UINT, arg_eidx)


@dont_inline
def _parse_non_app_dag(line, pos, end, target, stop_on_decl):
    """Outlined run handler for non-`App` lines in `_parse_chunk_fast_dag_raw`."""
    counts = target._refcount
    assert counts is not None
    rc_data = counts.data
    rc_len = counts.length
    dag = target.dag
    assert dag is not None
    dag_nodes = dag.nodes
    dag_cap = dag.cap
    names = target.names
    while pos + 8 <= end:
        w0 = _load_u64(line, pos)
        if w0 == _W8_APP_0:
            return pos << 1
        w6 = w0 & _MASK48
        is_binder = 0
        eidx = -1
        q = -1
        if w6 == _W6_IE:
            eidx, q = _read_uint_swar(line, pos + 6, end)
            if (eidx >= 0 and q + 22 <= end
                    and _load_u64(line, q) == _W8_LAM_0
                    and _load_u64(line, q + 8) == _W8_LAM_1
                    and _load_u64(line, q + 14) == _W8_LAM_2):
                q += 22
                is_binder = 1
        elif w0 == _W8_FORALL_0:
            if (pos + 26 <= end
                    and _load_u64(line, pos + 8) == _W8_FORALL_1
                    and _load_u64(line, pos + 16) == _W8_FORALL_2
                    and _load_u16(line, pos + 24) == _W2_COL_Q):
                q = pos + 26
                is_binder = 2
            else:
                return ~pos
        if is_binder != 0:
            bcode, q = _match_binfo_at(line, q, end)
            if bcode >= 0:
                body_eidx, name_idx, type_eidx, q = _match_binder_fields_swar(
                    line, q, end,
                )
                if q >= 0:
                    if is_binder == 1:
                        np = _match_close2_eol(line, q, end)
                    else:
                        eidx, np = _match_close_ie_eol_swar(line, q, end)
                    if np >= 0:
                        target.check_name_exists(name_idx)
                        if r_uint(type_eidx) >= r_uint(dag_cap):
                            _raise_bad_index("expr", type_eidx)
                        if r_uint(body_eidx) >= r_uint(dag_cap):
                            _raise_bad_index("expr", body_eidx)
                        th = rffi.cast(lltype.Signed, dag_nodes[type_eidx * 3])
                        if (th & objects.DAG_TAG_MASK) == 0:
                            _raise_bad_index("expr", type_eidx)
                        bh = rffi.cast(lltype.Signed, dag_nodes[body_eidx * 3])
                        if (bh & objects.DAG_TAG_MASK) == 0:
                            _raise_bad_index("expr", body_eidx)
                        if r_uint(eidx) < r_uint(rc_len):
                            assert eidx >= 0
                            c = rffi.cast(lltype.Signed, rc_data[eidx])
                            if c != 0:
                                tl = th >> objects.DAG_LBR_SHIFT
                                bl = bh >> objects.DAG_LBR_SHIFT
                                bl1 = bl - 1 if bl > 0 else 0
                                lbr = tl if tl >= bl1 else bl1
                                sbit = 0 if c == 1 else objects.DAG_SHARED_BIT
                                tag = (
                                    objects.DAG_LAM
                                    if is_binder == 1 else objects.DAG_FORALL
                                )
                                base = eidx * 3
                                dag_nodes[base] = rffi.cast(
                                    rffi.UINT,
                                    tag | ((th | bh) & objects.DAG_LP_BIT)
                                    | sbit | ((bcode & objects.DAG_SUB_MASK)
                                              << objects.DAG_SUB_SHIFT)
                                    | (lbr << objects.DAG_LBR_SHIFT),
                                )
                                dag_nodes[base + 1] = rffi.cast(rffi.UINT, type_eidx)
                                dag_nodes[base + 2] = rffi.cast(rffi.UINT, body_eidx)
                        pos = np
                        continue
            if is_binder == 2:
                return ~pos
        rr = _try_parse_compact_rare(line, pos, end, target)
        if rr >= 0:
            pos = rr >> 1
            dag_nodes = dag.nodes
            dag_cap = dag.cap
            names = target.names
            if (rr & 1) and stop_on_decl:
                return (pos << 1) | 1
            continue
        return ~pos
    return (pos << 1) if pos >= end else ~pos


@dont_inline
def _parse_chunk_tail_dag(line, pos, end, target, stop_on_decl):
    """Bounded tail/CRLF fallback for `_parse_chunk_fast_dag_raw`."""
    counts = target._refcount
    assert counts is not None
    rc_data = counts.data
    rc_len = counts.length
    dag = target.dag
    assert dag is not None
    dag_nodes = dag.nodes
    dag_cap = dag.cap
    while pos < end:
        if pos + 8 > end:
            break
        w0 = _load_u64(line, pos)
        if w0 == _W8_APP_0:
            if pos + 14 <= end and _load_u64(line, pos + 6) == _W8_APP_1:
                arg_eidx, q = _read_uint_swar(line, pos + 14, end)
                if (arg_eidx >= 0 and q + 8 <= end
                        and (_load_u64(line, q) & _MASK48) == _W6_FN):
                    fn_eidx, q = _read_uint_swar(line, q + 6, end)
                    if fn_eidx >= 0:
                        eidx, np = _match_close_ie_eol_swar(line, q, end)
                        if np >= 0:
                            _dag_record_app(
                                dag_nodes, dag_cap, rc_data, rc_len,
                                eidx, fn_eidx, arg_eidx,
                            )
                            pos = np
                            continue
            break
        nr = _parse_non_app_dag(line, pos, end, target, stop_on_decl)
        if nr < 0:
            return nr
        pos = nr >> 1
        if nr & 1:
            return pos
        dag_nodes = dag.nodes
        dag_cap = dag.cap
    return pos if pos >= end else ~pos


@always_inline
def _prescan_record2(target, rc_data, rc_len, rc_cap, eidx, a, b):
    if (eidx == rc_len and eidx < rc_cap
            and r_uint(a) < r_uint(rc_len)
            and r_uint(b) < r_uint(rc_len)):
        rc_len = eidx + 1
        c1 = rffi.cast(lltype.Signed, rc_data[a])
        rc_data[a] = rffi.cast(rffi.UCHAR, c1 + (1 if c1 < _RC_SAT else 0))
        c2 = rffi.cast(lltype.Signed, rc_data[b])
        rc_data[b] = rffi.cast(rffi.UCHAR, c2 + (1 if c2 < _RC_SAT else 0))
        return rc_data, rc_len, rc_cap
    target.length = rc_len
    target._record2_slow(eidx, a, b)
    return target.data, target.length, target.cap


@dont_inline
def _parse_non_app_rc(line, pos, end, target, stop_on_decl):
    """Outlined run handler for non-`App` lines in `_parse_chunk_fast_rc_raw`
    (`lam`, `forallE`, and compact rare records), keeping the 73%-common `App`
    loop tiny and register-resident while amortizing call/shadowstack overhead
    across consecutive runs of `in`/`il`/`const`/`lam`/`forallE` lines.

    Returns ``pos << 1`` on hitting an `App` line or EOF, ``(pos << 1) | 1``
    when ``stop_on_decl`` stops after a declaration, or ``~pos`` (< 0) when
    general fallback parsing is needed."""
    counts = target._refcount
    assert counts is not None
    rc_data = counts.data
    exprs = target.exprs
    exprs_len = len(exprs)
    names = target.names
    while pos + 8 <= end:
        w0 = _load_u64(line, pos)
        if w0 == _W8_APP_0:
            return pos << 1
        w6 = w0 & _MASK48
        is_binder = 0
        eidx = -1
        q = -1
        if w6 == _W6_IE:
            eidx, q = _read_uint_swar(line, pos + 6, end)
            if (eidx >= 0 and q + 22 <= end
                    and _load_u64(line, q) == _W8_LAM_0
                    and _load_u64(line, q + 8) == _W8_LAM_1
                    and _load_u64(line, q + 14) == _W8_LAM_2):
                q += 22
                is_binder = 1
        elif w0 == _W8_FORALL_0:
            if (pos + 26 <= end
                    and _load_u64(line, pos + 8) == _W8_FORALL_1
                    and _load_u64(line, pos + 16) == _W8_FORALL_2
                    and _load_u16(line, pos + 24) == _W2_COL_Q):
                q = pos + 26
                is_binder = 2
            else:
                return ~pos
        if is_binder != 0:
            bcode, q = _match_binfo_at(line, q, end)
            if bcode >= 0:
                body_eidx, name_idx, type_eidx, q = _match_binder_fields_swar(
                    line, q, end,
                )
                if q >= 0:
                    if is_binder == 1:
                        np = _match_close2_eol(line, q, end)
                    else:
                        eidx, np = _match_close_ie_eol_swar(line, q, end)
                    if np >= 0:
                        bname = target.get_name(name_idx)
                        type_expr = _ref_expr_rc(
                            exprs, exprs_len, rc_data, type_eidx,
                        )
                        body_expr = _ref_expr_rc(
                            exprs, exprs_len, rc_data, body_eidx,
                        )
                        if r_uint(eidx) < r_uint(exprs_len):
                            assert eidx >= 0
                            c = rffi.cast(lltype.Signed, rc_data[eidx])
                            if c != 0:
                                sbit = 0 if c == 1 else objects._SHARED_BIT
                                if is_binder == 1:
                                    exprs[eidx] = objects._mk_lambda_flat(
                                        bname, bcode, type_expr, body_expr, sbit,
                                    )
                                else:
                                    exprs[eidx] = objects._mk_forall_flat(
                                        bname, bcode, type_expr, body_expr, sbit,
                                    )
                        else:
                            if is_binder == 1:
                                _reg_lam_slow(
                                    target, eidx, bname, bcode,
                                    type_expr, body_expr,
                                )
                            else:
                                _reg_forall_slow(
                                    target, eidx, bname, bcode,
                                    type_expr, body_expr,
                                )
                            exprs = target.exprs
                            exprs_len = len(exprs)
                        pos = np
                        continue
            if is_binder == 2:
                return ~pos
        rr = _try_parse_compact_rare(line, pos, end, target)
        if rr >= 0:
            pos = rr >> 1
            exprs = target.exprs
            exprs_len = len(exprs)
            names = target.names
            if (rr & 1) and stop_on_decl:
                return (pos << 1) | 1
            continue
        return ~pos
    return (pos << 1) if pos >= end else ~pos


@dont_inline
def _prescan_non_app_raw(line, pos, end, target):
    """Outlined run handler for non-`App` lines in `_prescan_chunk_fast_raw`
    (`lam`, `forallE`, `in`/`il` skip, and compact rare records), keeping the
    73%-common `App` prescan loop tiny and register-resident."""
    rc_data = target.data
    rc_len = target.length
    rc_cap = target.cap
    while pos + 8 <= end:
        w0 = _load_u64(line, pos)
        if w0 == _W8_APP_0:
            target.length = rc_len
            return pos
        w6 = w0 & _MASK48
        is_binder = 0
        eidx = -1
        q = -1
        if w6 == _W6_IE:
            eidx, q = _read_uint_swar(line, pos + 6, end)
            if (eidx >= 0 and q + 22 <= end
                    and _load_u64(line, q) == _W8_LAM_0
                    and _load_u64(line, q + 8) == _W8_LAM_1
                    and _load_u64(line, q + 14) == _W8_LAM_2):
                q += 22
                is_binder = 1
        elif w0 == _W8_FORALL_0:
            if (pos + 26 <= end
                    and _load_u64(line, pos + 8) == _W8_FORALL_1
                    and _load_u64(line, pos + 16) == _W8_FORALL_2
                    and _load_u16(line, pos + 24) == _W2_COL_Q):
                q = pos + 26
                is_binder = 2
            else:
                target.length = rc_len
                return ~pos
        elif w6 == _W6_IN or w6 == _W6_IL:
            pos = _find_nl(line, pos + 6, end)
            continue
        if is_binder != 0:
            bcode, q = _match_binfo_at(line, q, end)
            if bcode >= 0:
                body_eidx, name_idx, type_eidx, q = (
                    _match_binder_fields_prescan_swar(line, q, end)
                )
                if q >= 0:
                    if is_binder == 1:
                        np = _match_close2_eol(line, q, end)
                    else:
                        eidx, np = _match_close_ie_eol_swar(line, q, end)
                    if np >= 0:
                        rc_data, rc_len, rc_cap = _prescan_record2(
                            target, rc_data, rc_len, rc_cap,
                            eidx, type_eidx, body_eidx,
                        )
                        pos = np
                        continue
            if is_binder == 2:
                target.length = rc_len
                return ~pos
        target.length = rc_len
        np = _try_prescan_compact_rare(line, pos, end, target)
        rc_data = target.data
        rc_len = target.length
        rc_cap = target.cap
        if np >= 0:
            pos = np
            continue
        return ~pos
    target.length = rc_len
    return pos if pos >= end else ~pos


@dont_inline
def _parse_chunk_tail_rc(line, pos, end, target, stop_on_decl):
    """Bounded tail/CRLF fallback for `_parse_chunk_fast_rc_raw` when fewer
    than 64 bytes remain or an `App` line uses CRLF / >=11-digit indices."""
    counts = target._refcount
    assert counts is not None
    rc_data = counts.data
    exprs = target.exprs
    exprs_len = len(exprs)
    while pos < end:
        if pos + 8 > end:
            break
        w0 = _load_u64(line, pos)
        if w0 == _W8_APP_0:
            if pos + 14 <= end and _load_u64(line, pos + 6) == _W8_APP_1:
                arg_eidx, q = _read_uint_swar(line, pos + 14, end)
                if (arg_eidx >= 0 and q + 8 <= end
                        and (_load_u64(line, q) & _MASK48) == _W6_FN):
                    fn_eidx, q = _read_uint_swar(line, q + 6, end)
                    if fn_eidx >= 0:
                        eidx, np = _match_close_ie_eol_swar(line, q, end)
                        if np >= 0:
                            fn_expr = _ref_expr_rc(
                                exprs, exprs_len, rc_data, fn_eidx,
                            )
                            arg_expr = _ref_expr_rc(
                                exprs, exprs_len, rc_data, arg_eidx,
                            )
                            if r_uint(eidx) < r_uint(exprs_len):
                                assert eidx >= 0
                                c = rffi.cast(lltype.Signed, rc_data[eidx])
                                if c != 0:
                                    exprs[eidx] = objects.App(
                                        fn_expr, arg_expr,
                                        0 if c == 1 else objects._SHARED_BIT,
                                    )
                            else:
                                _reg_app_slow(target, eidx, fn_expr, arg_expr)
                                exprs = target.exprs
                                exprs_len = len(exprs)
                            pos = np
                            continue
            break
        nr = _parse_non_app_rc(line, pos, end, target, stop_on_decl)
        if nr < 0:
            return nr
        pos = nr >> 1
        if nr & 1:
            return pos
        exprs = target.exprs
        exprs_len = len(exprs)
    return pos if pos >= end else ~pos


@dont_inline
def _prescan_chunk_tail_raw(line, pos, end, target):
    """Bounded tail/CRLF fallback for `_prescan_chunk_fast_raw` when fewer
    than 64 bytes remain or an `App` line uses CRLF / >=11-digit indices."""
    rc_data = target.data
    rc_len = target.length
    rc_cap = target.cap
    while pos < end:
        if pos + 8 > end:
            break
        w0 = _load_u64(line, pos)
        if w0 == _W8_APP_0:
            if pos + 14 <= end and _load_u64(line, pos + 6) == _W8_APP_1:
                arg_eidx, q = _read_uint_swar(line, pos + 14, end)
                if (arg_eidx >= 0 and q + 8 <= end
                        and (_load_u64(line, q) & _MASK48) == _W6_FN):
                    fn_eidx, q = _read_uint_swar(line, q + 6, end)
                    if fn_eidx >= 0:
                        eidx, np = _match_close_ie_eol_swar(line, q, end)
                        if np >= 0:
                            rc_data, rc_len, rc_cap = _prescan_record2(
                                target, rc_data, rc_len, rc_cap,
                                eidx, fn_eidx, arg_eidx,
                            )
                            pos = np
                            continue
            break
        target.length = rc_len
        res = _prescan_non_app_raw(line, pos, end, target)
        if res < 0:
            return res
        pos = res
        rc_data = target.data
        rc_len = target.length
        rc_cap = target.cap
    target.length = rc_len
    return pos if pos >= end else ~pos


def _make_chunk_fast(mode):
    """Import-time factory generating the 3 monomorphic hot SWAR chunk loops:
    ``_parse_chunk_fast_rc_raw`` (hoisted refcount registers),
    ``_parse_chunk_fast_raw`` (plain / scanning), and
    ``_prescan_chunk_fast_raw`` (refcount pre-scanner)."""
    is_rc = mode == _CHUNK_RC
    is_plain = mode == _CHUNK_PLAIN
    is_prescan = mode == _CHUNK_PRESCAN
    is_dag = mode == _CHUNK_DAG
    is_prescan_dag = mode == _CHUNK_PRESCAN_DAG

    def _chunk_fast(line, pos, end, target, stop_on_decl=False):
        if not _USE_FAST_WORDS:
            return ~pos
        if is_plain:
            if target._refcount is not None and not target._scanning:
                if target.dag is not None:
                    return _parse_chunk_fast_dag_raw(
                        line, pos, end, target, stop_on_decl,
                    )
                return _parse_chunk_fast_rc_raw(
                    line, pos, end, target, stop_on_decl,
                )
        if is_rc:
            counts = target._refcount
            assert counts is not None
            rc_data = counts.data
            exprs = target.exprs
            exprs_len = len(exprs)
        if is_dag:
            counts = target._refcount
            assert counts is not None
            rc_data = counts.data
            rc_len = counts.length
            dag = target.dag
            assert dag is not None
            dag_nodes = dag.nodes
            dag_cap = dag.cap
        if is_prescan or is_prescan_dag:
            rc_data = target.data
            rc_len = target.length
            rc_cap = target.cap
        if is_prescan_dag:
            dag_nodes = target.nodes
            dag_cap = target.nodes_cap
        if is_rc or is_prescan or is_dag or is_prescan_dag:
            # Unchecked fast loop: any valid compact LF `App` line with <= 10-digit
            # indices accesses strictly < pos + 59 bytes (< pos + 64 <= end),
            # collapsing 9 bounds checks and 41 EOL instructions into 1+3.
            while pos + 64 <= end:
                w0 = _load_u64(line, pos)
                if w0 == _W8_APP_0:
                    if _load_u64(line, pos + 6) == _W8_APP_1:
                        arg_eidx, q = _read_uint_swar_u64(line, pos + 14)
                        if (arg_eidx >= 0
                                and (_load_u64(line, q) & _MASK48) == _W6_FN):
                            fn_eidx, q = _read_uint_swar_u64(line, q + 6)
                            if (fn_eidx >= 0
                                    and (_load_u64(line, q) & _MASK56) == _W7_IE):
                                eidx, q = _read_uint_swar_u64(line, q + 7)
                                if (eidx >= 0
                                        and _load_u16(line, q) == _W2_CLOSE_NL):
                                    if is_prescan:
                                        rc_data, rc_len, rc_cap = _prescan_record2(
                                            target, rc_data, rc_len, rc_cap,
                                            eidx, fn_eidx, arg_eidx,
                                        )
                                    elif is_prescan_dag:
                                        rc_data, rc_len, rc_cap = _prescan_record2(
                                            target, rc_data, rc_len, rc_cap,
                                            eidx, fn_eidx, arg_eidx,
                                        )
                                        _pdag_write_node(
                                            dag_nodes, dag_cap, eidx,
                                            objects.DAG_APP, fn_eidx, arg_eidx,
                                        )
                                    elif is_dag:
                                        _dag_record_app(
                                            dag_nodes, dag_cap, rc_data, rc_len,
                                            eidx, fn_eidx, arg_eidx,
                                        )
                                    else:
                                        fn_expr = _ref_expr_rc(
                                            exprs, exprs_len, rc_data, fn_eidx,
                                        )
                                        arg_expr = _ref_expr_rc(
                                            exprs, exprs_len, rc_data, arg_eidx,
                                        )
                                        if r_uint(eidx) < r_uint(exprs_len):
                                            assert eidx >= 0
                                            c = rffi.cast(lltype.Signed, rc_data[eidx])
                                            if c != 0:
                                                exprs[eidx] = objects.App(
                                                    fn_expr, arg_expr,
                                                    0 if c == 1 else objects._SHARED_BIT,
                                                )
                                        else:
                                            _reg_app_slow(target, eidx, fn_expr, arg_expr)
                                            exprs = target.exprs
                                            exprs_len = len(exprs)
                                    pos = q + 2
                                    continue
                    break
                if is_rc:
                    nr = _parse_non_app_rc(line, pos, end, target, stop_on_decl)
                    if nr < 0:
                        return nr
                    pos = nr >> 1
                    if nr & 1:
                        return pos
                    exprs = target.exprs
                    exprs_len = len(exprs)
                elif is_dag:
                    nr = _parse_non_app_dag(line, pos, end, target, stop_on_decl)
                    if nr < 0:
                        return nr
                    pos = nr >> 1
                    if nr & 1:
                        return pos
                    dag_nodes = dag.nodes
                    dag_cap = dag.cap
                elif is_prescan_dag:
                    target.length = rc_len
                    res = _prescan_dag_non_app_raw(line, pos, end, target)
                    if res < 0:
                        return res
                    pos = res
                    rc_data = target.data
                    rc_len = target.length
                    rc_cap = target.cap
                else:
                    target.length = rc_len
                    res = _prescan_non_app_raw(line, pos, end, target)
                    if res < 0:
                        return res
                    pos = res
                    rc_data = target.data
                    rc_len = target.length
                    rc_cap = target.cap
            if is_prescan or is_prescan_dag:
                target.length = rc_len
            if pos >= end:
                return pos
            if is_rc:
                return _parse_chunk_tail_rc(line, pos, end, target, stop_on_decl)
            if is_dag:
                return _parse_chunk_tail_dag(line, pos, end, target, stop_on_decl)
            if is_prescan_dag:
                return _prescan_dag_chunk_tail_raw(line, pos, end, target)
            return _prescan_chunk_tail_raw(line, pos, end, target)
        while pos < end:
            if pos + 8 > end:
                break
            w0 = _load_u64(line, pos)
            if w0 == _W8_APP_0:
                # {"app":{"arg":A,"fn":F},"ie":E}  (~73% of all lines)
                if pos + 14 <= end and _load_u64(line, pos + 6) == _W8_APP_1:
                    arg_eidx, q = _read_uint_swar(line, pos + 14, end)
                    if (arg_eidx >= 0 and q + 8 <= end
                            and (_load_u64(line, q) & _MASK48) == _W6_FN):
                        fn_eidx, q = _read_uint_swar(line, q + 6, end)
                        if fn_eidx >= 0:
                            eidx, np = _match_close_ie_eol_swar(line, q, end)
                            if np >= 0:
                                target.register_expr(
                                    eidx,
                                    objects.App(
                                        target.ref_expr(fn_eidx),
                                        target.ref_expr(arg_eidx),
                                    ),
                                )
                                pos = np
                                continue
                break
            w6 = w0 & _MASK48
            if w6 == _W6_IE:
                # {"ie":E,"lam":{"binderInfo":"...","body":B,"name":N,"type":T}}
                eidx, q = _read_uint_swar(line, pos + 6, end)
                if (eidx >= 0 and q + 22 <= end
                        and _load_u64(line, q) == _W8_LAM_0
                        and _load_u64(line, q + 8) == _W8_LAM_1
                        and _load_u64(line, q + 14) == _W8_LAM_2):
                    bcode, q = _match_binfo_at(line, q + 22, end)
                    if bcode >= 0:
                        body_eidx, name_idx, type_eidx, q = (
                            _match_binder_fields_swar(line, q, end)
                        )
                        if q >= 0:
                            np = _match_close2_eol(line, q, end)
                            if np >= 0:
                                target.register_expr(
                                    eidx,
                                    objects._mk_lambda_flat(
                                        target.get_name(name_idx),
                                        bcode,
                                        target.ref_expr(type_eidx),
                                        target.ref_expr(body_eidx),
                                    ),
                                )
                                pos = np
                                continue
            elif w0 == _W8_FORALL_0:
                # {"forallE":{"binderInfo":"...","body":B,"name":N,"type":T},"ie":E}
                if (pos + 26 <= end
                        and _load_u64(line, pos + 8) == _W8_FORALL_1
                        and _load_u64(line, pos + 16) == _W8_FORALL_2
                        and _load_u16(line, pos + 24) == _W2_COL_Q):
                    bcode, q = _match_binfo_at(line, pos + 26, end)
                    if bcode >= 0:
                        body_eidx, name_idx, type_eidx, q = (
                            _match_binder_fields_swar(line, q, end)
                        )
                        if q >= 0:
                            eidx, np = _match_close_ie_eol_swar(line, q, end)
                            if np >= 0:
                                target.register_expr(
                                    eidx,
                                    objects._mk_forall_flat(
                                        target.get_name(name_idx),
                                        bcode,
                                        target.ref_expr(type_eidx),
                                        target.ref_expr(body_eidx),
                                    ),
                                )
                                pos = np
                                continue
                break
            rr = _try_parse_compact_rare(line, pos, end, target)
            if rr >= 0:
                pos = rr >> 1
                if (rr & 1) and stop_on_decl:
                    return pos
                continue
            break
        return pos if pos >= end else ~pos

    if is_rc:
        _chunk_fast.__name__ = "_parse_chunk_fast_rc_raw"
    elif is_dag:
        _chunk_fast.__name__ = "_parse_chunk_fast_dag_raw"
    elif is_plain:
        _chunk_fast.__name__ = "_parse_chunk_fast_raw"
    elif is_prescan_dag:
        _chunk_fast.__name__ = "_prescan_dag_chunk_fast_raw"
    else:
        _chunk_fast.__name__ = "_prescan_chunk_fast_raw"
    return _chunk_fast


_parse_chunk_fast_rc_raw = _make_chunk_fast(_CHUNK_RC)
_parse_chunk_fast_dag_raw = _make_chunk_fast(_CHUNK_DAG)
_parse_chunk_fast_raw = _make_chunk_fast(_CHUNK_PLAIN)
_prescan_chunk_fast_raw = _make_chunk_fast(_CHUNK_PRESCAN)
_prescan_dag_chunk_fast_raw = _make_chunk_fast(_CHUNK_PRESCAN_DAG)


def _parse_chunk_fast(line, pos, end, target, stop_on_decl=False):
    if not _USE_FAST_WORDS:
        return ~pos
    assert line is not None
    if not we_are_translated():
        return _parse_chunk_fast_raw(line, pos, end, target, stop_on_decl)
    with rffi.scoped_nonmovingbuffer(line) as buf:
        return _parse_chunk_fast_raw(buf, pos, end, target, stop_on_decl)


def _prescan_chunk_fast(line, pos, end, target):
    if not _USE_FAST_WORDS:
        return ~pos
    assert line is not None
    if not we_are_translated():
        return _prescan_chunk_fast_raw(line, pos, end, target)
    with rffi.scoped_nonmovingbuffer(line) as buf:
        return _prescan_chunk_fast_raw(buf, pos, end, target)
