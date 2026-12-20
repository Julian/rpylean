"""
Word-at-a-time (SWAR) constants and low-level integer/string/EOL/binder/array
parsing primitives for compact lean4export NDJSON streams.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rarithmetic import r_uint

from rpylean._objects import _decls, _exprs
from rpylean._rlib.rraw import (
    load_u8 as _load_u8,
    load_u16 as _load_u16,
    load_u32 as _load_u32,
    load_u64 as _load_u64,
)
from rpylean._rlib.rswar import (  # noqa: F401
    MASK48 as _MASK48,
    MASK56 as _MASK56,
    USE_FAST_WORDS as _USE_FAST_WORDS,
    at_eol_pos as _at_eol_pos,
    find_nl as _find_nl,
    pack_word as _w,
    read_uint as _read_uint,
    read_uint_u64 as _read_uint_swar_u64,
    rfind_nl as _rfind_nl,
    scan_plain_str as _scan_plain_str,
    skip_uint as _skip_uint,
)

# ---- SWAR word-at-a-time compact record parsing & prescanning ------------

_w2 = _w4 = _w6 = _w8 = _w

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
    elif (w == _W8_BINFO_STR0 and p + 15 <= end
            and _load_u64(line, p + 7) == _W8_BINFO_INST1):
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
def _match_app_bounded(line, pos, end):
    """Match ``{"app":{"arg":A,"fn":F},"ie":E}\\n`` with bounds checks.
    Returns ``(arg_eidx, fn_eidx, eidx, next_pos)`` or ``(pos, -1, -1, -1)``."""
    if pos + 14 <= end and _load_u64(line, pos + 6) == _W8_APP_1:
        arg_eidx, q = _read_uint(line, pos + 14, end)
        if (arg_eidx >= 0 and q + 8 <= end
                and (_load_u64(line, q) & _MASK48) == _W6_FN):
            fn_eidx, q = _read_uint(line, q + 6, end)
            if fn_eidx >= 0:
                eidx, np = _match_close_ie_eol(line, q, end)
                if np >= 0:
                    return arg_eidx, fn_eidx, eidx, np
    return pos, -1, -1, -1


def _make_match_binder(prescan):
    """Generate `_match_binder_swar` (reads ``name``) and
    `_match_binder_prescan_swar` (skips ``name`` digits) for canonical
    compact `lam` / `forallE` lines."""

    @always_inline
    def _match(line, pos, end, w0):
        w6 = w0 & _MASK48
        is_lam = 0
        eidx = -1
        q = -1
        if w6 == _W6_IE:
            eidx, q = _read_uint(line, pos + 6, end)
            if (eidx >= 0 and q + 22 <= end
                    and _load_u64(line, q) == _W8_LAM_0
                    and _load_u64(line, q + 8) == _W8_LAM_1
                    and _load_u64(line, q + 14) == _W8_LAM_2):
                q += 22
                is_lam = 1
            else:
                return pos, -1, -1, -1, -1, -1, -1
        elif w0 == _W8_FORALL_0:
            if (pos + 26 <= end
                    and _load_u64(line, pos + 8) == _W8_FORALL_1
                    and _load_u64(line, pos + 16) == _W8_FORALL_2
                    and _load_u16(line, pos + 24) == _W2_COL_Q):
                q = pos + 26
            else:
                return pos, -1, -1, -1, -1, -1, -1
        else:
            return pos, -1, -1, -1, -1, -1, -1
        bcode, q = _match_binfo_at(line, q, end)
        if bcode >= 0 and q + 8 <= end and _load_u64(line, q) == _W8_BODY:
            body_eidx, q = _read_uint(line, q + 8, end)
            if body_eidx >= 0 and q + 8 <= end and _load_u64(line, q) == _W8_NAME:
                if prescan:
                    q = _skip_uint(line, q + 8, end)
                    name_idx = 0
                else:
                    name_idx, q = _read_uint(line, q + 8, end)
                if (q >= 0 and name_idx >= 0 and q + 8 <= end
                        and _load_u64(line, q) == _W8_TYPE):
                    type_eidx, q = _read_uint(line, q + 8, end)
                    if type_eidx >= 0:
                        if is_lam:
                            np = _match_close2_eol(line, q, end)
                        else:
                            eidx, np = _match_close_ie_eol(line, q, end)
                        if np >= 0:
                            return (
                                np, is_lam, eidx, bcode,
                                name_idx, type_eidx, body_eidx,
                            )
        return pos, -1, -1, -1, -1, -1, -1

    _match.__name__ = (
        "_match_binder_prescan_swar"
        if prescan else "_match_binder_swar"
    )
    return _match


_match_binder_swar = _make_match_binder(False)
_match_binder_prescan_swar = _make_match_binder(True)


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
