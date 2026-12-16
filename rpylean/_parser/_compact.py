"""
Compact NDJSON hot-record parsers (`in`, `const`, `letE`, `proj`, `def`, `thm`)
for lean4export streams. Rare records (`il`, `bvar`, `sort`, `natVal`, `strVal`,
`opaque`, `axiom`, `quot`, `inductive`) fall through to `_general.py` /
`_prescan.py`. Used by the SWAR chunk drivers in `_swar.py` and `_swar_dag.py`.
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
)

from rpylean import objects
from rpylean._parser._refcount import (
    _get_level,
)
from rpylean._parser._swar_ops import (
    _MASK48,
    _W2_CLOSE2,
    _W4_AFE_Q,
    _W4_ALL_0,
    _W4_ALL_1,
    _W4_H_REG_1,
    _W4_IN_NUM_1,
    _W4_PRE_0,
    _W4_PRE_1,
    _W4_SAF_1,
    _W4_SAFE,
    _W4_STRUCT_1,
    _W4_TNAME_1,
    _W4_UNSA,
    _W4_US_0,
    _W4_US_1,
    _W6_IE,
    _W6_IN,
    _W8_CLPAR_0,
    _W8_CLPAR_1,
    _W8_CONST_0,
    _W8_CONST_1,
    _W8_DEF_0,
    _W8_H_ABBREV,
    _W8_H_OPAQUE,
    _W8_H_REG_0,
    _W8_HINTS_0,
    _W8_IN_NUM_0,
    _W8_IN_STR_0,
    _W8_IN_STR_1,
    _W8_IN_STR_2,
    _W8_LETE_0,
    _W8_LETE_1,
    _W8_LPAR_0,
    _W8_LPAR_1,
    _W8_NAME,
    _W8_NDEP_0,
    _W8_NDEP_F,
    _W8_NDEP_T,
    _W8_PARTIAL,
    _W8_PROJ_0,
    _W8_PROJ_1,
    _W8_SAF_0,
    _W8_STRUCT_0,
    _W8_THM_0,
    _W8_TNAME_0,
    _at_eol_pos,
    _match_close2_eol,
    _match_close_ie_eol,
    _match_type_value_eol,
    _read_level_names,
    _read_uint,
    _scan_plain_str,
    _skip_optional_all,
    _skip_uint,
    _skip_uint_array,
)
from rpylean._rlib.rraw import (
    load_u8 as _load_u8,
    load_u16 as _load_u16,
    load_u32 as _load_u32,
    load_u64 as _load_u64,
    slice_buf as _slice_buf,
)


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


def _make_compact_in(is_parallel):
    """Import-time factory generating `_parse_compact_in` (into
    `EnvironmentBuilder`) and `_prescan_dag_in_raw` (into `ParallelDagTarget`)."""

    @always_inline
    def _compact_in(line, pos, end, target):
        # {"in":N,"str":{"pre":P,"str":"..."}} or {"in":N,"num":{"i":I,"pre":P}}
        nidx, q = _read_uint(line, pos + 6, end)
        if is_parallel:
            if nidx <= 0 or nidx >= target.names_cap or q + 12 > end:
                return -1
        else:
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
                        slen = q - s
                        if is_parallel:
                            if target.try_set_name_str(nidx, pre, line, s, slen):
                                return np
                        else:
                            fn = target.flat_names
                            if (fn is not None and not fn._str_mmap
                                    and nidx > 0 and slen < 0x10000000):
                                fn.set_str(nidx, pre, line, s, slen)
                            else:
                                target.register_name(
                                    nidx,
                                    target.get_name(pre).child(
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
                        if is_parallel:
                            target.set_name_num(nidx, pre, id_val)
                            return np
                        fn = target.flat_names
                        if fn is not None and nidx > 0:
                            fn.set_num(nidx, pre, id_val)
                        else:
                            target.register_name(
                                nidx,
                                target.get_name(pre).num_child_int(id_val),
                            )
                        return np << 1
        return -1

    _compact_in.__name__ = (
        "_prescan_dag_in_raw" if is_parallel else "_parse_compact_in"
    )
    return _compact_in


_parse_compact_in = _make_compact_in(False)
_prescan_dag_in_raw = _make_compact_in(True)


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
                    level_idxs = None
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
                                level_idxs = [l0, l1]
                                while True:
                                    lidx, q = _read_uint(line, q, end)
                                    if lidx < 0 or q >= end:
                                        return -1
                                    level_idxs.append(lidx)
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
                        dag = target.dag
                        assert dag is not None
                        target.get_name(nidx)
                        sbit = target._dag_sbit(eidx)
                        if nlev == 0:
                            if sbit >= 0:
                                dag.set_const0(
                                    dag.slot_for_ie(eidx), nidx, sbit,
                                )
                        elif nlev == 1:
                            lv0 = _get_level(target.levels, l0)
                            if sbit >= 0:
                                dag.set_const1(
                                    dag.slot_for_ie(eidx), nidx, l0,
                                    lv0.has_param, sbit,
                                )
                        elif nlev == 2:
                            lv0 = _get_level(target.levels, l0)
                            lv1 = _get_level(target.levels, l1)
                            if sbit >= 0:
                                dag.set_const2(
                                    dag.slot_for_ie(eidx), nidx, l0, l1,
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
                                    dag.slot_for_ie(eidx), nidx,
                                    level_idxs, has_lp, sbit,
                                )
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
                            decl = target.get_name(name_idx).theorem(
                                levels=levels,
                                type=None,
                                value=None,
                                value_id=target.ref_dag_id(value_eidx),
                                type_id=target.ref_live_dag_id(type_eidx),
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
                                target.check_name_exists(name_idx)
                                t_nid = target.ref_dag_id(type_eidx)
                                v_nid = target.ref_dag_id(value_eidx)
                                b_nid = target.ref_dag_id(body_eidx)
                                sbit = target._dag_sbit(eidx)
                                if sbit >= 0:
                                    dag = target.dag
                                    assert dag is not None
                                    dag.set_let(
                                        dag.slot_for_ie(eidx), name_idx,
                                        t_nid, v_nid, b_nid, sbit,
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
                                    target.get_name(tname_idx)
                                    s_nid = target.ref_dag_id(struct_eidx)
                                    sbit = target._dag_sbit(eidx)
                                    if sbit >= 0:
                                        dag = target.dag
                                        assert dag is not None
                                        dag.set_proj(
                                            dag.slot_for_ie(eidx),
                                            tname_idx, idx, s_nid, sbit,
                                        )
                                    return np << 1
                return -1
            return -1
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
            decl = target.get_name(name_idx).definition(
                levels=levels,
                type=None,
                value=None,
                hint=hint,
                safety=safety,
                all=all_names,
                value_id=target.ref_live_dag_id(value_eidx),
                type_id=target.ref_live_dag_id(type_eidx),
            )
            target.register_declaration(decl)
            return (np << 1) | 1
        return -1

    _compact_rare.__name__ = (
        "_try_prescan_compact_rare" if prescan else "_try_parse_compact_rare"
    )
    return _compact_rare


_try_parse_compact_rare = _make_compact_rare(False)
_try_prescan_compact_rare = _make_compact_rare(True)
