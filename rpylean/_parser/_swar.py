"""
Word-at-a-time (SWAR) compact NDJSON record parser and chunk drivers for
lean4export streams (low-level primitives live in `_swar_ops.py`; parallel
FlatDAG prescanning helpers live in `_swar_dag.py`).
"""

from rpython.rlib.objectmodel import (
    always_inline, dont_inline, we_are_translated,
)
from rpython.rlib.rarithmetic import intmask, r_uint
from rpython.rlib.rbigint import rbigint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean import objects
from rpylean._parser._refcount import (
    _PrescanOverflow,
    _RC_SAT,
    _get_level,
    _get_name,
    _raise_bad_index,
)
from rpylean._parser._swar_dag import (  # noqa: F401
    _pdag_write_node,
    _prescan_dag_chunk_tail_raw,
    _prescan_dag_in_raw,
    _prescan_dag_non_app_raw,
    _prescan_record2,
)
from rpylean._parser._swar_ops import *  # noqa: F401,F403
from rpylean._rlib.rraw import (
    load_u8 as _load_u8,
    load_u16 as _load_u16,
    load_u32 as _load_u32,
    load_u64 as _load_u64,
    slice_buf as _slice_buf,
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
                            dag = builder.dag
                            dag.set_lit(dag.slot_for_ie(eidx), lit, sbit)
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
                        dag = builder.dag
                        dag.set_sort(
                            dag.slot_for_ie(eidx), lidx, lvl.has_param, sbit,
                        )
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
                            dag = builder.dag
                            dag.set_lit(dag.slot_for_ie(eidx), lit, sbit)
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
                                    type_id=target.ref_live_dag_id(type_eidx),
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
                                    t_nid = target.ref_dag_id(type_eidx)
                                    v_nid = target.ref_dag_id(value_eidx)
                                    b_nid = target.ref_dag_id(body_eidx)
                                    sbit = target._dag_sbit(eidx)
                                    if sbit >= 0:
                                        dag = target.dag
                                        dag.set_let(
                                            dag.slot_for_ie(eidx), name_idx,
                                            t_nid, v_nid, b_nid, sbit,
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
                                        s_nid = target.ref_dag_id(struct_eidx)
                                        sbit = target._dag_sbit(eidx)
                                        if sbit >= 0:
                                            dag = target.dag
                                            dag.set_proj(
                                                dag.slot_for_ie(eidx),
                                                tname_idx, idx, s_nid, sbit,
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
                    value_id=target.ref_live_dag_id(value_eidx),
                    type_id=target.ref_live_dag_id(type_eidx),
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
                                            type_id=target.ref_live_dag_id(type_eidx),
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
                                dag = target.dag
                                dag.set_bvar(dag.slot_for_ie(eidx), bidx, sbit)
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
_CHUNK_DAG_COMPACT = 5


@always_inline
def _dag_record_app_plain(dag_nodes, dag_cap, rc_data, rc_len, eidx, fn_eidx, arg_eidx):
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


@always_inline
def _dag_resolve_child(dag, s_base, s_ie, rc_data, rc_len, eidx):
    if s_base == 0:
        return eidx
    if eidx >= s_ie:
        if r_uint(eidx) < r_uint(rc_len):
            rc_v = rffi.cast(lltype.Signed, rc_data[eidx])
            if 0 < rc_v < 255:
                rc_data[eidx] = rffi.cast(rffi.UCHAR, rc_v - 1)
        return s_base + (eidx - s_ie)
    return dag.lookup_old_ie(eidx)


@always_inline
def _dag_record_app(
    dag, dag_nodes, dag_cap, s_base, s_ie, rc_data, rc_len,
    eidx, fn_eidx, arg_eidx,
):
    fn_nid = _dag_resolve_child(dag, s_base, s_ie, rc_data, rc_len, fn_eidx)
    arg_nid = _dag_resolve_child(dag, s_base, s_ie, rc_data, rc_len, arg_eidx)
    if r_uint(fn_nid) >= r_uint(dag_cap):
        _raise_bad_index("expr", fn_eidx)
    if r_uint(arg_nid) >= r_uint(dag_cap):
        _raise_bad_index("expr", arg_eidx)
    fh = rffi.cast(lltype.Signed, dag_nodes[fn_nid * 3])
    if (fh & objects.DAG_TAG_MASK) == 0:
        _raise_bad_index("expr", fn_eidx)
    ah = rffi.cast(lltype.Signed, dag_nodes[arg_nid * 3])
    if (ah & objects.DAG_TAG_MASK) == 0:
        _raise_bad_index("expr", arg_eidx)
    if r_uint(eidx) < r_uint(rc_len):
        c = rffi.cast(lltype.Signed, rc_data[eidx])
        if c != 0:
            fl = fh >> objects.DAG_LBR_SHIFT
            al = ah >> objects.DAG_LBR_SHIFT
            lbr = fl if fl >= al else al
            sbit = 0 if c == 1 else objects.DAG_SHARED_BIT
            if s_base == 0:
                dst_nid = eidx
            elif eidx >= s_ie:
                if eidx >= dag.scratch_hi:
                    dag.scratch_hi = eidx + 1
                dst_nid = s_base + (eidx - s_ie)
            else:
                dst_nid = dag._alloc_live_for_old_ie(eidx)
            base = dst_nid * 3
            dag_nodes[base] = rffi.cast(
                rffi.UINT,
                objects.DAG_APP | ((fh | ah) & objects.DAG_LP_BIT)
                | sbit | (lbr << objects.DAG_LBR_SHIFT),
            )
            dag_nodes[base + 1] = rffi.cast(rffi.UINT, fn_nid)
            dag_nodes[base + 2] = rffi.cast(rffi.UINT, arg_nid)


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
    s_base = dag.scratch_base
    s_ie = dag.scratch_ie_base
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
                        type_nid = _dag_resolve_child(
                            dag, s_base, s_ie, rc_data, rc_len, type_eidx,
                        )
                        body_nid = _dag_resolve_child(
                            dag, s_base, s_ie, rc_data, rc_len, body_eidx,
                        )
                        if r_uint(type_nid) >= r_uint(dag_cap):
                            _raise_bad_index("expr", type_eidx)
                        if r_uint(body_nid) >= r_uint(dag_cap):
                            _raise_bad_index("expr", body_eidx)
                        th = rffi.cast(lltype.Signed, dag_nodes[type_nid * 3])
                        if (th & objects.DAG_TAG_MASK) == 0:
                            _raise_bad_index("expr", type_eidx)
                        bh = rffi.cast(lltype.Signed, dag_nodes[body_nid * 3])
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
                                dst_nid = dag.slot_for_ie(eidx)
                                base = dst_nid * 3
                                dag_nodes[base] = rffi.cast(
                                    rffi.UINT,
                                    tag | ((th | bh) & objects.DAG_LP_BIT)
                                    | sbit | ((bcode & objects.DAG_SUB_MASK)
                                              << objects.DAG_SUB_SHIFT)
                                    | (lbr << objects.DAG_LBR_SHIFT),
                                )
                                dag_nodes[base + 1] = rffi.cast(rffi.UINT, type_nid)
                                dag_nodes[base + 2] = rffi.cast(rffi.UINT, body_nid)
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
    s_base = dag.scratch_base
    s_ie = dag.scratch_ie_base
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
                                dag, dag_nodes, dag_cap, s_base, s_ie,
                                rc_data, rc_len, eidx, fn_eidx, arg_eidx,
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
    is_dag_compact = mode == _CHUNK_DAG_COMPACT
    is_prescan_dag = mode == _CHUNK_PRESCAN_DAG

    def _chunk_fast(line, pos, end, target, stop_on_decl=False):
        if not _USE_FAST_WORDS:
            return ~pos
        if is_plain:
            if target._refcount is not None and not target._scanning:
                if target.dag is not None:
                    if target.dag.compacting:
                        return _parse_chunk_fast_dag_compact_raw(
                            line, pos, end, target, stop_on_decl,
                        )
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
        if is_dag or is_dag_compact:
            counts = target._refcount
            assert counts is not None
            rc_data = counts.data
            rc_len = counts.length
            dag = target.dag
            assert dag is not None
            dag_nodes = dag.nodes
            dag_cap = dag.cap
        if is_dag_compact:
            s_base = dag.scratch_base
            s_ie = dag.scratch_ie_base
        if is_prescan or is_prescan_dag:
            rc_data = target.data
            rc_len = target.length
            rc_cap = target.cap
        if is_prescan_dag:
            dag_nodes = target.nodes
            dag_cap = target.nodes_cap
        if is_rc or is_prescan or is_dag or is_dag_compact or is_prescan_dag:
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
                                        _dag_record_app_plain(
                                            dag_nodes, dag_cap, rc_data, rc_len,
                                            eidx, fn_eidx, arg_eidx,
                                        )
                                    elif is_dag_compact:
                                        _dag_record_app(
                                            dag, dag_nodes, dag_cap, s_base,
                                            s_ie, rc_data, rc_len,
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
                elif is_dag or is_dag_compact:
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
                    res = _prescan_dag_non_app_raw(
                        line, pos, end, target, _try_prescan_compact_rare,
                    )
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
            if is_dag or is_dag_compact:
                return _parse_chunk_tail_dag(line, pos, end, target, stop_on_decl)
            if is_prescan_dag:
                return _prescan_dag_chunk_tail_raw(
                    line, pos, end, target, _try_prescan_compact_rare,
                )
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
    elif is_dag_compact:
        _chunk_fast.__name__ = "_parse_chunk_fast_dag_compact_raw"
    elif is_plain:
        _chunk_fast.__name__ = "_parse_chunk_fast_raw"
    elif is_prescan_dag:
        _chunk_fast.__name__ = "_prescan_dag_chunk_fast_raw"
    else:
        _chunk_fast.__name__ = "_prescan_chunk_fast_raw"
    return _chunk_fast


_parse_chunk_fast_rc_raw = _make_chunk_fast(_CHUNK_RC)
_parse_chunk_fast_dag_raw = _make_chunk_fast(_CHUNK_DAG)
_parse_chunk_fast_dag_compact_raw = _make_chunk_fast(_CHUNK_DAG_COMPACT)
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
