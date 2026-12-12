"""
Parallel `FlatDAG` prescanning helpers (`_pdag_write_node`,
`_prescan_dag_in_raw`, `_prescan_dag_non_app_raw`, `_prescan_dag_chunk_tail_raw`).
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects import _dag, _exprs
from rpylean._parser._refcount import _PrescanOverflow, _RC_SAT
from rpylean._parser._swar_ops import (
    _MASK48,
    _W2_CLOSE2,
    _W2_COLON,
    _W2_COL_Q,
    _W4_BVAR_IE0,
    _W4_IN_NUM_1,
    _W4_PRE_0,
    _W4_PRE_1,
    _W4_US_0,
    _W4_US_1,
    _W6_FN,
    _W6_IE,
    _W6_IL,
    _W6_IN,
    _W8_APP_0,
    _W8_APP_1,
    _W8_BVAR_0,
    _W8_CONST_0,
    _W8_CONST_1,
    _W8_FORALL_0,
    _W8_FORALL_1,
    _W8_FORALL_2,
    _W8_IN_NUM_0,
    _W8_IN_STR_0,
    _W8_IN_STR_1,
    _W8_IN_STR_2,
    _W8_LAM_0,
    _W8_LAM_1,
    _W8_LAM_2,
    _W8_SORT,
    _at_eol_pos,
    _find_nl,
    _match_binder_fields_prescan_swar,
    _match_binfo_at,
    _match_close2_eol,
    _match_close_ie_eol,
    _match_close_ie_eol_swar,
    _read_uint,
    _read_uint_swar,
)
from rpylean._rlib.rraw import (
    load_u8 as _load_u8,
    load_u16 as _load_u16,
    load_u32 as _load_u32,
    load_u64 as _load_u64,
)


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


def _scan_plain_str(line, start, end):
    p = start
    while p < end:
        c = _load_u8(line, p)
        if c == 34:
            return p
        if c == 92 or c < 0x20:
            return -1
        p += 1
    return -1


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
def _prescan_dag_non_app_raw(line, pos, end, target, try_rare):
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
                                _dag.DAG_SORT, lidx, 0,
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
            if (0 <= bidx < _exprs._LOOSE_MASK and bq + 6 <= end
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
                            _dag.DAG_BVAR, bidx, 0,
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
                                _dag.DAG_CONST, nidx, 0,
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
                                    _dag.DAG_CONST | (1 << _dag.DAG_SUB_SHIFT),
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
                        tag = _dag.DAG_LAM if is_binder == 1 else _dag.DAG_FORALL
                        _pdag_write_node(
                            dag_nodes, dag_cap, eidx,
                            tag | (bcode << _dag.DAG_SUB_SHIFT),
                            type_eidx, body_eidx,
                        )
                        pos = np
                        continue
            if is_binder == 2:
                target.length = rc_len
                return ~pos
        target.length = rc_len
        np = try_rare(line, pos, end, target)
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
def _prescan_dag_chunk_tail_raw(line, pos, end, target, try_rare):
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
                                _dag.DAG_APP, fn_eidx, arg_eidx,
                            )
                            pos = np
                            continue
            break
        target.length = rc_len
        res = _prescan_dag_non_app_raw(line, pos, end, target, try_rare)
        if res < 0:
            return res
        pos = res
        rc_data = target.data
        rc_len = target.length
        rc_cap = target.cap
    target.length = rc_len
    return pos if pos >= end else ~pos
