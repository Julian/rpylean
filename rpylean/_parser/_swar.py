"""
Word-at-a-time (SWAR) chunk drivers and `FlatDAG` ingestion loops for
lean4export streams (low-level primitives live in `_swar_ops.py`; compact
leaf/rare-record parsers live in `_compact.py`; parallel FlatDAG prescanning
helpers live in `_swar_dag.py`).
"""

from rpython.rlib.objectmodel import (
    always_inline, dont_inline, we_are_translated,
)
from rpython.rlib.rarithmetic import intmask, r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects import _dag, _exprs
from rpylean import objects
from rpylean._parser._compact import (  # noqa: F401
    _match_def_hint,
    _match_def_safety,
    _parse_compact_ie_leaf,
    _parse_compact_il,
    _parse_compact_in,
    _ref_expr_rc,
    _reg_app_slow,
    _reg_forall_slow,
    _reg_lam_slow,
    _scan_plain_str,
    _try_parse_compact_rare,
    _try_prescan_compact_rare,
)
from rpylean._parser._refcount import (
    _PrescanOverflow,
    _RC_SAT,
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
    if (fh & _dag.DAG_TAG_MASK) == 0:
        _raise_bad_index("expr", fn_eidx)
    ah = rffi.cast(lltype.Signed, dag_nodes[arg_eidx * 3])
    if (ah & _dag.DAG_TAG_MASK) == 0:
        _raise_bad_index("expr", arg_eidx)
    if r_uint(eidx) < r_uint(rc_len):
        c = rffi.cast(lltype.Signed, rc_data[eidx])
        if c != 0:
            fl = fh >> _dag.DAG_LBR_SHIFT
            al = ah >> _dag.DAG_LBR_SHIFT
            lbr = fl if fl >= al else al
            sbit = 0 if c == 1 else _dag.DAG_SHARED_BIT
            base = eidx * 3
            dag_nodes[base] = rffi.cast(
                rffi.UINT,
                _dag.DAG_APP | ((fh | ah) & _dag.DAG_LP_BIT)
                | sbit | (lbr << _dag.DAG_LBR_SHIFT),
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
    if (fh & _dag.DAG_TAG_MASK) == 0:
        _raise_bad_index("expr", fn_eidx)
    ah = rffi.cast(lltype.Signed, dag_nodes[arg_nid * 3])
    if (ah & _dag.DAG_TAG_MASK) == 0:
        _raise_bad_index("expr", arg_eidx)
    if r_uint(eidx) < r_uint(rc_len):
        c = rffi.cast(lltype.Signed, rc_data[eidx])
        if c != 0:
            fl = fh >> _dag.DAG_LBR_SHIFT
            al = ah >> _dag.DAG_LBR_SHIFT
            lbr = fl if fl >= al else al
            sbit = 0 if c == 1 else _dag.DAG_SHARED_BIT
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
                _dag.DAG_APP | ((fh | ah) & _dag.DAG_LP_BIT)
                | sbit | (lbr << _dag.DAG_LBR_SHIFT),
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
                        if (th & _dag.DAG_TAG_MASK) == 0:
                            _raise_bad_index("expr", type_eidx)
                        bh = rffi.cast(lltype.Signed, dag_nodes[body_nid * 3])
                        if (bh & _dag.DAG_TAG_MASK) == 0:
                            _raise_bad_index("expr", body_eidx)
                        if r_uint(eidx) < r_uint(rc_len):
                            assert eidx >= 0
                            c = rffi.cast(lltype.Signed, rc_data[eidx])
                            if c != 0:
                                tl = th >> _dag.DAG_LBR_SHIFT
                                bl = bh >> _dag.DAG_LBR_SHIFT
                                bl1 = bl - 1 if bl > 0 else 0
                                lbr = tl if tl >= bl1 else bl1
                                sbit = 0 if c == 1 else _dag.DAG_SHARED_BIT
                                tag = (
                                    _dag.DAG_LAM
                                    if is_binder == 1 else _dag.DAG_FORALL
                                )
                                dst_nid = dag.slot_for_ie(eidx)
                                base = dst_nid * 3
                                dag_nodes[base] = rffi.cast(
                                    rffi.UINT,
                                    tag | ((th | bh) & _dag.DAG_LP_BIT)
                                    | sbit | ((bcode & _dag.DAG_SUB_MASK)
                                              << _dag.DAG_SUB_SHIFT)
                                    | (lbr << _dag.DAG_LBR_SHIFT),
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
                                sbit = 0 if c == 1 else _exprs._SHARED_BIT
                                if is_binder == 1:
                                    exprs[eidx] = _exprs._mk_lambda_flat(
                                        bname, bcode, type_expr, body_expr, sbit,
                                    )
                                else:
                                    exprs[eidx] = _exprs._mk_forall_flat(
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
                                        0 if c == 1 else _exprs._SHARED_BIT,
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
                                            _dag.DAG_APP, fn_eidx, arg_eidx,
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
                                                    0 if c == 1 else _exprs._SHARED_BIT,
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
                                    _exprs._mk_lambda_flat(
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
                                    _exprs._mk_forall_flat(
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
