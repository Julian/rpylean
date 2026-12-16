"""
Word-at-a-time (SWAR) chunk drivers and `FlatDAG` ingestion loops for
lean4export streams (low-level primitives live in `_swar_ops.py`; compact
leaf/rare-record parsers live in `_compact.py`; parallel FlatDAG prescanning
helpers live in `_swar_dag.py`).
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    not_rpython,
)
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects import _dag
from rpylean._parser._compact import (
    _try_parse_compact_rare,
)
from rpylean._parser._refcount import (
    _raise_bad_index,
)
from rpylean._parser._swar_dag import (
    _pdag_write_node,
    _prescan_dag_non_app_raw,
    _prescan_non_app_raw,
    _prescan_record2,
)
from rpylean._parser._swar_ops import (  # noqa: F401
    _MASK48,
    _MASK56,
    _STREAM_BUF_CAP,
    _USE_FAST_WORDS,
    _W2_CLOSE_NL,
    _W6_FN,
    _W7_IE,
    _W8_APP_0,
    _W8_APP_1,
    _W8_FORALL_0,
    _find_nl,
    _match_app_bounded,
    _match_binder_swar,
    _read_uint,
    _read_uint_swar_u64,
    _rfind_nl,
    _skip_uint,
)
from rpylean._rlib.rraw import (
    load_u16 as _load_u16,
    load_u64 as _load_u64,
)

_CHUNK_PLAIN = 1
_CHUNK_PRESCAN = 2
_CHUNK_DAG = 3
_CHUNK_PRESCAN_DAG = 4
_CHUNK_DAG_COMPACT = 5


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


def _make_dag_record_app(is_compact):
    @always_inline
    def _record_app(
        dag, dag_nodes, dag_cap, s_base, s_ie, rc_data, rc_len,
        eidx, fn_eidx, arg_eidx,
    ):
        if is_compact:
            fn_nid = _dag_resolve_child(dag, s_base, s_ie, rc_data, rc_len, fn_eidx)
            arg_nid = _dag_resolve_child(dag, s_base, s_ie, rc_data, rc_len, arg_eidx)
        else:
            fn_nid = fn_eidx
            arg_nid = arg_eidx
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
                if not is_compact or s_base == 0:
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

    _record_app.__name__ = (
        "_dag_record_app" if is_compact else "_dag_record_app_plain"
    )
    return _record_app


_dag_record_app_plain = _make_dag_record_app(False)
_dag_record_app = _make_dag_record_app(True)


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
    while pos + 8 <= end:
        w0 = _load_u64(line, pos)
        if w0 == _W8_APP_0:
            return pos << 1
        np, is_lam, eidx, bcode, name_idx, type_eidx, body_eidx = (
            _match_binder_swar(line, pos, end, w0)
        )
        if is_lam >= 0:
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
                    tag = _dag.DAG_LAM if is_lam else _dag.DAG_FORALL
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
        if w0 == _W8_FORALL_0:
            return ~pos
        rr = _try_parse_compact_rare(line, pos, end, target)
        if rr >= 0:
            pos = rr >> 1
            dag_nodes = dag.nodes
            dag_cap = dag.cap
            if (rr & 1) and stop_on_decl:
                return (pos << 1) | 1
            continue
        return ~pos
    return (pos << 1) if pos >= end else ~pos


def _make_chunk_tail(mode):
    """Import-time factory generating the bounded tail/CRLF fallback loops:
    ``_parse_chunk_tail_dag``, ``_prescan_chunk_tail_raw``, and
    ``_prescan_dag_chunk_tail_raw``."""
    is_dag = mode == _CHUNK_DAG
    is_prescan = mode == _CHUNK_PRESCAN
    is_prescan_dag = mode == _CHUNK_PRESCAN_DAG

    @dont_inline
    def _chunk_tail(line, pos, end, target, stop_on_decl=False):
        if is_dag:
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
        else:
            rc_data = target.data
            rc_len = target.length
            rc_cap = target.cap
        if is_prescan_dag:
            dag_nodes = target.nodes
            dag_cap = target.nodes_cap
        while pos < end:
            if pos + 8 > end:
                break
            w0 = _load_u64(line, pos)
            if w0 == _W8_APP_0:
                arg_eidx, fn_eidx, eidx, np = _match_app_bounded(line, pos, end)
                if np >= 0:
                    if is_dag:
                        _dag_record_app(
                            dag, dag_nodes, dag_cap, s_base, s_ie,
                            rc_data, rc_len, eidx, fn_eidx, arg_eidx,
                        )
                    elif is_prescan:
                        rc_data, rc_len, rc_cap = _prescan_record2(
                            target, rc_data, rc_len, rc_cap,
                            eidx, fn_eidx, arg_eidx,
                        )
                    else:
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
            if is_dag:
                nr = _parse_non_app_dag(line, pos, end, target, stop_on_decl)
                if nr < 0:
                    return nr
                pos = nr >> 1
                if nr & 1:
                    return pos
                dag_nodes = dag.nodes
                dag_cap = dag.cap
            else:
                target.length = rc_len
                if is_prescan_dag:
                    res = _prescan_dag_non_app_raw(line, pos, end, target)
                else:
                    res = _prescan_non_app_raw(line, pos, end, target)
                if res < 0:
                    return res
                pos = res
                rc_data = target.data
                rc_len = target.length
                rc_cap = target.cap
        if not is_dag:
            target.length = rc_len
        return pos if pos >= end else ~pos

    if is_dag:
        _chunk_tail.__name__ = "_parse_chunk_tail_dag"
    elif is_prescan_dag:
        _chunk_tail.__name__ = "_prescan_dag_chunk_tail_raw"
    else:
        _chunk_tail.__name__ = "_prescan_chunk_tail_raw"
    return _chunk_tail


_parse_chunk_tail_dag = _make_chunk_tail(_CHUNK_DAG)
_prescan_chunk_tail_raw = _make_chunk_tail(_CHUNK_PRESCAN)
_prescan_dag_chunk_tail_raw = _make_chunk_tail(_CHUNK_PRESCAN_DAG)


def _make_chunk_fast(mode):
    """Import-time factory generating the monomorphic hot SWAR chunk loops:
    ``_parse_chunk_fast_dag_raw`` / ``_parse_chunk_fast_dag_compact_raw``,
    ``_parse_chunk_fast_raw`` (plain / binder-name-preserving), and
    ``_prescan_chunk_fast_raw`` / ``_prescan_dag_chunk_fast_raw``."""
    is_plain = mode == _CHUNK_PLAIN
    is_prescan = mode == _CHUNK_PRESCAN
    is_dag = mode == _CHUNK_DAG
    is_dag_compact = mode == _CHUNK_DAG_COMPACT
    is_prescan_dag = mode == _CHUNK_PRESCAN_DAG

    def _chunk_fast(line, pos, end, target, stop_on_decl=False):
        if not _USE_FAST_WORDS:
            return ~pos
        if is_plain and (target.dag is not None
                and not target.dag.binder_names
                and target._refcount is not None):
            if target.dag.compacting:
                return _parse_chunk_fast_dag_compact_raw(
                    line, pos, end, target, stop_on_decl,
                )
            return _parse_chunk_fast_dag_raw(
                line, pos, end, target, stop_on_decl,
            )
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
        if is_prescan or is_dag or is_dag_compact or is_prescan_dag:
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
                                            dag, dag_nodes, dag_cap, 0, 0,
                                            rc_data, rc_len,
                                            eidx, fn_eidx, arg_eidx,
                                        )
                                    else:
                                        _dag_record_app(
                                            dag, dag_nodes, dag_cap, s_base,
                                            s_ie, rc_data, rc_len,
                                            eidx, fn_eidx, arg_eidx,
                                        )
                                    pos = q + 2
                                    continue
                    break
                if is_dag or is_dag_compact:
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
            if is_dag or is_dag_compact:
                return _parse_chunk_tail_dag(line, pos, end, target, stop_on_decl)
            if is_prescan_dag:
                return _prescan_dag_chunk_tail_raw(line, pos, end, target)
            return _prescan_chunk_tail_raw(line, pos, end, target)
        dag = target.dag
        assert dag is not None
        while pos < end:
            if pos + 8 > end:
                break
            w0 = _load_u64(line, pos)
            if w0 == _W8_APP_0:
                # {"app":{"arg":A,"fn":F},"ie":E}  (~73% of all lines)
                arg_eidx, fn_eidx, eidx, np = _match_app_bounded(line, pos, end)
                if np >= 0:
                    fn_id = target.ref_dag_id(fn_eidx)
                    arg_id = target.ref_dag_id(arg_eidx)
                    sbit = target._dag_sbit(eidx)
                    if sbit >= 0:
                        dag.set_app(
                            dag.slot_for_ie(eidx), fn_id, arg_id, sbit,
                        )
                    pos = np
                    continue
                break
            np, is_lam, eidx, bcode, name_idx, type_eidx, body_eidx = (
                _match_binder_swar(line, pos, end, w0)
            )
            if is_lam >= 0:
                target.check_name_exists(name_idx)
                tid = target.ref_dag_id(type_eidx)
                bid = target.ref_dag_id(body_eidx)
                sbit = target._dag_sbit(eidx)
                if sbit >= 0:
                    dag.set_binder(
                        dag.slot_for_ie(eidx),
                        _dag.DAG_LAM if is_lam else _dag.DAG_FORALL,
                        bcode, name_idx, tid, bid, sbit,
                    )
                pos = np
                continue
            if w0 == _W8_FORALL_0:
                break
            rr = _try_parse_compact_rare(line, pos, end, target)
            if rr >= 0:
                pos = rr >> 1
                if (rr & 1) and stop_on_decl:
                    return pos
                continue
            break
        return pos if pos >= end else ~pos

    if is_dag:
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


_parse_chunk_fast_dag_raw = _make_chunk_fast(_CHUNK_DAG)
_parse_chunk_fast_dag_compact_raw = _make_chunk_fast(_CHUNK_DAG_COMPACT)
_parse_chunk_fast_raw = _make_chunk_fast(_CHUNK_PLAIN)
_prescan_chunk_fast_raw = _make_chunk_fast(_CHUNK_PRESCAN)
_prescan_dag_chunk_fast_raw = _make_chunk_fast(_CHUNK_PRESCAN_DAG)


def _parse_chunk_rem_dag_raw(line, pos, end, target, stop_on_decl):
    """Fast SWAR driver for `consume_preparsed_dag` remainder buffers
    (`in`, `const`, `letE`, `proj`, `thm`, `def`; rare lines like `il`,
    `bvar`, `sort`, `natVal`, `strVal`, `opaque`, `inductive` fall back to
    `parse_cursor_general`), avoiding the `App`/`lam`/`forallE` hot loop
    since parallel workers already populated those into `FlatDAG.nodes`."""
    if not _USE_FAST_WORDS:
        return ~pos
    while pos < end:
        rr = _try_parse_compact_rare(line, pos, end, target)
        if rr >= 0:
            pos = rr >> 1
            if (rr & 1) and stop_on_decl:
                return pos
            continue
        return ~pos
    return pos


@not_rpython
def _parse_chunk_fast(line, pos, end, target, stop_on_decl=False):
    if not _USE_FAST_WORDS:
        return ~pos
    assert line is not None
    return _parse_chunk_fast_raw(line, pos, end, target, stop_on_decl)


@not_rpython
def _prescan_chunk_fast(line, pos, end, target):
    if not _USE_FAST_WORDS:
        return ~pos
    assert line is not None
    return _prescan_chunk_fast_raw(line, pos, end, target)
