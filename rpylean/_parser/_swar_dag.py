"""
SWAR prescanning and parallel `FlatDAG` preparsing helpers (`_prescan_record2`,
`_pdag_write_node`, `_prescan_non_app_raw`, `_prescan_dag_non_app_raw`).
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects import _dag
from rpylean._parser._compact import (
    _prescan_dag_in_raw,
    _try_prescan_compact_rare,
)
from rpylean._parser._refcount import _PrescanOverflow
from rpylean._parser._swar_ops import (
    _MASK48,
    _W4_US_0,
    _W4_US_1,
    _W6_IL,
    _W6_IN,
    _W8_APP_0,
    _W8_CONST_0,
    _W8_CONST_1,
    _W8_FORALL_0,
    _find_nl,
    _match_binder_prescan_swar,
    _match_close_ie_eol,
    _read_uint,
)
from rpylean._rlib.rraw import (
    load_u8 as _load_u8,
    load_u32 as _load_u32,
    load_u64 as _load_u64,
)
from rpylean._rlib.rrawvec import U8_SAT as _RC_SAT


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


@always_inline
def _prescan_ensure(target, rc_data, rc_len, rc_cap, eidx):
    if r_uint(eidx) < r_uint(rc_len):
        return rc_data, rc_len, rc_cap
    if eidx == rc_len and eidx < rc_cap:
        return rc_data, eidx + 1, rc_cap
    target.length = rc_len
    target.ensure(eidx)
    return target.data, target.length, target.cap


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


def _make_prescan_non_app(is_dag):
    """Import-time factory generating the outlined non-`App` prescan loops:
    ``_prescan_non_app_raw`` (refcount only) and ``_prescan_dag_non_app_raw``
    (fused refcount + `MAP_SHARED` `FlatDAG.nodes` / `FlatNames` + remainder)."""

    @dont_inline
    def _prescan_non_app(line, pos, end, target):
        rc_data = target.data
        rc_len = target.length
        rc_cap = target.cap
        if is_dag:
            dag_nodes = target.nodes
            dag_cap = target.nodes_cap
        while pos + 8 <= end:
            w0 = _load_u64(line, pos)
            if w0 == _W8_APP_0:
                target.length = rc_len
                return pos
            w6 = w0 & _MASK48
            if is_dag:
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
                if (w0 == _W8_CONST_0 and pos + 17 <= end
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
                                rc_data, rc_len, rc_cap = _prescan_ensure(
                                    target, rc_data, rc_len, rc_cap, ceidx,
                                )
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
                                    rc_data, rc_len, rc_cap = _prescan_ensure(
                                        target, rc_data, rc_len, rc_cap, ceidx,
                                    )
                                    _pdag_write_node(
                                        dag_nodes, dag_cap, ceidx,
                                        _dag.DAG_CONST | (1 << _dag.DAG_SUB_SHIFT),
                                        nidx, l0,
                                    )
                                    pos = np
                                    continue
            elif w6 == _W6_IN or w6 == _W6_IL:
                pos = _find_nl(line, pos + 6, end)
                continue
            np, is_lam, eidx, bcode, _name_idx, type_eidx, body_eidx = (
                _match_binder_prescan_swar(line, pos, end, w0)
            )
            if is_lam >= 0:
                rc_data, rc_len, rc_cap = _prescan_record2(
                    target, rc_data, rc_len, rc_cap,
                    eidx, type_eidx, body_eidx,
                )
                if is_dag:
                    tag = _dag.DAG_LAM if is_lam else _dag.DAG_FORALL
                    _pdag_write_node(
                        dag_nodes, dag_cap, eidx,
                        tag | (bcode << _dag.DAG_SUB_SHIFT),
                        type_eidx, body_eidx,
                    )
                pos = np
                continue
            if w0 == _W8_FORALL_0:
                target.length = rc_len
                return ~pos
            target.length = rc_len
            np = _try_prescan_compact_rare(line, pos, end, target)
            rc_data = target.data
            rc_len = target.length
            rc_cap = target.cap
            if np >= 0:
                if is_dag:
                    target.append_rem_raw(line, pos, np)
                pos = np
                continue
            return ~pos
        target.length = rc_len
        return pos if pos >= end else ~pos

    _prescan_non_app.__name__ = (
        "_prescan_dag_non_app_raw" if is_dag else "_prescan_non_app_raw"
    )
    return _prescan_non_app


_prescan_non_app_raw = _make_prescan_non_app(False)
_prescan_dag_non_app_raw = _make_prescan_non_app(True)
