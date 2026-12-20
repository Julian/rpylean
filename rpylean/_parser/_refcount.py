"""
Unmanaged saturating 8-bit expression reference-count table (thin subclass of
``rpylean._rlib.rrawvec.SatU8Table``) and low-level index validation helpers
shared by the SWAR and general lean4export parsers.
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    instantiate,
    specialize,
)
from rpython.rlib.rarithmetic import r_uint

from rpylean._rlib import set_padded as _set_padded
from rpylean._rlib.rraw import (
    copy_slice_to_raw_buf as _copy_slice_to_raw_buf,
    u32 as _u32,
)
from rpylean._rlib.rrawvec import (
    BufferOverflowError as _PrescanOverflow,
    SatU8Table,
)
from rpylean.exceptions import MalformedLine


@dont_inline
def _raise_bad_index(what, idx):
    raise MalformedLine("invalid %s index %d" % (what, idx))


@always_inline
def _get_name(names, idx):
    if r_uint(idx) >= r_uint(len(names)):
        _raise_bad_index("name", idx)
    assert idx >= 0
    return names[idx]


@always_inline
def _get_level(levels, idx):
    if r_uint(idx) >= r_uint(len(levels)):
        _raise_bad_index("level", idx)
    assert idx >= 0
    return levels[idx]


class RefCountTable(SatU8Table):
    """Lean-export saturating 8-bit expression reference-count table."""

    _attrs_ = []

    @staticmethod
    def from_fixed_buffer(data, cap):
        """Wrap an externally-owned raw ``UCHAR`` buffer of capacity ``cap``."""
        t = instantiate(RefCountTable)
        t._init_fixed(data, cap)
        return t

    @dont_inline
    def _on_cap_overflow(self):
        raise MalformedLine("expr index out of range")

    @dont_inline
    def _on_negative_index(self):
        raise MalformedLine("negative expr index")

    @dont_inline
    def _record2_slow(self, eidx, a, b):
        self.ensure(eidx)
        self.bump(a)
        self.bump(b)


class ParallelDagTarget(RefCountTable):
    """Per-worker target for parallel `FlatDAG` pre-parsing: extends a
    fixed-buffer `RefCountTable` with a shared `MAP_SHARED` `FlatDAG.nodes`
    array and a per-worker `MAP_SHARED` remainder byte buffer for lines not
    handled directly by the parallel workers."""

    _attrs_ = [
        'nodes', 'nodes_cap', 'rem_buf', 'rem_len', 'rem_cap',
        'name_nodes', 'names_cap', 'str_buf', 'str_len', 'str_cap', 'slice_idx',
    ]

    @staticmethod
    def create(
        rc_data, rc_cap, nodes, nodes_cap, rem_buf, rem_cap,
        name_nodes, names_cap, str_buf, str_cap, slice_idx,
    ):
        t = instantiate(ParallelDagTarget)
        t._init_fixed(rc_data, rc_cap)
        t.nodes = nodes
        t.nodes_cap = nodes_cap
        t.rem_buf = rem_buf
        t.rem_len = 0
        t.rem_cap = rem_cap
        t.name_nodes = name_nodes
        t.names_cap = names_cap
        t.str_buf = str_buf
        t.str_len = 0
        t.str_cap = str_cap
        t.slice_idx = slice_idx
        return t

    @always_inline
    def try_set_name_str(self, nidx, pre, line, start, slen):
        """Record a string `Name` into `MAP_SHARED` `FlatNames` layout,
        returning False if the string exceeds the worker's fixed buffer."""
        off = self.str_len
        if slen >= 0x10000000 or off + slen > self.str_cap:
            return False
        if slen > 0:
            _copy_slice_to_raw_buf(self.str_buf, off, line, start, slen)
        self.str_len = off + slen
        base = nidx * 3
        nn = self.name_nodes
        nn[base] = _u32((pre + 1) << 1)
        nn[base + 1] = _u32((self.slice_idx << 28) | slen)
        nn[base + 2] = _u32(off)
        return True

    @always_inline
    def set_name_num(self, nidx, pre, id_val):
        """Record a numeric `Name` into `MAP_SHARED` `FlatNames` layout."""
        base = nidx * 3
        nn = self.name_nodes
        nn[base] = _u32(((pre + 1) << 1) | 1)
        nn[base + 1] = _u32((id_val >> 32) & 0xFFFFFFFF)
        nn[base + 2] = _u32(id_val & 0xFFFFFFFF)

    def append_rem_raw(self, buf, start, end):
        n = end - start
        if n <= 0:
            return
        cur = self.rem_len
        if cur + n > self.rem_cap:
            raise _PrescanOverflow()
        _copy_slice_to_raw_buf(self.rem_buf, cur, buf, start, n)
        self.rem_len = cur + n

    def append_rem_nl_raw(self, buf, start, end):
        n = end - start
        if n <= 0:
            return
        cur = self.rem_len
        if cur + n + 1 > self.rem_cap:
            raise _PrescanOverflow()
        _copy_slice_to_raw_buf(self.rem_buf, cur, buf, start, n)
        self.rem_buf[cur + n] = '\n'
        self.rem_len = cur + n + 1


@specialize.call_location()
def _register_at(table, idx, value, placeholder):
    if idx < 0:
        _raise_bad_index("table", idx)
    _set_padded(table, idx, value, placeholder)
