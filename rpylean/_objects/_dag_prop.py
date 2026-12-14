"""
Parallel-prescan bottom-up propagation (`_FlatDAGPropMixin`) for
:class:`rpylean._objects._dag.FlatDAG`.

Mixed into `FlatDAG` via `import_from_mixin` so all propagation buffers and
counters remain flat fields directly on `FlatDAG` with zero extra indirection.
"""

from rpython.rlib.objectmodel import dont_inline, we_are_translated
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects._dag_c import propagate_dag_run as _propagate_dag_run
from rpylean._objects._dag_tags import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_DEAD,
    DAG_FORALL,
    DAG_LAM,
    DAG_LBR_MAX,
    DAG_LBR_SHIFT,
    DAG_LP_BIT,
    DAG_SHARED_BIT,
    DAG_SORT,
    DAG_SUB_MASK,
    DAG_SUB_SHIFT,
    DAG_TAG_MASK,
)
from rpylean._objects._flat_names import OutOfOrderDAG
from rpylean._objects._names import Name
from rpylean._rlib.rraw import (
    U8_ARRAY as _U8_ARRAY,
    alloc_u8 as _alloc_u8,
    free_u8 as _free_u8,
    grow_u8 as _grow_u8,
    s32 as _s32,
    u32 as _u32,
)


class _FlatDAGPropMixin(object):
    """Bottom-up `lbr`/`DAG_LP_BIT`/`DAG_SHARED_BIT` propagation for `FlatDAG`."""

    def free_prop_scratch(self):
        """Release temporary propagation caches once preparsed consumption ends."""
        if self._prop_lp:
            _free_u8(self._prop_lp)
            self._prop_lp = lltype.nullptr(_U8_ARRAY)
        self._prop_lp_len = 0
        self._prop_lp_cap = 0
        if self._prop_name_ok:
            _free_u8(self._prop_name_ok)
            self._prop_name_ok = lltype.nullptr(_U8_ARRAY)
        self._prop_name_cap = 0

    @dont_inline
    def _sync_prop_level_lp(self, levels, llen):
        if llen > self._prop_lp_cap:
            new_cap = self._prop_lp_cap << 1 if self._prop_lp_cap > 0 else 4096
            while new_cap < llen:
                new_cap <<= 1
            if self._prop_lp:
                self._prop_lp = _grow_u8(self._prop_lp, self._prop_lp_len, new_cap)
            else:
                self._prop_lp = _alloc_u8(new_cap)
            self._prop_lp_cap = new_cap
        lp = self._prop_lp
        k = self._prop_lp_len
        while k < llen:
            lp[k] = rffi.cast(rffi.UCHAR, 1 if levels[k].has_param else 0)
            k += 1
        self._prop_lp_len = llen

    @dont_inline
    def _mark_prop_name_ok(self, nidx):
        if nidx >= self._prop_name_cap:
            new_cap = self._prop_name_cap << 1 if self._prop_name_cap > 0 else 4096
            while new_cap <= nidx:
                new_cap <<= 1
            if self._prop_name_ok:
                self._prop_name_ok = _grow_u8(
                    self._prop_name_ok, self._prop_name_cap, new_cap,
                )
            else:
                self._prop_name_ok = _alloc_u8(new_cap)
            self._prop_name_cap = new_cap
        self._prop_name_ok[nidx] = rffi.cast(rffi.UCHAR, 1)

    @dont_inline
    def propagate_up_to(self, limit, rc_data, rc_len):
        """Finalize `lbr`, `DAG_LP_BIT`, and `DAG_SHARED_BIT` for all
        pre-parsed nodes in `[self.prop_hi .. limit]`."""
        i = self.prop_hi
        if i > limit:
            return
        if limit >= self.cap:
            raise OutOfOrderDAG()
        nodes = self.nodes
        names = self.names
        fn = self.flat_names
        levels = self.levels
        if we_are_translated() and self._prop_use_c:
            llen = len(levels)
            if llen > self._prop_lp_len:
                self._sync_prop_level_lp(levels, llen)
            while i <= limit:
                res = _propagate_dag_run(
                    nodes, rc_data, rc_len,
                    self._prop_lp, llen,
                    self._prop_name_ok, self._prop_name_cap,
                    i, limit,
                )
                if res > limit:
                    self.prop_hi = res
                    return
                if res == -1:
                    raise OutOfOrderDAG()
                if res < -1:
                    # Out-of-order dead node with rc > 0: disable in-place
                    # rc_data reuse and finish [(-2 - res) .. limit] in RPython.
                    self._prop_use_c = False
                    i = -2 - res
                    break
                i = res
                nidx = _s32(nodes[i * 3 + 1])
                if nidx < 0:
                    raise OutOfOrderDAG()
                if nidx >= len(names) or names[nidx] is Name.ANONYMOUS:
                    if fn is None:
                        raise OutOfOrderDAG()
                    fn.materialize(nidx, names)
                self._mark_prop_name_ok(nidx)
            if self._prop_use_c:
                self.prop_hi = i
                return
        levels_len = r_uint(len(levels))
        base = i * 3
        while i <= limit:
            w0 = _s32(nodes[base])
            tag = w0 & DAG_TAG_MASK
            if tag == DAG_DEAD:
                i += 1
                base += 3
                continue
            sbit = (
                DAG_SHARED_BIT
                if (i < rc_len and rffi.cast(lltype.Signed, rc_data[i]) != 1)
                else 0
            )
            if tag == DAG_APP:
                a = _s32(nodes[base + 1])
                b = _s32(nodes[base + 2])
                if r_uint(a) >= r_uint(i) or r_uint(b) >= r_uint(i):
                    raise OutOfOrderDAG()
                ha = _s32(nodes[a * 3])
                hb = _s32(nodes[b * 3])
                if (ha & DAG_TAG_MASK) == DAG_DEAD or (hb & DAG_TAG_MASK) == DAG_DEAD:
                    raise OutOfOrderDAG()
                lbr_a = ha >> DAG_LBR_SHIFT
                lbr_b = hb >> DAG_LBR_SHIFT
                lbr = lbr_a if lbr_a >= lbr_b else lbr_b
                lp = (ha | hb) & DAG_LP_BIT
                nodes[base] = _u32(DAG_APP | lp | sbit | (lbr << DAG_LBR_SHIFT))
            elif tag == DAG_LAM or tag == DAG_FORALL:
                a = _s32(nodes[base + 1])
                b = _s32(nodes[base + 2])
                if r_uint(a) >= r_uint(i) or r_uint(b) >= r_uint(i):
                    raise OutOfOrderDAG()
                ha = _s32(nodes[a * 3])
                hb = _s32(nodes[b * 3])
                if (ha & DAG_TAG_MASK) == DAG_DEAD or (hb & DAG_TAG_MASK) == DAG_DEAD:
                    raise OutOfOrderDAG()
                lbr_a = ha >> DAG_LBR_SHIFT
                lbr_b = (hb >> DAG_LBR_SHIFT) - 1
                lbr = lbr_a if lbr_a >= lbr_b else lbr_b
                lp = (ha | hb) & DAG_LP_BIT
                nodes[base] = _u32((w0 & 0xCF) | lp | sbit | (lbr << DAG_LBR_SHIFT))
            elif tag == DAG_CONST:
                sub = (w0 >> DAG_SUB_SHIFT) & DAG_SUB_MASK
                if sub == 0 or sub == 1:
                    nidx = _s32(nodes[base + 1])
                    if nidx > 0:
                        if nidx >= len(names) or names[nidx] is Name.ANONYMOUS:
                            if fn is None:
                                raise OutOfOrderDAG()
                            fn.materialize(nidx, names)
                    elif nidx < 0:
                        raise OutOfOrderDAG()
                    if sub == 0:
                        nodes[base] = _u32(DAG_CONST | sbit)
                    else:
                        l0 = _s32(nodes[base + 2])
                        if r_uint(l0) >= levels_len:
                            raise OutOfOrderDAG()
                        lp = DAG_LP_BIT if levels[l0].has_param else 0
                        nodes[base] = _u32(DAG_CONST | (1 << DAG_SUB_SHIFT) | lp | sbit)
                # sub == 3 (const2+): already finalized by parent
            elif tag == DAG_BVAR:
                bid = _s32(nodes[base + 1])
                lbr = bid + 1
                if lbr > DAG_LBR_MAX:
                    lbr = DAG_LBR_MAX
                nodes[base] = _u32(DAG_BVAR | sbit | (lbr << DAG_LBR_SHIFT))
            elif tag == DAG_SORT:
                lidx = _s32(nodes[base + 1])
                if r_uint(lidx) >= levels_len:
                    raise OutOfOrderDAG()
                lp = DAG_LP_BIT if levels[lidx].has_param else 0
                nodes[base] = _u32(DAG_SORT | lp | sbit)
            # DAG_LET, DAG_PROJ, DAG_LIT: already finalized by parent
            i += 1
            base += 3
        self.prop_hi = i
