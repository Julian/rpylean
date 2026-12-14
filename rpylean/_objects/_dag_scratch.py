"""
Two-slab compacting scratch machinery (`_FlatDAGScratchMixin`) for
:class:`rpylean._objects._dag.FlatDAG`.

Mixed into `FlatDAG` via `import_from_mixin` so all hot slab pointers and
counters remain flat fields directly on `FlatDAG` with zero extra indirection.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._rlib import rposix
from rpylean._rlib.rraw import (
    SIGNED_ARRAY as _SIGNED_ARRAY,
    U32_ARRAY as _U32_ARRAY,
    alloc_words as _alloc_words,
    free_words as _free_words,
    s32 as _s32,
    u32 as _u32,
    zero_u32 as _zero_u32,
)
from rpylean._rlib.rrawmap import U32Map as _U32Map


_U32_PTR = lltype.Ptr(_U32_ARRAY)
# 16384 * 12 = 196608 bytes: page-aligned on 4 KiB, 16 KiB, and 64 KiB kernels.
_DAG_PAGE_ALIGN_NODES = 16384
_IE_CACHE_SIZE = 4096
_IE_CACHE_MASK = _IE_CACHE_SIZE - 1
DAG_COMPACT_MIN_NODES = 32 * 1024 * 1024
DAG_SCRATCH_RESET_THRESHOLD = 2097152
DAG_PARALLEL_SCRATCH_RESET_THRESHOLD = 16 * 1024 * 1024


def _alloc_compacting_buffers(n_exprs, scratch_threshold):
    """Reserve the live+scratch node slab and forwarding table via anonymous
    ``MAP_PRIVATE`` mmap.

    Returns ``(nodes_ptr, total_cap, mmap_bytes, live_reserve, fwd_ptr, fwd_bytes)``
    or null pointers with zeros if ``mmap`` is unavailable or out of range."""
    null_u32 = lltype.nullptr(_U32_ARRAY)
    if not rposix.HAVE_MMAP_SHARED:
        return null_u32, 0, 0, 0, null_u32, 0
    align = _DAG_PAGE_ALIGN_NODES
    live_reserve = ((n_exprs + align - 1) // align) * align
    if live_reserve < align:
        live_reserve = align
    min_scratch = scratch_threshold * 2
    if min_scratch < align:
        min_scratch = align
    scratch_reserve = live_reserve if live_reserve >= min_scratch else (
        ((min_scratch + align - 1) // align) * align
    )
    total_cap = live_reserve + scratch_reserve
    if total_cap <= 0 or total_cap >= (1 << 31):
        return null_u32, 0, 0, 0, null_u32, 0
    mmap_bytes = total_cap * 3 * rffi.sizeof(rffi.UINT)
    raw = rposix.mmap_private_anon(mmap_bytes)
    if not raw:
        return null_u32, 0, 0, 0, null_u32, 0
    fwd_bytes = scratch_reserve * rffi.sizeof(rffi.UINT)
    fwd_raw = rposix.mmap_private_anon(fwd_bytes)
    if not fwd_raw:
        rposix.munmap_raw(raw, mmap_bytes)
        return null_u32, 0, 0, 0, null_u32, 0
    return (
        rffi.cast(_U32_PTR, raw),
        total_cap,
        mmap_bytes,
        live_reserve,
        rffi.cast(_U32_PTR, fwd_raw),
        fwd_bytes,
    )


class _FlatDAGScratchMixin(object):
    """Compacting two-slab (live + resettable scratch) methods for `FlatDAG`."""

    def _init_compacting_slab(
        self, live_reserve, scratch_threshold, fwd_ptr, fwd_bytes,
    ):
        self.compacting = True
        self.scratch_base = live_reserve
        self.scratch_threshold = scratch_threshold
        self.scratch_fwd = fwd_ptr
        self._scratch_fwd_mmap_bytes = fwd_bytes
        try:
            self.ie_to_live = _U32Map(1 << 12, keep_cap=1 << 16)
            self.ie_cache = _alloc_words(_IE_CACHE_SIZE)
            self._promote_stack = []
        except BaseException:
            self.free()
            raise

    def _free_compacting_tables(self):
        if self.ie_to_live is not None:
            self.ie_to_live.free()
            self.ie_to_live = None
        if self.ie_cache:
            _free_words(self.ie_cache)
            self.ie_cache = lltype.nullptr(_SIGNED_ARRAY)
        if self.scratch_fwd:
            rposix.munmap_raw(
                rffi.cast(rffi.VOIDP, self.scratch_fwd),
                self._scratch_fwd_mmap_bytes,
            )
            self.scratch_fwd = lltype.nullptr(_U32_ARRAY)
            self._scratch_fwd_mmap_bytes = 0
        self._promote_stack = None

    @always_inline
    def lookup_old_ie(self, eidx):
        """Resolve an export ``eidx < scratch_ie_base`` via the 32 KiB L1
        direct-mapped cache, falling back to `ie_to_live`."""
        if eidx < 0:
            return -1
        key = eidx + 1
        slot = eidx & _IE_CACHE_MASK
        cache = self.ie_cache
        ce = cache[slot]
        if (ce >> 32) == key:
            return ce & 0xFFFFFFFF
        return self._lookup_old_ie_miss(key, slot)

    @dont_inline
    def _lookup_old_ie_miss(self, key, slot):
        ie_map = self.ie_to_live
        assert ie_map is not None
        nid = ie_map.get(key, -1)
        if nid >= 0:
            self.ie_cache[slot] = (key << 32) | nid
        return nid

    @always_inline
    def resolve_nid(self, eidx):
        """Map an export `ie` index to its current `FlatDAG` node ID, or -1."""
        if not self.compacting:
            return eidx
        s_ie = self.scratch_ie_base
        if eidx >= s_ie:
            return self.scratch_base + (eidx - s_ie)
        return self.lookup_old_ie(eidx)

    @always_inline
    def slot_for_ie(self, eidx):
        """Return the `FlatDAG` node ID where incoming export `ie` should be written."""
        if not self.compacting:
            return eidx
        s_ie = self.scratch_ie_base
        if eidx >= s_ie:
            if eidx >= self.scratch_hi:
                self.scratch_hi = eidx + 1
            return self.scratch_base + (eidx - s_ie)
        return self._alloc_live_for_old_ie(eidx)

    @dont_inline
    def _alloc_live_for_old_ie(self, eidx):
        lnid = self.live_len
        assert lnid < self.scratch_base
        self.live_len = lnid + 1
        ie_map = self.ie_to_live
        assert ie_map is not None
        key = eidx + 1
        ie_map.set(key, lnid)
        self.ie_cache[eidx & _IE_CACHE_MASK] = (key << 32) | lnid
        return lnid

    @always_inline
    def promote(self, root_nid):
        """Ensure ``root_nid`` (and its reachable scratch subgraph) resides in
        the permanent live slab ``[0, scratch_base)``, returning its live ID."""
        if not self.compacting or root_nid < self.scratch_base:
            return root_nid
        fwd = _s32(self.scratch_fwd[root_nid - self.scratch_base])
        if fwd != 0:
            return fwd - 1
        return self._promote_scratch(root_nid)

    @dont_inline
    def _promote_scratch(self, root_nid):
        s_base = self.scratch_base
        fwd = self.scratch_fwd
        root_off = root_nid - s_base
        existing = _s32(fwd[root_off])
        if existing != 0:
            return existing - 1
        stack = self._promote_stack
        assert stack is not None
        del stack[:]
        stack.append(root_nid << 1)
        nodes = self.nodes
        tag_mask = self._TAG_MASK
        tag_app = self.TAG_APP
        tag_lam = self.TAG_LAM
        tag_forall = self.TAG_FORALL
        tag_proj = self.TAG_PROJ
        tag_let = self.TAG_LET
        while stack:
            item = stack.pop()
            nid = item >> 1
            off = nid - s_base
            if _s32(fwd[off]) != 0:
                continue
            base = nid * 3
            w0 = _s32(nodes[base])
            tag = w0 & tag_mask
            if (item & 1) == 0:
                if tag == tag_app or tag == tag_lam or tag == tag_forall:
                    a = _s32(nodes[base + 1])
                    b = _s32(nodes[base + 2])
                    a_need = False
                    if a >= s_base:
                        fa = _s32(fwd[a - s_base])
                        if fa != 0:
                            a = fa - 1
                        else:
                            a_need = True
                    b_need = False
                    if b >= s_base:
                        fb = _s32(fwd[b - s_base])
                        if fb != 0:
                            b = fb - 1
                        else:
                            b_need = True
                    if not a_need and not b_need:
                        lnid = self.live_len
                        assert lnid < s_base
                        self.live_len = lnid + 1
                        lbase = lnid * 3
                        nodes[lbase] = nodes[base]
                        if self.binder_names:
                            self.binder_names[lnid] = self.binder_names[nid]
                        nodes[lbase + 1] = _u32(a)
                        nodes[lbase + 2] = _u32(b)
                        fwd[off] = _u32(lnid + 1)
                    else:
                        stack.append((nid << 1) | 1)
                        if b_need:
                            stack.append(b << 1)
                        if a_need:
                            stack.append(a << 1)
                elif tag == tag_proj:
                    a = _s32(nodes[base + 1])
                    if a >= s_base:
                        fa = _s32(fwd[a - s_base])
                        if fa != 0:
                            a = fa - 1
                        else:
                            stack.append((nid << 1) | 1)
                            stack.append(a << 1)
                            continue
                    lnid = self.live_len
                    assert lnid < s_base
                    self.live_len = lnid + 1
                    lbase = lnid * 3
                    nodes[lbase] = nodes[base]
                    nodes[lbase + 1] = _u32(a)
                    nodes[lbase + 2] = nodes[base + 2]
                    fwd[off] = _u32(lnid + 1)
                elif tag == tag_let:
                    a = _s32(nodes[base + 1])
                    pidx = _s32(nodes[base + 2])
                    lpairs = self.let_pairs
                    val_id = _s32(lpairs[pidx << 1])
                    body_id = _s32(lpairs[(pidx << 1) + 1])
                    stack.append((nid << 1) | 1)
                    if body_id >= s_base and _s32(fwd[body_id - s_base]) == 0:
                        stack.append(body_id << 1)
                    if val_id >= s_base and _s32(fwd[val_id - s_base]) == 0:
                        stack.append(val_id << 1)
                    if a >= s_base and _s32(fwd[a - s_base]) == 0:
                        stack.append(a << 1)
                else:
                    # Leaf node (BVAR, SORT, CONST, LIT): copy verbatim.
                    lnid = self.live_len
                    assert lnid < s_base
                    self.live_len = lnid + 1
                    lbase = lnid * 3
                    nodes[lbase] = nodes[base]
                    nodes[lbase + 1] = nodes[base + 1]
                    nodes[lbase + 2] = nodes[base + 2]
                    fwd[off] = _u32(lnid + 1)
            else:
                lnid = self.live_len
                assert lnid < s_base
                self.live_len = lnid + 1
                lbase = lnid * 3
                nodes[lbase] = nodes[base]
                if self.binder_names:
                    self.binder_names[lnid] = self.binder_names[nid]
                if tag == tag_app or tag == tag_lam or tag == tag_forall:
                    a = _s32(nodes[base + 1])
                    b = _s32(nodes[base + 2])
                    if a >= s_base:
                        a = _s32(fwd[a - s_base]) - 1
                        assert a >= 0
                    if b >= s_base:
                        b = _s32(fwd[b - s_base]) - 1
                        assert b >= 0
                    nodes[lbase + 1] = _u32(a)
                    nodes[lbase + 2] = _u32(b)
                elif tag == tag_proj:
                    a = _s32(nodes[base + 1])
                    if a >= s_base:
                        a = _s32(fwd[a - s_base]) - 1
                        assert a >= 0
                    nodes[lbase + 1] = _u32(a)
                    nodes[lbase + 2] = nodes[base + 2]
                else:
                    # DAG_LET
                    a = _s32(nodes[base + 1])
                    pidx = _s32(nodes[base + 2])
                    lpairs = self.let_pairs
                    val_id = _s32(lpairs[pidx << 1])
                    body_id = _s32(lpairs[(pidx << 1) + 1])
                    if a >= s_base:
                        a = _s32(fwd[a - s_base]) - 1
                        assert a >= 0
                    if val_id >= s_base:
                        val_id = _s32(fwd[val_id - s_base]) - 1
                        assert val_id >= 0
                    if body_id >= s_base:
                        body_id = _s32(fwd[body_id - s_base]) - 1
                        assert body_id >= 0
                    new_pidx = self.let_len
                    if new_pidx == self.let_cap:
                        self._grow_let_pairs()
                        lpairs = self.let_pairs
                    lpairs[new_pidx << 1] = _u32(val_id)
                    lpairs[(new_pidx << 1) + 1] = _u32(body_id)
                    self.let_len = new_pidx + 1
                    nodes[lbase + 1] = _u32(a)
                    nodes[lbase + 2] = _u32(new_pidx)
                fwd[off] = _u32(lnid + 1)
        res = _s32(fwd[root_off]) - 1
        assert res >= 0
        return res

    @dont_inline
    def reset_scratch(self, rc_data, rc_len, release_all=False):
        """Promote any still-referenced nodes in the current scratch window
        (``rc > 0``) into the live slab, then reclaim the scratch slab for the
        next window of expressions."""
        if not self.compacting:
            return
        s_ie = self.scratch_ie_base
        s_hi = self.scratch_hi
        if s_hi <= s_ie:
            return
        s_base = self.scratch_base
        nodes = self.nodes
        fwd = self.scratch_fwd
        ie_map = self.ie_to_live
        assert ie_map is not None
        tag_mask = self._TAG_MASK
        tag_dead = self._TAG_DEAD
        limit = s_hi if s_hi <= rc_len else rc_len
        u = s_ie
        while u < limit:
            if rffi.cast(lltype.Signed, rc_data[u]) != 0:
                off = u - s_ie
                s_nid = s_base + off
                if (_s32(nodes[s_nid * 3]) & tag_mask) != tag_dead:
                    f = _s32(fwd[off])
                    if f == 0:
                        lnid = self._promote_scratch(s_nid)
                    else:
                        lnid = f - 1
                    ie_map.set(u + 1, lnid)
            u += 1
        used = s_hi - s_ie
        keep = self.scratch_threshold
        align = _DAG_PAGE_ALIGN_NODES
        if release_all and used > 0:
            aligned_used = ((used + align - 1) // align) * align
            if s_base + aligned_used > self.cap:
                aligned_used = self.cap - s_base
            if aligned_used > 0:
                rposix.release_anon_pages(
                    rffi.ptradd(nodes, s_base * 3),
                    aligned_used * 3 * rffi.sizeof(rffi.UINT),
                )
                rposix.release_anon_pages(
                    fwd,
                    aligned_used * rffi.sizeof(rffi.UINT),
                )
        else:
            aligned_keep = ((keep + align - 1) // align) * align
            if used > aligned_keep:
                _zero_u32(rffi.ptradd(nodes, s_base * 3), aligned_keep * 3)
                _zero_u32(fwd, aligned_keep)
                excess_nodes = ((used - aligned_keep + align - 1) // align) * align
                if s_base + aligned_keep + excess_nodes > self.cap:
                    excess_nodes = self.cap - (s_base + aligned_keep)
                if excess_nodes > 0:
                    rposix.release_anon_pages(
                        rffi.ptradd(nodes, (s_base + aligned_keep) * 3),
                        excess_nodes * 3 * rffi.sizeof(rffi.UINT),
                    )
                    rposix.release_anon_pages(
                        rffi.ptradd(fwd, aligned_keep),
                        excess_nodes * rffi.sizeof(rffi.UINT),
                    )
            else:
                _zero_u32(rffi.ptradd(nodes, s_base * 3), used * 3)
                _zero_u32(fwd, used)
        self.clear_mat_cache()
        self.scratch_ie_base = s_hi

    @dont_inline
    def finish_compacting(self):
        """Release compacting index maps and unmap the scratch slab tail after
        streaming finishes."""
        if not self.compacting:
            return
        self.compacting = False
        self._free_compacting_tables()
        self.clear_mat_cache()
        live_bytes = self.scratch_base * 3 * rffi.sizeof(rffi.UINT)
        tail_bytes = self._mmap_bytes - live_bytes
        if tail_bytes > 0 and self.nodes:
            tail_ptr = rffi.ptradd(self.nodes, self.scratch_base * 3)
            if rposix.munmap_raw(rffi.cast(rffi.VOIDP, tail_ptr), tail_bytes) == 0:
                self._mmap_bytes = live_bytes
                self.cap = self.scratch_base
