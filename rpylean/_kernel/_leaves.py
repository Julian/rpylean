"""
Leaf table, direct-mapped leaf caches (`sort_for`, `const0_for`, `lit_for`),
application spine helpers, and `_install_const_leaf_probes` mixin for
`ExprArena`.
"""

from rpython.rlib.debug import make_sure_not_resized
from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    newlist_hint,
    specialize,
    try_inline,
)
from rpython.rtyper.lltypesystem import lltype

from rpylean._objects._exprs import (
    _mk_const1,
    _mk_const2,
)
from rpylean.objects import (
    PROP,
    BVar,
    Const,
    FVar,
    LitNat,
    LitStr,
    Sort,
)

from rpylean._kernel._ll import (
    F_A,
    F_B,
    F_INFO,
    KIND_APP,
    KIND_APPS,
    _ANON_FVAR,
    _BVAR_ARR_LEN,
    _I32_ARRAY,
    _INFO_MASK,
    _KIND_MASK,
    _LF_CLASSIFIED,
    _SIGNED_ARRAY,
    _TABLE_SLOT_MASK,
    _U32_ARRAY,
    _WARM_MAX_LEAVES,
    _alloc_i32,
    _alloc_u32,
    _alloc_u32_uninit,
    _alloc_words,
    _free_i32,
    _free_u32,
    _free_words,
    _grow_i32,
    _grow_u32,
    _grow_u32_uninit,
    _grow_words,
    _s32,
    _u32,
    _zero_i32,
    _zero_u32,
    _zero_words,
    is_leaf,
    leaf_id,
    leaf_index,
    rec_index,
)

_SORT_CACHE_SIZE = 128
_SORT_CACHE_MASK = _SORT_CACHE_SIZE - 1
_C0_CACHE_SIZE = 2048
_C0_CACHE_MASK = _C0_CACHE_SIZE - 1
_C1_CACHE_SIZE = 1024
_C1_CACHE_MASK = _C1_CACHE_SIZE - 1
_C2_CACHE_SIZE = 512
_C2_CACHE_MASK = _C2_CACHE_SIZE - 1
_LIT_CACHE_SIZE = 64
_LIT_CACHE_MASK = _LIT_CACHE_SIZE - 1


@always_inline
@specialize.call_location()
def _new_fixed_list(size, fill):
    """Allocate a fixed-size GC list pre-filled with ``fill``."""
    res = [fill] * size
    make_sure_not_resized(res)
    return res


@dont_inline
@specialize.call_location()
def _grow_fixed_list(old, count, fill):
    """Double a fixed-size GC list, preserving ``old[:count]``."""
    new_cap = len(old) * 2
    new = [fill] * new_cap
    make_sure_not_resized(new)
    i = 0
    while i < count:
        new[i] = old[i]
        i += 1
    return new


class _LeavesMixin(object):
    """Leaf table, arena-local leaf caches, and spine buffer helpers for `ExprArena`."""

    # ---- leaves ----------------------------------------------------------

    def _alloc_leaves(self, cap):
        self.leaf_cap = cap
        self.leaf_meta = _alloc_u32_uninit(cap)
        self.leaf_whnf = _alloc_u32(cap)
        self.leaf_infer = _alloc_u32(cap)
        self.leaf_checked = _alloc_u32(cap)
        self.leaf_delta = _alloc_i32(cap)
        self.leaf_delta_body = _alloc_words(cap)
        self.leaf_next = _alloc_u32(cap)
        self.leaf_eqv = _alloc_u32(cap)
        self.leaf_head_kind = _alloc_u32(cap)
        self.leaf_prop_mask = _alloc_words(cap)

    def _free_leaves(self):
        if self.leaf_meta:
            _free_u32(self.leaf_meta)
            self.leaf_meta = lltype.nullptr(_U32_ARRAY)
        if self.leaf_whnf:
            _free_u32(self.leaf_whnf)
            self.leaf_whnf = lltype.nullptr(_U32_ARRAY)
        if self.leaf_infer:
            _free_u32(self.leaf_infer)
            self.leaf_infer = lltype.nullptr(_U32_ARRAY)
        if self.leaf_checked:
            _free_u32(self.leaf_checked)
            self.leaf_checked = lltype.nullptr(_U32_ARRAY)
        if self.leaf_delta:
            _free_i32(self.leaf_delta)
            self.leaf_delta = lltype.nullptr(_I32_ARRAY)
        if self.leaf_delta_body:
            _free_words(self.leaf_delta_body)
            self.leaf_delta_body = lltype.nullptr(_SIGNED_ARRAY)
        if self.leaf_next:
            _free_u32(self.leaf_next)
            self.leaf_next = lltype.nullptr(_U32_ARRAY)
        if self.leaf_eqv:
            _free_u32(self.leaf_eqv)
            self.leaf_eqv = lltype.nullptr(_U32_ARRAY)
        if self.leaf_head_kind:
            _free_u32(self.leaf_head_kind)
            self.leaf_head_kind = lltype.nullptr(_U32_ARRAY)
        if self.leaf_prop_mask:
            _free_words(self.leaf_prop_mask)
            self.leaf_prop_mask = lltype.nullptr(_SIGNED_ARRAY)
        self.leaf_cap = 0

    def _shrink_leaves(self, cap):
        self._free_leaves()
        self._alloc_leaves(cap)
        self.leaves = _new_fixed_list(cap, PROP)
        self.leaf_decl = _new_fixed_list(cap, None)
        self.nleaves = 0

    def _reset_leaves(self):
        leaves = self.nleaves
        if self.leaf_cap > _WARM_MAX_LEAVES:
            self._shrink_leaves(16384)
        elif self.leaf_cap > 16384 and leaves * 8 < self.leaf_cap:
            self._shrink_leaves(2048)
        else:
            _zero_u32(self.leaf_whnf, leaves)
            _zero_u32(self.leaf_infer, leaves)
            _zero_u32(self.leaf_checked, leaves)
            _zero_i32(self.leaf_delta, leaves)
            _zero_words(self.leaf_delta_body, leaves)
            _zero_u32(self.leaf_next, leaves)
            _zero_u32(self.leaf_eqv, leaves)
            _zero_u32(self.leaf_head_kind, leaves)
            _zero_words(self.leaf_prop_mask, leaves)

    @dont_inline
    def _grow_leaves(self):
        j = self.leaf_cap
        cap = j * 2
        self.leaf_meta = _grow_u32_uninit(self.leaf_meta, j, cap)
        self.leaf_whnf = _grow_u32(self.leaf_whnf, j, cap)
        self.leaf_infer = _grow_u32(self.leaf_infer, j, cap)
        self.leaf_checked = _grow_u32(self.leaf_checked, j, cap)
        self.leaf_delta = _grow_i32(self.leaf_delta, j, cap)
        self.leaf_delta_body = _grow_words(self.leaf_delta_body, j, cap)
        self.leaf_next = _grow_u32(self.leaf_next, j, cap)
        self.leaf_eqv = _grow_u32(self.leaf_eqv, j, cap)
        self.leaf_head_kind = _grow_u32(self.leaf_head_kind, j, cap)
        self.leaf_prop_mask = _grow_words(self.leaf_prop_mask, j, cap)
        self.leaves = _grow_fixed_list(self.leaves, j, PROP)
        self.leaf_decl = _grow_fixed_list(self.leaf_decl, j, None)
        self.leaf_cap = cap

    def _new_leaf(self, e):
        j = self.nleaves
        if j == self.leaf_cap:
            self._grow_leaves()
        self.leaves[j] = e
        self.leaf_meta[j] = _u32((e._packed >> 32) & 0x07FFFFFF)
        self.leaf_head_kind[j] = _u32(
            0 if e.__class__ is Const else _LF_CLASSIFIED,
        )
        self.nleaves = j + 1
        return leaf_id(j)

    @dont_inline
    def _bvar_miss(self, id):
        if 0 <= id < _BVAR_ARR_LEN:
            h = self._new_leaf(BVar(id))
            self._bvar_arr[id] = h
            if id + 1 > self._bvar_max:
                self._bvar_max = id + 1
            return h
        h = self._bvar_leaves.get(id, 0)
        if h != 0:
            return h
        h = self._new_leaf(BVar(id))
        self._bvar_leaves[id] = h
        return h

    @dont_inline
    def bvar(self, id):
        if 0 <= id < _BVAR_ARR_LEN:
            h = self._bvar_arr[id]
            if h != 0:
                return h
        return self._bvar_miss(id)

    @dont_inline
    def _bvar_leaf_slow(self, e):
        assert isinstance(e, BVar)
        id = e.id
        if 0 <= id < _BVAR_ARR_LEN:
            h = self._new_leaf(e)
            self._bvar_arr[id] = h
            if id + 1 > self._bvar_max:
                self._bvar_max = id + 1
            return h
        h = self._bvar_leaves.get(id, 0)
        if h != 0:
            return h
        h = self._new_leaf(e)
        self._bvar_leaves[id] = h
        return h

    @always_inline
    def _bvar_leaf_fast(self, e):
        assert isinstance(e, BVar)
        bid = e.id
        if 0 <= bid < _BVAR_ARR_LEN:
            h = self._bvar_arr[bid]
            if h != 0:
                return h
        return self._bvar_leaf_slow(e)

    @always_inline
    def has_fvar_leaf(self, fvar):
        """Whether the free variable ``fvar`` already has a leaf."""
        assert isinstance(fvar, FVar)
        return self._fvar_uid.get(fvar._uid, 0) != 0

    def _new_fvar_leaf(self, fvar):
        """Register a free variable known not to have a leaf in this arena yet."""
        assert isinstance(fvar, FVar)
        h = self._new_leaf(fvar)
        self._fvar_uid.set(fvar._uid, h)
        return h

    def _new_anon_fvar_leaf(self):
        """Allocate a fresh anonymous free-variable leaf handle when
        `record_nodes` is false, avoiding GC allocation of `FVar` and
        `_fvar_uid` hash insertion since no external caller holds a
        reference to it."""
        j = self.nleaves
        if j == self.leaf_cap:
            self._grow_leaves()
        self.leaves[j] = _ANON_FVAR
        self.leaf_meta[j] = _u32(1)
        self.leaf_head_kind[j] = _u32(_LF_CLASSIFIED)
        self.nleaves = j + 1
        return leaf_id(j)

    @dont_inline
    def _sort_leaf_miss(self, nl):
        h31 = ((nl.hash() * 1000003) ^ 0x5071) & 0x7FFFFFFF
        key = h31 if h31 != 0 else 1
        head = self._content_head.get(key, 0)
        cur = head
        while cur != 0:
            j = leaf_index(cur)
            le = self.leaves[j]
            if isinstance(le, Sort) and le.level is nl:
                idx = nl.hash() & _SORT_CACHE_MASK
                self._sort_lvl[idx] = nl
                self._sort_val[idx] = (self._arena_gen << 32) | cur
                return cur
            cur = _s32(self.leaf_next[j])
        h = self._new_leaf(nl.sort())
        self.leaf_next[leaf_index(h)] = _u32(head)
        self._content_head.set(key, h)
        idx = nl.hash() & _SORT_CACHE_MASK
        self._sort_lvl[idx] = nl
        self._sort_val[idx] = (self._arena_gen << 32) | h
        return h

    @always_inline
    def sort_for(self, lvl):
        """Canonical leaf handle for `Sort(lvl)`, cached in an arena-local
        direct-mapped table without mutating `Expr`."""
        nl = lvl._normal
        if nl is None:
            nl = lvl.normalize()
        idx = nl.hash() & _SORT_CACHE_MASK
        if self._sort_lvl[idx] is nl:
            v = self._sort_val[idx]
            if (v >> 32) == self._arena_gen:
                return v & _TABLE_SLOT_MASK
        return self._sort_leaf_miss(nl)

    @dont_inline
    def _const_leaf0_miss(self, name):
        h31 = ((name.hash() * 1000003) ^ 0xC057) & 0x7FFFFFFF
        key = h31 if h31 != 0 else 1
        head = self._content_head.get(key, 0)
        cur = head
        while cur != 0:
            j = leaf_index(cur)
            le = self.leaves[j]
            if isinstance(le, Const) and le.name is name and len(le.levels) == 0:
                idx = name.hash() & _C0_CACHE_MASK
                self._c0_name[idx] = name
                self._c0_val[idx] = (self._arena_gen << 32) | cur
                return cur
            cur = _s32(self.leaf_next[j])
        h = self._new_leaf(name.const_empty())
        self.leaf_next[leaf_index(h)] = _u32(head)
        self._content_head.set(key, h)
        idx = name.hash() & _C0_CACHE_MASK
        self._c0_name[idx] = name
        self._c0_val[idx] = (self._arena_gen << 32) | h
        return h

    @always_inline
    def const0_for(self, name):
        """Canonical leaf handle for `Const(name, [])`, cached in an
        arena-local direct-mapped table without mutating `Expr`."""
        idx = name.hash() & _C0_CACHE_MASK
        if self._c0_name[idx] is name:
            v = self._c0_val[idx]
            if (v >> 32) == self._arena_gen:
                return v & _TABLE_SLOT_MASK
        return self._const_leaf0_miss(name)

    def const_for(self, name, levels):
        """Canonical leaf handle for `Const(name, levels)` without allocating
        a throwaway `Const` when ``len(levels) <= 2``."""
        n = len(levels)
        if n == 0:
            return self.const0_for(name)
        if n == 1:
            return self._const_leaf1(name, levels[0])
        if n == 2:
            return self._const_leaf2(name, levels[0], levels[1])
        return self._leaf_for_miss(Const(name, levels))

    @dont_inline
    def _lit_leaf_miss(self, lit):
        h = self._leaf_for_miss(lit)
        idx = lit.hash() & _LIT_CACHE_MASK
        self._lit_obj[idx] = lit
        self._lit_val[idx] = (self._arena_gen << 32) | h
        return h

    @always_inline
    def lit_for(self, lit):
        """Canonical leaf handle for a `LitNat` or `LitStr`, cached in an
        arena-local direct-mapped table."""
        idx = lit.hash() & _LIT_CACHE_MASK
        if self._lit_obj[idx] is lit:
            v = self._lit_val[idx]
            if (v >> 32) == self._arena_gen:
                return v & _TABLE_SLOT_MASK
        return self._lit_leaf_miss(lit)

    def leaf_for(self, e):
        """
        The canonical leaf handle for the leaf ``e``: bound
        variables by index, free variables by identity, everything else
        by content.
        """
        if isinstance(e, BVar):
            return self._bvar_leaf_fast(e)
        if isinstance(e, Const):
            lvls = e.levels
            n = len(lvls)
            if n == 0:
                return self.const0_for(e.name)
            if n == 1:
                return self._const_leaf1(e.name, lvls[0])
            if n == 2:
                return self._const_leaf2(e.name, lvls[0], lvls[1])
        if isinstance(e, Sort):
            return self.sort_for(e.level)
        if isinstance(e, LitNat) or isinstance(e, LitStr):
            return self.lit_for(e)
        return self._leaf_for_miss(e)

    # ---- spines ----------------------------------------------------------

    @always_inline
    def head(self, h):
        """The head of the application spine ``h`` (O(1) with canonical `KIND_APPS`)."""
        if (h & 1) == 0:
            base = rec_index(h) << 2
            if (_s32(self.recs[base]) & _KIND_MASK) <= KIND_APPS:
                return _s32(self.recs[base + F_A])
        return h

    def unapp(self, h):
        """
        ``(head, args)`` for the spine ``h``, args outermost-first (the
        last argument first), as `Expr.unapp` returns them.
        """
        if (h & 1) != 0:
            return h, []
        recs = self.recs
        base = rec_index(h) << 2
        k = _s32(recs[base]) & _KIND_MASK
        if k == KIND_APP:
            return _s32(recs[base + F_A]), [_s32(recs[base + F_B])]
        if k == KIND_APPS:
            head = _s32(recs[base + F_A])
            off = _s32(recs[base + F_B])
            n = _s32(recs[base + F_INFO]) & _INFO_MASK
            app_args = self.app_args
            args = newlist_hint(n)
            i = 0
            while i < n:
                args.append(_s32(app_args[off + i]))
                i += 1
            return head, args
        return h, []

    @dont_inline
    def _grow_spine(self, top):
        new_cap = self._spine_cap * 2
        buf = _grow_u32_uninit(self._spine_buf, top, new_cap)
        self._spine_buf = buf
        self._spine_cap = new_cap
        return buf

    @dont_inline
    def _unapp_push_multi(self, base, top):
        recs = self.recs
        off = _s32(recs[base + F_B])
        n = _s32(recs[base + F_INFO]) & _INFO_MASK
        while top + n > self._spine_cap:
            self._grow_spine(top)
        buf = self._spine_buf
        app_args = self.app_args
        i = 0
        while i < n:
            buf[top + i] = app_args[off + i]
            i += 1
        self._spine_top = top + n
        return _s32(recs[base + F_A])

    @try_inline
    def unapp_push(self, h):
        """Push the application spine of ``h`` onto `_spine_buf` outermost-first
        and return the head handle. Caller captures ``mark = arena._spine_top``
        before calling, reads ``count = arena._spine_top - mark``, and restores
        via ``unapp_pop(mark)``."""
        if (h & 1) != 0:
            return h
        recs = self.recs
        base = rec_index(h) << 2
        k = _s32(recs[base]) & _KIND_MASK
        if k == KIND_APPS:
            top = self._spine_top
            n = _s32(recs[base + F_INFO]) & _INFO_MASK
            if top + n > self._spine_cap:
                return self._unapp_push_multi(base, top)
            off = _s32(recs[base + F_B])
            buf = self._spine_buf
            app_args = self.app_args
            i = 0
            while i < n:
                buf[top + i] = app_args[off + i]
                i += 1
            self._spine_top = top + n
            return _s32(recs[base + F_A])
        if k == KIND_APP:
            top = self._spine_top
            if top == self._spine_cap:
                buf = self._grow_spine(top)
            else:
                buf = self._spine_buf
            buf[top] = recs[base + F_B]
            self._spine_top = top + 1
            return _s32(recs[base + F_A])
        return h

    @always_inline
    def unapp_pop(self, mark):
        self._spine_top = mark

    def ensure_spine_room(self, count):
        top = self._spine_top
        while top + count > self._spine_cap:
            self._grow_spine(top)

    @always_inline
    def spine_arg(self, idx):
        return _s32(self._spine_buf[idx])

    def spine_push(self, h):
        top = self._spine_top
        if top == self._spine_cap:
            buf = self._grow_spine(top)
        else:
            buf = self._spine_buf
        buf[top] = _u32(h)
        self._spine_top = top + 1

    def apply_buf_rev(self, fn, mark, hi):
        """``fn`` applied to `_spine_buf[mark + hi]`, …, `_spine_buf[mark]`."""
        return self.cons_apps_buf(fn, self._spine_buf, mark, hi + 1)

    def const_leaf(self, h):
        """The `Const` a leaf handle names, or ``None``."""
        if not is_leaf(h):
            return None
        e = self.leaves[leaf_index(h)]
        if isinstance(e, Const):
            return e
        return None

    def litnat_leaf(self, h):
        """The `LitNat` a leaf handle names, or ``None``."""
        if not is_leaf(h):
            return None
        e = self.leaves[leaf_index(h)]
        if isinstance(e, LitNat):
            return e
        return None


def _install_const_leaf_probes(arena_cls):
    """Import-time factory installing `_const_leaf1..2` onto `ExprArena`."""
    @always_inline
    def _norm_lvl(l):
        nl = l._normal
        if nl is None:
            nl = l.normalize()
        return nl

    def _make_probe(k):
        @always_inline
        def _probe(self, name, nl0, nl1):
            h = (name.hash() * 1000003) ^ nl0.hash()
            if k >= 2:
                h = (h * 1000003) ^ nl1.hash()
            h31 = (((h * 1000003) ^ 0xC057) & 0x7FFFFFFF)
            key = h31 if h31 != 0 else 1
            cur = self._content_head.get(key, 0)
            while cur != 0:
                j = leaf_index(cur)
                le = self.leaves[j]
                if isinstance(le, Const):
                    if le.name is name:
                        el = le.levels
                        if (len(el) == k and el[0] is nl0
                                and (k < 2 or el[1] is nl1)):
                            return cur
                cur = _s32(self.leaf_next[j])
            return 0
        return _probe

    _probe1 = _make_probe(1)
    _probe2 = _make_probe(2)

    @dont_inline
    def _const_leaf1_miss(self, name, nl0, idx):
        cur = _probe1(self, name, nl0, nl0)
        if cur == 0:
            cur = self._leaf_for_miss(_mk_const1(name, nl0))
        self._c1_name[idx] = name
        self._c1_l0[idx] = nl0
        self._c1_val[idx] = (self._arena_gen << 32) | cur
        return cur

    @dont_inline
    def _const_leaf2_miss(self, name, nl0, nl1, idx):
        cur = _probe2(self, name, nl0, nl1)
        if cur == 0:
            cur = self._leaf_for_miss(_mk_const2(name, nl0, nl1))
        self._c2_name[idx] = name
        self._c2_l0[idx] = nl0
        self._c2_l1[idx] = nl1
        self._c2_val[idx] = (self._arena_gen << 32) | cur
        return cur

    @always_inline
    def _const_leaf1(self, name, l0):
        nl0 = _norm_lvl(l0)
        idx = ((name.hash() * 1000003) ^ nl0.hash()) & _C1_CACHE_MASK
        if self._c1_name[idx] is name and self._c1_l0[idx] is nl0:
            v = self._c1_val[idx]
            if (v >> 32) == self._arena_gen:
                return v & _TABLE_SLOT_MASK
        return self._const_leaf1_miss(name, nl0, idx)

    @always_inline
    def _const_leaf2(self, name, l0, l1):
        nl0 = _norm_lvl(l0)
        nl1 = _norm_lvl(l1)
        idx = ((((name.hash() * 1000003) ^ nl0.hash()) * 1000003) ^ nl1.hash()) & _C2_CACHE_MASK
        if (self._c2_name[idx] is name
                and self._c2_l0[idx] is nl0
                and self._c2_l1[idx] is nl1):
            v = self._c2_val[idx]
            if (v >> 32) == self._arena_gen:
                return v & _TABLE_SLOT_MASK
        return self._const_leaf2_miss(name, nl0, nl1, idx)

    arena_cls._const_leaf1_miss = _const_leaf1_miss
    arena_cls._const_leaf2_miss = _const_leaf2_miss
    arena_cls._const_leaf1 = _const_leaf1
    arena_cls._const_leaf2 = _const_leaf2
