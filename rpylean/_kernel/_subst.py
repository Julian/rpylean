"""
Substitution, de Bruijn shifting, and fvar-binding mixin and factories
for `ExprArena`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rarithmetic import r_uint

from rpylean._kernel._ll import (
    F_A,
    F_B,
    F_INFO,
    KIND_APP,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PAIR,
    KIND_PROJ,
    _KIND_MASK,
    _TABLE_SLOT_MASK,
    _grow_u32_uninit,
    _pack_key,
    _s32,
    _u32,
    _zero_words,
    is_leaf,
    leaf_index,
    rec_id,
    rec_index,
)


class _SubstMixin(object):
    """ExprArena substitution, de Bruijn shifting, and fvar binding."""

    # ---- substitution ----------------------------------------------------

    @always_inline
    def _next_call_epoch(self):
        gen = self._call_epoch + 1
        if gen >= (1 << 23):
            _zero_words(self.call_slot, self.cap)
            gen = 1
        self._call_epoch = gen
        return gen

    @always_inline
    def _buf_all_closed(self, buf, start, n):
        i = 0
        while i < n:
            if self.loose_bvar_range(_s32(buf[start + i])) != 0:
                return False
            i += 1
        return True

    @always_inline
    def _list_all_closed(self, substs, n):
        i = 0
        while i < n:
            if self.loose_bvar_range(substs[i]) != 0:
                return False
            i += 1
        return True

    def instantiate(self, h, sub, depth=0):
        """
        ``h`` with ``sub`` substituted for the bound variable ``depth``
        and every looser bound variable moved down by one (the binder
        that bound it is gone).
        """
        if self.loose_bvar_range(h) <= depth:
            return h
        if is_leaf(h):
            id = (_s32(self.leaf_meta[leaf_index(h)]) >> 1) - 1
            if id == depth:
                return sub if (depth == 0 or self.loose_bvar_range(sub) == 0) else self.shift(sub, depth, 0)
            return self.bvar(id - 1)
        key = _pack_key(h, sub, depth)
        if key != 0:
            r = self._inst_memo.get(key, 0)
        else:
            r = self._inst_memo.get_wide(h, sub, depth)
        if r != 0:
            return r
        gen = self._next_call_epoch()
        try:
            if depth == 0:
                r = self._inst_d0(h, sub, gen << 8)
            else:
                sc = self.loose_bvar_range(sub) == 0
                if sc and depth < 256:
                    r = self._inst_closed(h, sub, (gen << 8) | depth)
                else:
                    r = self._inst_oneshot(h, sub, depth, gen, sc)
        finally:
            self._subst_top = 0
            if self._call_memo.size > 0:
                self._call_memo.clear()
        if key != 0:
            self._inst_memo.set(key, r)
        else:
            self._inst_memo.set_wide(h, sub, depth, r)
        return r

    def instantiate_multi(self, h, substs, depth=0):
        """
        ``h`` with ``substs[i]`` substituted for the bound variable
        ``depth + i`` for every ``i``, all at once, and every looser
        bound variable moved down by ``len(substs)``.
        """
        n = len(substs)
        if n == 1:
            return self.instantiate(h, substs[0], depth)
        if n == 0 or self.loose_bvar_range(h) <= depth:
            return h
        mark = self._spine_top
        self.ensure_spine_room(n)
        buf = self._spine_buf
        i = 0
        while i < n:
            buf[mark + i] = _u32(substs[i])
            i += 1
        self._spine_top = mark + n
        try:
            return self.instantiate_multi_buf(h, mark, n, depth)
        finally:
            self.unapp_pop(mark)

    @dont_inline
    def _grow_subst_stack(self, stop):
        ncap = self._subst_cap * 2
        self._subst_stack = _grow_u32_uninit(self._subst_stack, stop, ncap)
        self._subst_cap = ncap

    def instantiate_multi_buf(self, h, start, count, depth=0):
        """
        Like `instantiate_multi`, reading ``count`` substitutes directly from
        ``self._spine_buf[start + rel]`` (zero list allocation or slice copy).
        """
        buf = self._spine_buf
        if count == 1:
            return self.instantiate(h, _s32(buf[start]), depth)
        if count == 0 or self.loose_bvar_range(h) <= depth:
            return h
        if is_leaf(h):
            id = (_s32(self.leaf_meta[leaf_index(h)]) >> 1) - 1
            rel = id - depth
            if rel < count:
                sub = _s32(buf[start + rel])
                return sub if (depth == 0 or self.loose_bvar_range(sub) == 0) else self.shift(sub, depth, 0)
            return self.bvar(id - count)
        gen = self._next_call_epoch()
        self._inst_all_closed = -1
        try:
            if depth == 0:
                return self._inst_multi_buf_d0(h, buf, start, count, gen << 8)
            ac = self._buf_all_closed(buf, start, count)
            if ac and depth < 256:
                return self._inst_multi_buf_closed(
                    h, buf, start, count, (gen << 8) | depth,
                )
            return self._inst_multi_buf_oneshot(
                h, start, count, depth, gen, ac,
            )
        finally:
            self._subst_top = 0
            if self._call_memo.size > 0:
                self._call_memo.clear()

    def instantiate_multi_rev(self, h, substs, count, depth=0):
        """
        Like `instantiate_multi`, but reads the first ``count`` entries of
        ``substs`` in reverse order (oldest-first: ``substs[count - 1]``
        replaces ``bvar(depth)``, ``substs[0]`` replaces ``bvar(depth + count - 1)``),
        avoiding list reversal and slice copies.
        """
        if count == 1:
            return self.instantiate(h, substs[0], depth)
        if count == 0 or self.loose_bvar_range(h) <= depth:
            return h
        if is_leaf(h):
            id = (_s32(self.leaf_meta[leaf_index(h)]) >> 1) - 1
            rel = id - depth
            if rel < count:
                sub = substs[count - 1 - rel]
                return sub if (depth == 0 or self.loose_bvar_range(sub) == 0) else self.shift(sub, depth, 0)
            return self.bvar(id - count)
        gen = self._next_call_epoch()
        self._inst_all_closed = -1
        try:
            if depth == 0:
                return self._inst_multi_rev_d0(h, substs, count, gen << 8)
            ac = self._list_all_closed(substs, count)
            if ac and depth < 256:
                return self._inst_multi_rev_closed(
                    h, substs, count, (gen << 8) | depth,
                )
            return self._inst_multi_rev_oneshot(
                h, substs, count, depth, gen, ac,
            )
        finally:
            self._subst_top = 0
            if self._call_memo.size > 0:
                self._call_memo.clear()

    def instantiate_multi_ctx(self, h, substs, chain):
        """Memoised multi-substitution for open-context materialization."""
        if self.loose_bvar_range(h) == 0:
            return h
        n = len(substs)
        if n == 0:
            return h
        if is_leaf(h):
            id = (_s32(self.leaf_meta[leaf_index(h)]) >> 1) - 1
            return substs[id] if id < n else self.bvar(id - n)
        key = _pack_key(h, chain, 0)
        if key != 0:
            r = self._multi_memo.get(key, 0)
        else:
            r = self._multi_memo.get_wide(h, chain, 0)
        if r != 0:
            return r
        smark = self._subst_top
        all_closed = self._list_all_closed(substs, n)
        try:
            return self._instantiate_multi(h, substs, n, chain, 0, all_closed)
        finally:
            self._subst_top = smark

    def _instantiate_multi(self, h, substs, n, chain, depth, all_closed):
        if is_leaf(h):
            lo = _s32(self.leaf_meta[leaf_index(h)]) >> 1
            if lo <= depth:
                return h
            id = lo - 1
            rel = id - depth
            if rel < n:
                s = substs[rel]
                return s if (all_closed or depth == 0) else self.shift(s, depth, 0)
            return self.bvar(id - n)
        recs = self.recs
        base = rec_index(h) << 2
        hdr = _s32(recs[base])
        if (hdr >> 4) <= depth:
            return h
        key = _pack_key(h, chain, depth)
        if key != 0:
            r = self._multi_memo.get(key, 0)
        else:
            r = self._multi_memo.get_wide(h, chain, depth)
        if r != 0:
            return r
        kind = hdr & _KIND_MASK
        a = _s32(recs[base + F_A])
        b = _s32(recs[base + F_B])
        if kind == KIND_APP:
            if is_leaf(a):
                alo = _s32(self.leaf_meta[leaf_index(a)]) >> 1
                if alo <= depth:
                    na = a
                else:
                    aid = alo - 1
                    arel = aid - depth
                    if arel < n:
                        sa = substs[arel]
                        na = sa if (all_closed or depth == 0) else self.shift(sa, depth, 0)
                    else:
                        na = self.bvar(aid - n)
            else:
                ahdr = _s32(recs[rec_index(a) << 2])
                if (ahdr >> 4) <= depth:
                    na = a
                elif (ahdr & _KIND_MASK) != KIND_APP:
                    akey = _pack_key(a, chain, depth)
                    ar = self._multi_memo.get(akey, 0) if akey != 0 else 0
                    na = ar if ar != 0 else self._instantiate_multi(a, substs, n, chain, depth, all_closed)
                else:
                    smark = self._subst_top
                    stop = smark
                    cur = a
                    while True:
                        if is_leaf(cur):
                            clo = _s32(self.leaf_meta[leaf_index(cur)]) >> 1
                            if clo <= depth:
                                na = cur
                            else:
                                cid = clo - 1
                                crel = cid - depth
                                if crel < n:
                                    cs = substs[crel]
                                    na = cs if (all_closed or depth == 0) else self.shift(cs, depth, 0)
                                else:
                                    na = self.bvar(cid - n)
                            break
                        cbase = rec_index(cur) << 2
                        chdr = _s32(recs[cbase])
                        if (chdr >> 4) <= depth:
                            na = cur
                            break
                        ckey = _pack_key(cur, chain, depth)
                        if ckey != 0:
                            cr = self._multi_memo.get(ckey, 0)
                        else:
                            cr = self._multi_memo.get_wide(cur, chain, depth)
                        if cr != 0:
                            na = cr
                            break
                        if (chdr & _KIND_MASK) != KIND_APP:
                            self._subst_top = stop
                            na = self._instantiate_multi(cur, substs, n, chain, depth, all_closed)
                            break
                        if stop == self._subst_cap:
                            self._grow_subst_stack(stop)
                        self._subst_stack[stop] = _u32(cur)
                        stop += 1
                        cur = _s32(recs[cbase + F_A])
                    while stop > smark:
                        stop -= 1
                        node = _s32(self._subst_stack[stop])
                        recs = self.recs
                        nbase = rec_index(node) << 2
                        old_a = _s32(recs[nbase + F_A])
                        old_b = _s32(recs[nbase + F_B])
                        if is_leaf(old_b):
                            blo2 = _s32(self.leaf_meta[leaf_index(old_b)]) >> 1
                            if blo2 <= depth:
                                nb2 = old_b
                            else:
                                bid2 = blo2 - 1
                                brel2 = bid2 - depth
                                if brel2 < n:
                                    sb2 = substs[brel2]
                                    nb2 = sb2 if (all_closed or depth == 0) else self.shift(sb2, depth, 0)
                                else:
                                    nb2 = self.bvar(bid2 - n)
                        elif (_s32(recs[rec_index(old_b) << 2]) >> 4) <= depth:
                            nb2 = old_b
                        else:
                            bkey2 = _pack_key(old_b, chain, depth)
                            br2 = self._multi_memo.get(bkey2, 0) if bkey2 != 0 else 0
                            if br2 != 0:
                                nb2 = br2
                            else:
                                self._subst_top = stop
                                nb2 = self._instantiate_multi(old_b, substs, n, chain, depth, all_closed)
                        na = node if (na == old_a and nb2 == old_b) else self.cons_app(na, nb2)
                        nkey = _pack_key(node, chain, depth)
                        if nkey != 0:
                            self._multi_memo.set(nkey, na)
                        else:
                            self._multi_memo.set_wide(node, chain, depth, na)
                    self._subst_top = smark
            if is_leaf(b):
                blo = _s32(self.leaf_meta[leaf_index(b)]) >> 1
                if blo <= depth:
                    nb = b
                else:
                    bid = blo - 1
                    brel = bid - depth
                    if brel < n:
                        sb = substs[brel]
                        nb = sb if (all_closed or depth == 0) else self.shift(sb, depth, 0)
                    else:
                        nb = self.bvar(bid - n)
            elif (_s32(self.recs[rec_index(b) << 2]) >> 4) <= depth:
                nb = b
            else:
                bkey = _pack_key(b, chain, depth)
                br = self._multi_memo.get(bkey, 0) if bkey != 0 else 0
                nb = br if br != 0 else self._instantiate_multi(b, substs, n, chain, depth, all_closed)
            r = h if (na == a and nb == b) else self.cons_app(na, nb)
        elif kind == KIND_LAMBDA or kind == KIND_FORALL:
            na = a if self.loose_bvar_range(a) <= depth else self._instantiate_multi(a, substs, n, chain, depth, all_closed)
            nb = b if self.loose_bvar_range(b) <= depth + 1 else self._instantiate_multi(b, substs, n, chain, depth + 1, all_closed)
            r = h if (na == a and nb == b) else self.cons(kind, na, nb, _s32(self.recs[base + F_INFO]))
        elif kind == KIND_PROJ:
            na = self._instantiate_multi(a, substs, n, chain, depth, all_closed)
            if na == a:
                r = h
            else:
                r = self.cons(KIND_PROJ, na, b, _s32(self.recs[base + F_INFO]))
        else:
            assert kind == KIND_LET
            value = self.field_a(b)
            body = self.field_b(b)
            na = self._instantiate_multi(a, substs, n, chain, depth, all_closed)
            nv = self._instantiate_multi(value, substs, n, chain, depth, all_closed)
            nbody = self._instantiate_multi(body, substs, n, chain, depth + 1, all_closed)
            if na == a and nv == value and nbody == body:
                r = h
            else:
                pair = self.cons(KIND_PAIR, nv, nbody)
                r = self.cons(KIND_LET, na, pair, _s32(self.recs[base + F_INFO]))
        if key != 0:
            self._multi_memo.set(key, r)
        else:
            self._multi_memo.set_wide(h, chain, depth, r)
        return r

    def shift(self, h, count, depth=0):
        """
        ``h`` with every bound variable at or above ``depth`` moved up
        by ``count`` (it is being placed under ``count`` more binders).
        """
        if count == 0 or self.loose_bvar_range(h) <= depth:
            return h
        if is_leaf(h):
            return self.bvar(((_s32(self.leaf_meta[leaf_index(h)]) >> 1) - 1) + count)
        key = _pack_key(h, count, depth)
        if key != 0:
            r = self._shift_memo.get(key, 0)
        else:
            r = self._shift_memo.get_wide(h, count, depth)
        if r != 0:
            return r
        recs = self.recs
        base = rec_index(h) << 2
        kind = _s32(recs[base]) & _KIND_MASK
        a = _s32(recs[base + F_A])
        b = _s32(recs[base + F_B])
        info = _s32(recs[base + F_INFO])
        if kind == KIND_APP:
            if is_leaf(a):
                alo = _s32(self.leaf_meta[leaf_index(a)]) >> 1
                na = a if alo <= depth else self.bvar(alo - 1 + count)
            elif (_s32(recs[rec_index(a) << 2]) >> 4) <= depth:
                na = a
            else:
                na = self.shift(a, count, depth)
            if is_leaf(b):
                blo = _s32(self.leaf_meta[leaf_index(b)]) >> 1
                nb = b if blo <= depth else self.bvar(blo - 1 + count)
            elif (_s32(self.recs[rec_index(b) << 2]) >> 4) <= depth:
                nb = b
            else:
                nb = self.shift(b, count, depth)
            r = self.cons_app(na, nb)
        elif kind == KIND_LAMBDA or kind == KIND_FORALL:
            na = a if self.loose_bvar_range(a) <= depth else self.shift(a, count, depth)
            nb = b if self.loose_bvar_range(b) <= depth + 1 else self.shift(b, count, depth + 1)
            r = self.cons(kind, na, nb, info)
        elif kind == KIND_PROJ:
            r = self.cons(
                KIND_PROJ, self.shift(a, count, depth), b, info,
            )
        else:
            assert kind == KIND_LET
            value = self.field_a(b)
            body = self.field_b(b)
            na = a if self.loose_bvar_range(a) <= depth else self.shift(a, count, depth)
            nv = value if self.loose_bvar_range(value) <= depth else self.shift(value, count, depth)
            nbody = body if self.loose_bvar_range(body) <= depth + 1 else self.shift(body, count, depth + 1)
            pair = self.cons(KIND_PAIR, nv, nbody)
            r = self.cons(KIND_LET, na, pair, info)
        if key != 0:
            self._shift_memo.set(key, r)
        else:
            self._shift_memo.set_wide(h, count, depth, r)
        return r

    def bind_fvar(self, h, fvar, depth=0):
        """
        ``h`` with the free variable leaf ``fvar`` abstracted to the
        bound variable ``depth``: the inverse of opening a binder.
        """
        if not self.has_fvar(h):
            return h
        if is_leaf(h):
            if h == fvar:
                return self.bvar(depth)
            return h
        key = _pack_key(h, fvar, depth)
        if key != 0:
            r = self._bind_memo.get(key, 0)
        else:
            r = self._bind_memo.get_wide(h, fvar, depth)
        if r != 0:
            return r
        gen = self._next_call_epoch()
        try:
            r = self._bind_fvar_oneshot(h, fvar, depth, gen)
        finally:
            self._subst_top = 0
            if self._call_memo.size > 0:
                self._call_memo.clear()
        if key != 0:
            self._bind_memo.set(key, r)
        else:
            self._bind_memo.set_wide(h, fvar, depth, r)
        return r

    def bind_fvars(self, h, fvars, depth=0, count=-1):
        """
        ``h`` with the first ``count`` free variables in ``fvars`` (in binding
        order) abstracted in one pass: ``fvars[count - 1]`` becomes ``depth``,
        ``fvars[0]`` becomes ``depth + count - 1``.
        """
        n = len(fvars) if count < 0 else count
        if n == 1:
            return self.bind_fvar(h, fvars[0], depth)
        if n == 0 or not self.has_fvar(h):
            return h
        if is_leaf(h):
            j = 0
            while j < n:
                if fvars[j] == h:
                    return self.bvar(depth + n - 1 - j)
                j += 1
            return h
        lo = fvars[0]
        hi = lo
        j = 1
        while j < n:
            fj = fvars[j]
            if fj < lo:
                lo = fj
            elif fj > hi:
                hi = fj
            j += 1
        self._bind_lo = lo
        self._bind_span = r_uint(hi - lo)
        gen = self._next_call_epoch()
        try:
            return self._bind_fvars_oneshot(h, fvars, n, depth, gen)
        finally:
            self._subst_top = 0
            if self._call_memo.size > 0:
                self._call_memo.clear()


def _install_inst_family(arena_cls):
    """Import-time factory installing the 9 instantiation walkers across
    `source in ('single', 'buf', 'rev')` and `mode in ('d0', 'closed', 'oneshot')`
    plus outlined `_non_app` helpers onto `ExprArena`."""
    def _make_walker(source, mode):
        is_single = (source == 'single')
        is_buf = (source == 'buf')
        is_d0 = (mode == 'd0')
        is_closed = (mode == 'closed')
        is_oneshot = (mode == 'oneshot')

        @always_inline
        def _leaf_subst(self, x, sub, buf, start, substs, n, depth, all_closed):
            if is_d0:
                m = _s32(self.leaf_meta[leaf_index(x)])
                if m <= 1:
                    return x
                bid = (m >> 1) - 1
                if is_single:
                    return sub if bid == 0 else self.bvar(bid - 1)
                if is_buf:
                    return _s32(buf[start + bid]) if bid < n else self.bvar(bid - n)
                return substs[n - 1 - bid] if bid < n else self.bvar(bid - n)
            lo = _s32(self.leaf_meta[leaf_index(x)]) >> 1
            if lo <= depth:
                return x
            bid = lo - 1
            if is_single:
                if bid == depth:
                    if is_closed:
                        return sub
                    return sub if all_closed else self.shift(sub, depth, 0)
                return self.bvar(bid - 1)
            rel = bid - depth
            if rel < n:
                s = _s32(buf[start + rel]) if is_buf else substs[n - 1 - rel]
                if is_closed:
                    return s
                return s if all_closed else self.shift(s, depth, 0)
            return self.bvar(bid - n)

        @always_inline
        def _is_closed_hdr(hdr, depth):
            if is_d0:
                return hdr < 16
            return (hdr >> 4) <= depth

        @always_inline
        def _rec(self, x, sub, buf, start, substs, n, tag, depth, gen, all_closed):
            if is_single:
                if is_d0:
                    return self._inst_d0(x, sub, tag)
                if is_closed:
                    return self._inst_closed(x, sub, tag)
                return self._inst_oneshot(x, sub, depth, gen, all_closed)
            if is_buf:
                if is_d0:
                    return self._inst_multi_buf_d0(x, buf, start, n, tag)
                if is_closed:
                    return self._inst_multi_buf_closed(x, buf, start, n, tag)
                return self._inst_multi_buf_oneshot(x, start, n, depth, gen, all_closed)
            if is_d0:
                return self._inst_multi_rev_d0(x, substs, n, tag)
            if is_closed:
                return self._inst_multi_rev_closed(x, substs, n, tag)
            return self._inst_multi_rev_oneshot(x, substs, n, depth, gen, all_closed)

        @always_inline
        def _rec_body_d1(self, body, sub, buf, start, substs, n, tag, depth, gen, all_closed):
            if is_single:
                if is_d0:
                    if self.loose_bvar_range(sub) == 0:
                        return self._inst_closed(body, sub, tag | 1)
                    return self._inst_oneshot(body, sub, 1, tag >> 8, False)
                d1 = depth + 1
                if is_closed:
                    if d1 < 256:
                        return self._inst_closed(body, sub, tag + 1)
                    return self._inst_oneshot(body, sub, d1, tag >> 8, True)
                return self._inst_oneshot(body, sub, d1, gen, all_closed)
            if is_d0:
                ac = self._inst_all_closed
                if ac < 0:
                    if is_buf:
                        ac = 1 if self._buf_all_closed(buf, start, n) else 0
                    else:
                        ac = 1 if self._list_all_closed(substs, n) else 0
                    self._inst_all_closed = ac
                if ac != 0:
                    if is_buf:
                        return self._inst_multi_buf_closed(body, buf, start, n, tag | 1)
                    return self._inst_multi_rev_closed(body, substs, n, tag | 1)
                if is_buf:
                    return self._inst_multi_buf_oneshot(body, start, n, 1, tag >> 8, False)
                return self._inst_multi_rev_oneshot(body, substs, n, 1, tag >> 8, False)
            d1 = depth + 1
            if is_closed:
                if d1 < 256:
                    if is_buf:
                        return self._inst_multi_buf_closed(body, buf, start, n, tag + 1)
                    return self._inst_multi_rev_closed(body, substs, n, tag + 1)
                if is_buf:
                    return self._inst_multi_buf_oneshot(body, start, n, d1, tag >> 8, True)
                return self._inst_multi_rev_oneshot(body, substs, n, d1, tag >> 8, True)
            if is_buf:
                return self._inst_multi_buf_oneshot(body, start, n, d1, gen, all_closed)
            return self._inst_multi_rev_oneshot(body, substs, n, d1, gen, all_closed)

        @always_inline
        def _store_slot(self, ri, h, tag, depth, gen, r):
            if is_d0:
                self.call_slot[ri] = (tag << 32) | r
            elif is_closed:
                call_slot = self.call_slot
                if (call_slot[ri] >> 40) != (tag >> 8):
                    call_slot[ri] = (tag << 32) | r
                else:
                    self._call_memo.set((h << 16) | depth, r)
            else:
                if tag != 0:
                    call_slot = self.call_slot
                    if (call_slot[ri] >> 40) != gen:
                        call_slot[ri] = (tag << 32) | r
                    else:
                        self._call_memo.set((h << 16) | depth, r)
                elif depth < (1 << 16):
                    self._call_memo.set((h << 16) | depth, r)

        @always_inline
        def _non_app_body(self, h, ri, kind, a, b, sub, buf, start, substs, n, tag, depth, gen, all_closed):
            if kind == KIND_LAMBDA or kind == KIND_FORALL:
                if is_leaf(a):
                    na = _leaf_subst(self, a, sub, buf, start, substs, n, depth, all_closed)
                else:
                    ari = rec_index(a)
                    if _is_closed_hdr(_s32(self.recs[ari << 2]), depth):
                        na = a
                    else:
                        if not is_oneshot:
                            aentry = self.call_slot[ari]
                            if (aentry >> 32) == tag:
                                na = aentry & _TABLE_SLOT_MASK
                            else:
                                na = _rec(self, a, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                        else:
                            aentry = self.call_slot[ari] if tag != 0 else 0
                            if tag != 0 and (aentry >> 32) == tag:
                                na = aentry & _TABLE_SLOT_MASK
                            else:
                                na = _rec(self, a, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                d1 = 1 if is_d0 else depth + 1
                if is_single and is_d0:
                    if self.loose_bvar_range(b) <= 1:
                        nb = b
                    else:
                        nb = _rec_body_d1(self, b, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                elif is_leaf(b):
                    blo = _s32(self.leaf_meta[leaf_index(b)]) >> 1
                    if blo <= d1:
                        nb = b
                    else:
                        bid = blo - 1
                        if is_single:
                            if bid == d1:
                                if is_closed:
                                    nb = sub
                                else:
                                    nb = sub if all_closed else self.shift(sub, d1, 0)
                            else:
                                nb = self.bvar(bid - 1)
                        else:
                            brel = bid - d1
                            if brel < n:
                                bsub = _s32(buf[start + brel]) if is_buf else substs[n - 1 - brel]
                                if is_closed:
                                    nb = bsub
                                elif is_d0:
                                    nb = bsub if self.loose_bvar_range(bsub) == 0 else self.shift(bsub, 1, 0)
                                else:
                                    nb = bsub if all_closed else self.shift(bsub, d1, 0)
                            else:
                                nb = self.bvar(bid - n)
                elif (_s32(self.recs[rec_index(b) << 2]) >> 4) <= d1:
                    nb = b
                else:
                    nb = _rec_body_d1(self, b, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                if na == a and nb == b:
                    return h
                return self.cons(kind, na, nb, _s32(self.recs[(ri << 2) + F_INFO]))
            if kind == KIND_PROJ:
                na = _rec(self, a, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                if na == a:
                    return h
                return self.cons(KIND_PROJ, na, b, _s32(self.recs[(ri << 2) + F_INFO]))
            assert kind == KIND_LET
            value = self.field_a(b)
            body = self.field_b(b)
            na = _rec(self, a, sub, buf, start, substs, n, tag, depth, gen, all_closed)
            nv = _rec(self, value, sub, buf, start, substs, n, tag, depth, gen, all_closed)
            d1 = 1 if is_d0 else depth + 1
            if not is_oneshot and self.loose_bvar_range(body) <= d1:
                nbody = body
            else:
                nbody = _rec_body_d1(
                    self, body, sub, buf, start, substs, n, tag, depth, gen, all_closed,
                )
            if na == a and nv == value and nbody == body:
                return h
            pair = self.cons(KIND_PAIR, nv, nbody)
            return self.cons(KIND_LET, na, pair, _s32(self.recs[(ri << 2) + F_INFO]))

        non_app_helper = None
        if not is_oneshot:
            if is_single:
                @dont_inline
                def _non_app_fn(self, h, sub, tag):
                    ri = rec_index(h)
                    recs = self.recs
                    base = ri << 2
                    kind = _s32(recs[base]) & _KIND_MASK
                    a = _s32(recs[base + F_A])
                    b = _s32(recs[base + F_B])
                    d = 0 if is_d0 else (tag & 0xFF)
                    r = _non_app_body(
                        self, h, ri, kind, a, b, sub, None, 0, None, 1,
                        tag, d, 0, True,
                    )
                    _store_slot(self, ri, h, tag, d, 0, r)
                    return r
            elif is_buf:
                @dont_inline
                def _non_app_fn(self, h, start, n, tag):
                    ri = rec_index(h)
                    recs = self.recs
                    base = ri << 2
                    kind = _s32(recs[base]) & _KIND_MASK
                    a = _s32(recs[base + F_A])
                    b = _s32(recs[base + F_B])
                    d = 0 if is_d0 else (tag & 0xFF)
                    r = _non_app_body(
                        self, h, ri, kind, a, b, 0, self._spine_buf, start, None, n,
                        tag, d, 0, True,
                    )
                    _store_slot(self, ri, h, tag, d, 0, r)
                    return r
            else:
                @dont_inline
                def _non_app_fn(self, h, substs, n, tag):
                    ri = rec_index(h)
                    recs = self.recs
                    base = ri << 2
                    kind = _s32(recs[base]) & _KIND_MASK
                    a = _s32(recs[base + F_A])
                    b = _s32(recs[base + F_B])
                    d = 0 if is_d0 else (tag & 0xFF)
                    r = _non_app_body(
                        self, h, ri, kind, a, b, 0, None, 0, substs, n,
                        tag, d, 0, True,
                    )
                    _store_slot(self, ri, h, tag, d, 0, r)
                    return r
            non_app_helper = _non_app_fn

        @always_inline
        def _body(self, h, sub, buf, start, substs, n, tag, depth, gen, all_closed):
            if is_closed:
                depth = tag & 0xFF
            if is_leaf(h):
                return _leaf_subst(self, h, sub, buf, start, substs, n, depth, all_closed)
            ri = rec_index(h)
            recs = self.recs
            base = ri << 2
            hdr = _s32(recs[base])
            if _is_closed_hdr(hdr, depth):
                return h
            call_slot = self.call_slot
            if is_d0:
                entry = call_slot[ri]
                if (entry >> 32) == tag:
                    return entry & _TABLE_SLOT_MASK
            elif is_closed:
                entry = call_slot[ri]
                if (entry >> 32) == tag:
                    return entry & _TABLE_SLOT_MASK
                if (entry >> 40) == (tag >> 8):
                    r = self._call_memo.get((h << 16) | depth, 0)
                    if r != 0:
                        return r
            else:
                if depth < 256:
                    tag = (gen << 8) | depth
                    entry = call_slot[ri]
                    if (entry >> 32) == tag:
                        return entry & _TABLE_SLOT_MASK
                    if (entry >> 40) == gen:
                        r = self._call_memo.get((h << 16) | depth, 0)
                        if r != 0:
                            return r
                else:
                    tag = 0
                    if depth < (1 << 16):
                        r = self._call_memo.get((h << 16) | depth, 0)
                        if r != 0:
                            return r
            kind = hdr & _KIND_MASK
            if not is_oneshot and kind != KIND_APP:
                if is_single:
                    return non_app_helper(self, h, sub, tag)
                if is_buf:
                    return non_app_helper(self, h, start, n, tag)
                return non_app_helper(self, h, substs, n, tag)
            a = _s32(recs[base + F_A])
            b = _s32(recs[base + F_B])
            if not is_oneshot or kind == KIND_APP:
                if is_leaf(a):
                    na = _leaf_subst(self, a, sub, buf, start, substs, n, depth, all_closed)
                else:
                    ari = rec_index(a)
                    ahdr = _s32(recs[ari << 2])
                    if _is_closed_hdr(ahdr, depth):
                        na = a
                    elif (ahdr & _KIND_MASK) != KIND_APP:
                        if not is_oneshot:
                            aentry = call_slot[ari]
                            if (aentry >> 32) == tag:
                                na = aentry & _TABLE_SLOT_MASK
                            else:
                                na = _rec(self, a, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                        else:
                            aentry = call_slot[ari] if tag != 0 else 0
                            if tag != 0 and (aentry >> 32) == tag:
                                na = aentry & _TABLE_SLOT_MASK
                            else:
                                na = _rec(self, a, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                    else:
                        smark = self._subst_top
                        stop = smark
                        cur = a
                        while True:
                            if is_leaf(cur):
                                na = _leaf_subst(self, cur, sub, buf, start, substs, n, depth, all_closed)
                                break
                            cri = rec_index(cur)
                            chdr = _s32(recs[cri << 2])
                            if _is_closed_hdr(chdr, depth):
                                na = cur
                                break
                            if is_d0:
                                centry = call_slot[cri]
                                if (centry >> 32) == tag:
                                    na = centry & _TABLE_SLOT_MASK
                                    break
                            elif is_closed:
                                centry = call_slot[cri]
                                if (centry >> 32) == tag:
                                    na = centry & _TABLE_SLOT_MASK
                                    break
                                if (centry >> 40) == (tag >> 8):
                                    cr = self._call_memo.get((cur << 16) | depth, 0)
                                    if cr != 0:
                                        na = cr
                                        break
                            else:
                                if tag != 0:
                                    centry = call_slot[cri]
                                    if (centry >> 32) == tag:
                                        na = centry & _TABLE_SLOT_MASK
                                        break
                                    if (centry >> 40) == gen:
                                        cr = self._call_memo.get((cur << 16) | depth, 0)
                                        if cr != 0:
                                            na = cr
                                            break
                                elif depth < (1 << 16):
                                    cr = self._call_memo.get((cur << 16) | depth, 0)
                                    if cr != 0:
                                        na = cr
                                        break
                            if (chdr & _KIND_MASK) != KIND_APP:
                                self._subst_top = stop
                                na = _rec(self, cur, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                                break
                            if stop == self._subst_cap:
                                self._grow_subst_stack(stop)
                            self._subst_stack[stop] = _u32(cur if is_oneshot else cri)
                            stop += 1
                            cur = _s32(recs[(cri << 2) + F_A])
                        while stop > smark:
                            stop -= 1
                            if is_oneshot:
                                node = _s32(self._subst_stack[stop])
                                nri = rec_index(node)
                                recs = self.recs
                                nbase = nri << 2
                                old_a = _s32(recs[nbase + F_A])
                                old_b = _s32(recs[nbase + F_B])
                            else:
                                nri = _s32(self._subst_stack[stop])
                                recs = self.recs
                                old_b = _s32(recs[(nri << 2) + F_B])
                            if is_leaf(old_b):
                                nb2 = _leaf_subst(self, old_b, sub, buf, start, substs, n, depth, all_closed)
                            else:
                                bri2 = rec_index(old_b)
                                if _is_closed_hdr(_s32(recs[bri2 << 2]), depth):
                                    nb2 = old_b
                                else:
                                    if not is_oneshot:
                                        bentry2 = self.call_slot[bri2]
                                        if (bentry2 >> 32) == tag:
                                            nb2 = bentry2 & _TABLE_SLOT_MASK
                                        else:
                                            self._subst_top = stop
                                            nb2 = _rec(self, old_b, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                                    else:
                                        bentry2 = self.call_slot[bri2] if tag != 0 else 0
                                        if tag != 0 and (bentry2 >> 32) == tag:
                                            nb2 = bentry2 & _TABLE_SLOT_MASK
                                        else:
                                            self._subst_top = stop
                                            nb2 = _rec(self, old_b, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                            if is_oneshot:
                                na = node if (na == old_a and nb2 == old_b) else self.cons_app(na, nb2)
                                if tag != 0:
                                    call_slot = self.call_slot
                                    if (call_slot[nri] >> 40) != gen:
                                        call_slot[nri] = (tag << 32) | na
                                    else:
                                        self._call_memo.set((node << 16) | depth, na)
                                elif depth < (1 << 16):
                                    self._call_memo.set((node << 16) | depth, na)
                            elif is_d0:
                                na = self.cons_app(na, nb2)
                                self.call_slot[nri] = (tag << 32) | na
                            else:
                                na = self.cons_app(na, nb2)
                                call_slot = self.call_slot
                                if (call_slot[nri] >> 40) != (tag >> 8):
                                    call_slot[nri] = (tag << 32) | na
                                else:
                                    self._call_memo.set((rec_id(nri) << 16) | depth, na)
                        self._subst_top = smark
                if is_leaf(b):
                    nb = _leaf_subst(self, b, sub, buf, start, substs, n, depth, all_closed)
                else:
                    bri = rec_index(b)
                    if _is_closed_hdr(_s32(self.recs[bri << 2]), depth):
                        nb = b
                    else:
                        if not is_oneshot:
                            bentry = self.call_slot[bri]
                            if (bentry >> 32) == tag:
                                nb = bentry & _TABLE_SLOT_MASK
                            else:
                                nb = _rec(self, b, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                        else:
                            bentry = self.call_slot[bri] if tag != 0 else 0
                            if tag != 0 and (bentry >> 32) == tag:
                                nb = bentry & _TABLE_SLOT_MASK
                            else:
                                nb = _rec(self, b, sub, buf, start, substs, n, tag, depth, gen, all_closed)
                r = (h if (na == a and nb == b) else self.cons_app(na, nb)) if is_oneshot else self.cons_app(na, nb)
            else:
                r = _non_app_body(
                    self, h, ri, kind, a, b, sub, buf, start, substs, n,
                    tag, depth, gen, all_closed,
                )
            _store_slot(self, ri, h, tag, depth, gen, r)
            return r

        if is_single:
            if is_d0:
                def fn(self, h, sub, tag):
                    return _body(self, h, sub, None, 0, None, 1, tag, 0, 0, True)
                fn.__name__ = "_inst_d0"
            elif is_closed:
                def fn(self, h, sub, tag):
                    return _body(self, h, sub, None, 0, None, 1, tag, 0, 0, True)
                fn.__name__ = "_inst_closed"
            else:
                @dont_inline
                def fn(self, h, sub, depth, gen, sub_closed):
                    return _body(self, h, sub, None, 0, None, 1, 0, depth, gen, sub_closed)
                fn.__name__ = "_inst_oneshot"
        elif is_buf:
            if is_d0:
                def fn(self, h, buf, start, n, tag):
                    return _body(self, h, 0, buf, start, None, n, tag, 0, 0, True)
                fn.__name__ = "_inst_multi_buf_d0"
            elif is_closed:
                def fn(self, h, buf, start, n, tag):
                    return _body(self, h, 0, buf, start, None, n, tag, 0, 0, True)
                fn.__name__ = "_inst_multi_buf_closed"
            else:
                @dont_inline
                def fn(self, h, start, n, depth, gen, all_closed):
                    return _body(self, h, 0, self._spine_buf, start, None, n, 0, depth, gen, all_closed)
                fn.__name__ = "_inst_multi_buf_oneshot"
        else:
            if is_d0:
                def fn(self, h, substs, n, tag):
                    return _body(self, h, 0, None, 0, substs, n, tag, 0, 0, True)
                fn.__name__ = "_inst_multi_rev_d0"
            elif is_closed:
                def fn(self, h, substs, n, tag):
                    return _body(self, h, 0, None, 0, substs, n, tag, 0, 0, True)
                fn.__name__ = "_inst_multi_rev_closed"
            else:
                @dont_inline
                def fn(self, h, substs, n, depth, gen, all_closed):
                    return _body(self, h, 0, None, 0, substs, n, 0, depth, gen, all_closed)
                fn.__name__ = "_inst_multi_rev_oneshot"
        if non_app_helper is not None:
            non_app_helper.__name__ = fn.__name__ + "_non_app"
        return fn, non_app_helper

    for source, modes in (
        ('single', ('d0', 'closed', 'oneshot')),
        ('buf', ('d0', 'closed', 'oneshot')),
        ('rev', ('d0', 'closed', 'oneshot')),
    ):
        for mode in modes:
            fn, non_app_helper = _make_walker(source, mode)
            setattr(arena_cls, fn.__name__, fn)
            if non_app_helper is not None:
                setattr(arena_cls, non_app_helper.__name__, non_app_helper)


def _install_bind_fvar_family(arena_cls):
    """Import-time factory installing `_bind_fvar_oneshot` and
    `_bind_fvars_oneshot` onto `ExprArena`."""
    def _make_bind(multi):

        @always_inline
        def _leaf_bind(self, x, fvar, fvars, n, depth, bind_lo, bind_span):
            if not multi:
                return self.bvar(depth) if x == fvar else x
            if r_uint(x - bind_lo) <= bind_span:
                j = 0
                while j < n:
                    if fvars[j] == x:
                        return self.bvar(depth + n - 1 - j)
                    j += 1
            return x

        @always_inline
        def _rec(self, x, fvar, fvars, n, depth, gen):
            if not multi:
                return self._bind_fvar_oneshot(x, fvar, depth, gen)
            return self._bind_fvars_oneshot(x, fvars, n, depth, gen)

        @always_inline
        def _body(self, h, fvar, fvars, n, depth, gen):
            if multi:
                if is_leaf(h):
                    return _leaf_bind(self, h, fvar, fvars, n, depth, self._bind_lo, self._bind_span)
                if not self.has_fvar(h):
                    return h
            else:
                if not self.has_fvar(h):
                    return h
                if is_leaf(h):
                    return self.bvar(depth) if h == fvar else h
            ri = rec_index(h)
            if depth < 256:
                tag = (gen << 8) | depth
                entry = self.call_slot[ri]
                if (entry >> 32) == tag:
                    return entry & _TABLE_SLOT_MASK
                if (entry >> 40) == gen:
                    r = self._call_memo.get((h << 16) | depth, 0)
                    if r != 0:
                        return r
            else:
                tag = 0
                if depth < (1 << 16):
                    r = self._call_memo.get((h << 16) | depth, 0)
                    if r != 0:
                        return r
            recs = self.recs
            base = ri << 2
            kind = _s32(recs[base]) & _KIND_MASK
            a = _s32(recs[base + F_A])
            b = _s32(recs[base + F_B])
            info = _s32(recs[base + F_INFO])
            if kind == KIND_APP:
                bind_lo = self._bind_lo if multi else 0
                bind_span = self._bind_span if multi else r_uint(0)
                if is_leaf(a):
                    na = _leaf_bind(self, a, fvar, fvars, n, depth, bind_lo, bind_span)
                else:
                    ari = rec_index(a)
                    ahdr = _s32(recs[ari << 2])
                    if (ahdr & 8) == 0:
                        na = a
                    elif (ahdr & _KIND_MASK) != KIND_APP:
                        if multi and tag != 0 and (self.call_slot[ari] >> 32) == tag:
                            na = self.call_slot[ari] & _TABLE_SLOT_MASK
                        else:
                            na = _rec(self, a, fvar, fvars, n, depth, gen)
                    else:
                        smark = self._subst_top
                        stop = smark
                        cur = a
                        call_slot = self.call_slot
                        while True:
                            if is_leaf(cur):
                                na = _leaf_bind(self, cur, fvar, fvars, n, depth, bind_lo, bind_span)
                                break
                            cri = rec_index(cur)
                            chdr = _s32(recs[cri << 2])
                            if (chdr & 8) == 0:
                                na = cur
                                break
                            if tag != 0:
                                centry = call_slot[cri]
                                if (centry >> 32) == tag:
                                    na = centry & _TABLE_SLOT_MASK
                                    break
                                if (centry >> 40) == gen:
                                    cr = self._call_memo.get((cur << 16) | depth, 0)
                                    if cr != 0:
                                        na = cr
                                        break
                            elif depth < (1 << 16):
                                cr = self._call_memo.get((cur << 16) | depth, 0)
                                if cr != 0:
                                    na = cr
                                    break
                            if (chdr & _KIND_MASK) != KIND_APP:
                                self._subst_top = stop
                                na = _rec(self, cur, fvar, fvars, n, depth, gen)
                                break
                            if stop == self._subst_cap:
                                self._grow_subst_stack(stop)
                            self._subst_stack[stop] = _u32(cur)
                            stop += 1
                            cur = _s32(recs[(cri << 2) + F_A])
                        self._subst_top = stop
                        while stop > smark:
                            stop -= 1
                            node = _s32(self._subst_stack[stop])
                            self._subst_top = stop
                            nri = rec_index(node)
                            recs = self.recs
                            nbase = nri << 2
                            old_a = _s32(recs[nbase + F_A])
                            old_b = _s32(recs[nbase + F_B])
                            if is_leaf(old_b):
                                nb2 = _leaf_bind(self, old_b, fvar, fvars, n, depth, bind_lo, bind_span)
                            else:
                                bri2 = rec_index(old_b)
                                if (_s32(recs[bri2 << 2]) & 8) == 0:
                                    nb2 = old_b
                                elif tag != 0 and (self.call_slot[bri2] >> 32) == tag:
                                    nb2 = self.call_slot[bri2] & _TABLE_SLOT_MASK
                                else:
                                    nb2 = _rec(self, old_b, fvar, fvars, n, depth, gen)
                            na = node if (na == old_a and nb2 == old_b) else self.cons_app(na, nb2)
                            if tag != 0:
                                call_slot = self.call_slot
                                if (call_slot[nri] >> 40) != gen:
                                    call_slot[nri] = (tag << 32) | na
                                else:
                                    self._call_memo.set((node << 16) | depth, na)
                            elif depth < (1 << 16):
                                self._call_memo.set((node << 16) | depth, na)
                if is_leaf(b):
                    nb = _leaf_bind(self, b, fvar, fvars, n, depth, bind_lo, bind_span)
                else:
                    bri = rec_index(b)
                    if (_s32(self.recs[bri << 2]) & 8) == 0:
                        nb = b
                    elif tag != 0 and (self.call_slot[bri] >> 32) == tag:
                        nb = self.call_slot[bri] & _TABLE_SLOT_MASK
                    else:
                        nb = _rec(self, b, fvar, fvars, n, depth, gen)
                r = h if (na == a and nb == b) else self.cons_app(na, nb)
            elif kind == KIND_LAMBDA or kind == KIND_FORALL:
                na = a if not self.has_fvar(a) else _rec(self, a, fvar, fvars, n, depth, gen)
                nb = b if not self.has_fvar(b) else _rec(self, b, fvar, fvars, n, depth + 1, gen)
                r = h if (na == a and nb == b) else self.cons(kind, na, nb, info)
            elif kind == KIND_PROJ:
                na = _rec(self, a, fvar, fvars, n, depth, gen)
                r = h if na == a else self.cons(KIND_PROJ, na, b, info)
            else:
                assert kind == KIND_LET
                value = self.field_a(b)
                body = self.field_b(b)
                na = _rec(self, a, fvar, fvars, n, depth, gen)
                nv = _rec(self, value, fvar, fvars, n, depth, gen)
                nbody = _rec(self, body, fvar, fvars, n, depth + 1, gen)
                if na == a and nv == value and nbody == body:
                    r = h
                else:
                    pair = self.cons(KIND_PAIR, nv, nbody)
                    r = self.cons(KIND_LET, na, pair, info)
            if tag != 0:
                call_slot = self.call_slot
                if (call_slot[ri] >> 40) != gen:
                    call_slot[ri] = (tag << 32) | r
                else:
                    self._call_memo.set((h << 16) | depth, r)
            elif depth < (1 << 16):
                self._call_memo.set((h << 16) | depth, r)
            return r

        if not multi:
            def _bind_fvar_oneshot(self, h, fvar, depth, gen):
                return _body(self, h, fvar, None, 1, depth, gen)
            return _bind_fvar_oneshot

        def _bind_fvars_oneshot(self, h, fvars, n, depth, gen):
            return _body(self, h, 0, fvars, n, depth, gen)
        return _bind_fvars_oneshot

    arena_cls._bind_fvar_oneshot = _make_bind(False)
    arena_cls._bind_fvars_oneshot = _make_bind(True)
