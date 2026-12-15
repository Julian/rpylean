"""
Substitution, de Bruijn shifting, and fvar-binding mixin and factories
for `ExprArena`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rarithmetic import r_uint

from rpylean._kernel._ll import (
    _INFO_MASK,
    _KIND_MASK,
    _TABLE_SLOT_MASK,
    F_A,
    F_B,
    F_INFO,
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PAIR,
    KIND_PROJ,
    IntMap,
    _grow_u32_uninit,
    _pack_key,
    _s32,
    _u32,
    _zero_words,
    is_leaf,
    leaf_index,
    rec_index,
)


class _SubstMixin(object):
    """ExprArena substitution, de Bruijn shifting, and fvar binding."""

    # ---- substitution ----------------------------------------------------

    @always_inline
    def _next_call_epoch(self):
        gen = self._call_epoch + 1
        if gen >= (1 << 23):
            gen = self._wrap_call_epoch()
        self._call_epoch = gen
        return gen

    @dont_inline
    def _wrap_call_epoch(self):
        _zero_words(self.call_slot, self.cap)
        if self._ctx_gens is not None:
            self._ctx_gens.clear()
        self._last_ctx_chain = 0
        self._last_ctx_gen = 0
        return 1

    @dont_inline
    def _get_ctx_gen(self, chain):
        ctx_gens = self._ctx_gens
        ctx_gen = ctx_gens.get(chain, 0) if ctx_gens is not None else 0
        if ctx_gen == 0:
            ctx_gen = self._next_call_epoch()
            if ctx_gens is None:
                ctx_gens = self._ctx_gens = IntMap(
                    1 << 6, keep_cap=1 << 10, limit=1 << 16,
                )
            ctx_gens.set(chain, ctx_gen)
        self._last_ctx_chain = chain
        self._last_ctx_gen = ctx_gen
        return ctx_gen

    @always_inline
    def _buf_all_closed(self, base, n):
        buf = self._spine_buf
        i = 0
        while i < n:
            if self.loose_bvar_range(_s32(buf[base + i])) != 0:
                return False
            i += 1
        return True

    @dont_inline
    def _instantiate_depth(self, h, sub, depth):
        """Out-of-line `depth > 0` single substitution so `instantiate(..., 0)`
        stays constant-folded to `depth == 0` across all hot callers."""
        if self.loose_bvar_range(h) <= depth:
            return h
        if is_leaf(h):
            id = (_s32(self.leaf_meta[leaf_index(h)]) >> 1) - 1
            if id == depth:
                return sub if self.loose_bvar_range(sub) == 0 else self.shift(sub, depth, 0)
            return self.bvar(id - 1)
        key = _pack_key(h, sub, depth)
        r = self._inst_memo.get_packed(key, h, sub, depth)
        if r != 0:
            return r
        gen = self._next_call_epoch()
        try:
            sc = self.loose_bvar_range(sub) == 0
            if sc and depth < 256:
                r = self._inst_closed(h, sub, (gen << 8) | depth)
            else:
                r = self._inst_oneshot(h, sub, depth, gen, sc)
        finally:
            self._subst_top = 0
            if self._call_memo.size > 0:
                self._call_memo.clear()
        self._inst_memo.set_packed(key, h, sub, depth, r)
        return r

    def instantiate(self, h, sub, depth=0):
        """
        ``h`` with ``sub`` substituted for the bound variable ``depth``
        and every looser bound variable moved down by one (the binder
        that bound it is gone).
        """
        if depth != 0:
            return self._instantiate_depth(h, sub, depth)
        if self.loose_bvar_range(h) == 0:
            return h
        if is_leaf(h):
            id = (_s32(self.leaf_meta[leaf_index(h)]) >> 1) - 1
            return sub if id == 0 else self.bvar(id - 1)
        key = _pack_key(h, sub, 0)
        r = self._inst_memo.get_packed(key, h, sub, 0)
        if r != 0:
            return r
        gen = self._next_call_epoch()
        try:
            r = self._inst_d0(h, sub, gen << 8)
        finally:
            self._subst_top = 0
            if self._call_memo.size > 0:
                self._call_memo.clear()
        self._inst_memo.set_packed(key, h, sub, 0, r)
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

    @dont_inline
    def _instantiate_multi_buf_depth(self, h, start, count, depth):
        """Out-of-line `depth > 0` multi-substitution so
        `instantiate_multi_buf(..., 0)` stays constant-folded to `depth == 0`."""
        buf = self._spine_buf
        if count == 1:
            return self._instantiate_depth(h, _s32(buf[start]), depth)
        if count == 0 or self.loose_bvar_range(h) <= depth:
            return h
        if is_leaf(h):
            id = (_s32(self.leaf_meta[leaf_index(h)]) >> 1) - 1
            rel = id - depth
            if rel < count:
                sub = _s32(buf[start + rel])
                return sub if self.loose_bvar_range(sub) == 0 else self.shift(sub, depth, 0)
            return self.bvar(id - count)
        gen = self._next_call_epoch()
        try:
            ac = self._buf_all_closed(start, count)
            if ac and depth < 256:
                return self._inst_multi_buf_closed(
                    h, start, count, (gen << 8) | depth,
                )
            return self._inst_multi_buf_oneshot(
                h, start, count, depth, gen, ac,
            )
        finally:
            self._subst_top = 0
            if self._call_memo.size > 0:
                self._call_memo.clear()

    def instantiate_multi_buf(self, h, start, count, depth=0):
        """
        Like `instantiate_multi`, reading ``count`` substitutes directly from
        ``self._spine_buf[start + rel]`` (zero list allocation or slice copy).
        """
        if depth != 0:
            return self._instantiate_multi_buf_depth(h, start, count, depth)
        buf = self._spine_buf
        if count == 1:
            return self.instantiate(h, _s32(buf[start]), 0)
        if count == 0 or self.loose_bvar_range(h) == 0:
            return h
        if is_leaf(h):
            id = (_s32(self.leaf_meta[leaf_index(h)]) >> 1) - 1
            return _s32(buf[start + id]) if id < count else self.bvar(id - count)
        gen = self._next_call_epoch()
        self._inst_all_closed = -1
        try:
            return self._inst_multi_buf_d0(h, start, count, gen << 8)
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
        mark = self._spine_top
        self.ensure_spine_room(count)
        buf = self._spine_buf
        i = 0
        while i < count:
            buf[mark + i] = _u32(substs[count - 1 - i])
            i += 1
        self._spine_top = mark + count
        try:
            return self.instantiate_multi_buf(h, mark, count, depth)
        finally:
            self.unapp_pop(mark)

    def instantiate_multi_ctx(self, h, substs, chain):
        """Memoised multi-substitution for open-context materialization."""
        if self.loose_bvar_range(h) == 0:
            return h
        n = len(substs)
        if n == 0:
            return h
        if n == 1:
            return self.instantiate(h, substs[0], 0)
        if is_leaf(h):
            id = (_s32(self.leaf_meta[leaf_index(h)]) >> 1) - 1
            return substs[id] if id < n else self.bvar(id - n)
        ri = rec_index(h)
        if chain != 0:
            if chain == self._last_ctx_chain:
                ctx_gen = self._last_ctx_gen
                entry = self.call_slot[ri]
                if (entry >> 32) == (ctx_gen << 8):
                    return entry & _TABLE_SLOT_MASK
            else:
                ctx_gen = 0
            key = _pack_key(h, chain, 0)
            r = self._multi_memo.get_packed(key, h, chain, 0)
            if r != 0:
                if ctx_gen != 0:
                    self.call_slot[ri] = ((ctx_gen << 8) << 32) | r
                return r
            if ctx_gen == 0:
                ctx_gen = self._get_ctx_gen(chain)
        else:
            key = 0
            ctx_gen = self._next_call_epoch()
        mark = self._spine_top
        self.ensure_spine_room(n)
        buf = self._spine_buf
        i = 0
        while i < n:
            buf[mark + i] = _u32(substs[i])
            i += 1
        self._spine_top = mark + n
        self._inst_all_closed = -1
        try:
            r = self._inst_multi_buf_d0(h, mark, n, ctx_gen << 8)
        finally:
            self._subst_top = 0
            if self._call_memo.size > 0:
                self._call_memo.clear()
            self.unapp_pop(mark)
        if chain != 0:
            self._multi_memo.set_packed(key, h, chain, 0, r)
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
        r = self._shift_memo.get_packed(key, h, count, depth)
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
        elif kind == KIND_APPS:
            na = a if self.loose_bvar_range(a) <= depth else self.shift(a, count, depth)
            arity = info & _INFO_MASK
            smark = self._subst_top
            while smark + arity > self._subst_cap:
                self._grow_subst_stack(smark)
            self._subst_top = smark + arity
            k = 0
            while k < arity:
                ah = _s32(self.app_args[b + k])
                nah = ah if self.loose_bvar_range(ah) <= depth else self.shift(ah, count, depth)
                self._subst_stack[smark + k] = _u32(nah)
                k += 1
            r = self.cons_apps_buf(na, self._subst_stack, smark, arity)
            self._subst_top = smark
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
        self._shift_memo.set_packed(key, h, count, depth, r)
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
        r = self._bind_memo.get_packed(key, h, fvar, depth)
        if r != 0:
            return r
        gen = self._next_call_epoch()
        try:
            r = self._bind_fvar_oneshot(h, fvar, depth, gen)
        finally:
            self._subst_top = 0
            if self._call_memo.size > 0:
                self._call_memo.clear()
        self._bind_memo.set_packed(key, h, fvar, depth, r)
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


@always_inline
def _oneshot_memo_get(arena, ri, h, tag, depth, gen):
    """Look up ``(h, depth)`` in per-call `call_slot` / `_call_memo` for
    oneshot substitution walkers; return 0 on miss."""
    if tag != 0:
        entry = arena.call_slot[ri]
        if (entry >> 32) == tag:
            return entry & _TABLE_SLOT_MASK
        if (entry >> 40) == gen:
            return arena._call_memo.get((h << 16) | depth, 0)
        return 0
    if depth < (1 << 16):
        return arena._call_memo.get((h << 16) | depth, 0)
    return 0


@always_inline
def _oneshot_memo_set(arena, ri, h, tag, depth, gen, r):
    """Store ``(h, depth) -> r`` into per-call `call_slot` / `_call_memo`."""
    if tag != 0:
        call_slot = arena.call_slot
        if (call_slot[ri] >> 40) != gen:
            call_slot[ri] = (tag << 32) | r
        else:
            arena._call_memo.set((h << 16) | depth, r)
    elif depth < (1 << 16):
        arena._call_memo.set((h << 16) | depth, r)


def _install_inst_family(arena_cls):
    """Import-time factory installing the 6 instantiation walkers across
    `source in ('single', 'buf')` and `mode in ('d0', 'closed', 'oneshot')`
    plus outlined `_non_app` helpers onto `ExprArena`."""
    def _make_walker(source, mode):
        is_single = (source == 'single')
        is_d0 = (mode == 'd0')
        is_closed = (mode == 'closed')
        is_oneshot = (mode == 'oneshot')
        non_app_helper = None
        app_helper = None

        @always_inline
        def _leaf_subst_depth(self, x, sub, buf, n, d, all_closed):
            lo = _s32(self.leaf_meta[leaf_index(x)]) >> 1
            if lo <= d:
                return x
            bid = lo - 1
            if is_single:
                if bid == d:
                    if is_closed:
                        return sub
                    if is_d0:
                        return sub if self.loose_bvar_range(sub) == 0 else self.shift(sub, d, 0)
                    return sub if all_closed else self.shift(sub, d, 0)
                return self.bvar(bid - 1)
            rel = bid - d
            if rel < n:
                s = _s32(self._spine_buf[buf + rel])
                if is_closed:
                    return s
                if is_d0:
                    return s if self.loose_bvar_range(s) == 0 else self.shift(s, d, 0)
                return s if all_closed else self.shift(s, d, 0)
            return self.bvar(bid - n)

        @always_inline
        def _leaf_subst(self, x, sub, buf, n, depth, all_closed):
            if is_d0:
                m = _s32(self.leaf_meta[leaf_index(x)])
                if m <= 1:
                    return x
                bid = (m >> 1) - 1
                if is_single:
                    return sub if bid == 0 else self.bvar(bid - 1)
                return _s32(self._spine_buf[buf + bid]) if bid < n else self.bvar(bid - n)
            return _leaf_subst_depth(self, x, sub, buf, n, depth, all_closed)

        @always_inline
        def _is_closed_hdr(hdr, depth):
            if is_d0:
                return hdr < 16
            return (hdr >> 4) <= depth

        @always_inline
        def _rec(self, x, sub, buf, n, tag, depth, gen, all_closed):
            if is_single:
                if is_d0:
                    return self._inst_d0(x, sub, tag)
                if is_closed:
                    return self._inst_closed(x, sub, tag)
                return self._inst_oneshot(x, sub, depth, gen, all_closed)
            if is_d0:
                return self._inst_multi_buf_d0(x, buf, n, tag)
            if is_closed:
                return self._inst_multi_buf_closed(x, buf, n, tag)
            return self._inst_multi_buf_oneshot(x, buf, n, depth, gen, all_closed)

        @always_inline
        def _rec_body_d1(self, body, sub, buf, n, tag, depth, gen, all_closed):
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
                    ac = 1 if self._buf_all_closed(buf, n) else 0
                    self._inst_all_closed = ac
                if ac != 0:
                    return self._inst_multi_buf_closed(body, buf, n, tag | 1)
                return self._inst_multi_buf_oneshot(body, buf, n, 1, tag >> 8, False)
            d1 = depth + 1
            if is_closed:
                if d1 < 256:
                    return self._inst_multi_buf_closed(body, buf, n, tag + 1)
                return self._inst_multi_buf_oneshot(body, buf, n, d1, tag >> 8, True)
            return self._inst_multi_buf_oneshot(body, buf, n, d1, gen, all_closed)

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
                _oneshot_memo_set(self, ri, h, tag, depth, gen, r)

        @always_inline
        def _non_app_rec(self, x, sub, buf, n, tag):
            if is_single:
                return non_app_helper(self, x, sub, tag)
            return non_app_helper(self, x, buf, n, tag)

        @always_inline
        def _app_rec(self, x, xri, sub, buf, n, tag):
            if is_single:
                return app_helper(self, x, xri, sub, tag)
            return app_helper(self, x, xri, buf, n, tag)

        @always_inline
        def _dispatch_open_miss(self, x, xri, xhdr, sub, buf, n, tag):
            if (xhdr & _KIND_MASK) > KIND_APPS:
                return _non_app_rec(self, x, sub, buf, n, tag)
            return _app_rec(self, x, xri, sub, buf, n, tag)

        @always_inline
        def _subst_child(self, x, sub, buf, n, tag, depth, gen, all_closed):
            if is_leaf(x):
                return _leaf_subst(self, x, sub, buf, n, depth, all_closed)
            xri = rec_index(x)
            xhdr = _s32(self.recs[xri << 2])
            if _is_closed_hdr(xhdr, depth):
                return x
            if not is_oneshot:
                xentry = self.call_slot[xri]
                if (xentry >> 32) == tag:
                    return xentry & _TABLE_SLOT_MASK
                if is_closed and (xentry >> 40) == (tag >> 8):
                    xr = self._call_memo.get((x << 16) | depth, 0)
                    if xr != 0:
                        return xr
                return _dispatch_open_miss(self, x, xri, xhdr, sub, buf, n, tag)
            if tag != 0:
                xentry = self.call_slot[xri]
                if (xentry >> 32) == tag:
                    return xentry & _TABLE_SLOT_MASK
            return _rec(self, x, sub, buf, n, tag, depth, gen, all_closed)

        @always_inline
        def _non_app_body(self, h, ri, kind, a, b, sub, buf, n, tag, depth, gen, all_closed):
            if kind == KIND_LAMBDA or kind == KIND_FORALL:
                na = _subst_child(self, a, sub, buf, n, tag, depth, gen, all_closed)
                d1 = 1 if is_d0 else depth + 1
                if is_single and is_d0:
                    if self.loose_bvar_range(b) <= 1:
                        nb = b
                    else:
                        nb = _rec_body_d1(self, b, sub, buf, n, tag, depth, gen, all_closed)
                elif is_leaf(b):
                    nb = _leaf_subst_depth(self, b, sub, buf, n, d1, all_closed)
                elif (_s32(self.recs[rec_index(b) << 2]) >> 4) <= d1:
                    nb = b
                else:
                    nb = _rec_body_d1(self, b, sub, buf, n, tag, depth, gen, all_closed)
                if na == a and nb == b:
                    return h
                return self.cons(kind, na, nb, _s32(self.recs[(ri << 2) + F_INFO]))
            if kind == KIND_PROJ:
                na = _rec(self, a, sub, buf, n, tag, depth, gen, all_closed)
                if na == a:
                    return h
                return self.cons(KIND_PROJ, na, b, _s32(self.recs[(ri << 2) + F_INFO]))
            assert kind == KIND_LET
            value = self.field_a(b)
            body = self.field_b(b)
            na = _rec(self, a, sub, buf, n, tag, depth, gen, all_closed)
            nv = _rec(self, value, sub, buf, n, tag, depth, gen, all_closed)
            d1 = 1 if is_d0 else depth + 1
            if not is_oneshot and self.loose_bvar_range(body) <= d1:
                nbody = body
            else:
                nbody = _rec_body_d1(
                    self, body, sub, buf, n, tag, depth, gen, all_closed,
                )
            if na == a and nv == value and nbody == body:
                return h
            pair = self.cons(KIND_PAIR, nv, nbody)
            return self.cons(KIND_LET, na, pair, _s32(self.recs[(ri << 2) + F_INFO]))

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
                        self, h, ri, kind, a, b, sub, 0, 1,
                        tag, d, 0, True,
                    )
                    _store_slot(self, ri, h, tag, d, 0, r)
                    return r
            else:
                @dont_inline
                def _non_app_fn(self, h, buf, n, tag):
                    ri = rec_index(h)
                    recs = self.recs
                    base = ri << 2
                    kind = _s32(recs[base]) & _KIND_MASK
                    a = _s32(recs[base + F_A])
                    b = _s32(recs[base + F_B])
                    d = 0 if is_d0 else (tag & 0xFF)
                    r = _non_app_body(
                        self, h, ri, kind, a, b, 0, buf, n,
                        tag, d, 0, True,
                    )
                    _store_slot(self, ri, h, tag, d, 0, r)
                    return r
            non_app_helper = _non_app_fn

        @always_inline
        def _app_core(self, h, ri, sub, buf, n, tag, depth, gen, all_closed):
            recs = self.recs
            base = ri << 2
            kind = _s32(recs[base]) & _KIND_MASK
            a = _s32(recs[base + F_A])
            b = _s32(recs[base + F_B])
            if kind == KIND_APP:
                na = _subst_child(self, a, sub, buf, n, tag, depth, gen, all_closed)
                nb = _subst_child(self, b, sub, buf, n, tag, depth, gen, all_closed)
                r = (h if (na == a and nb == b) else self._cons_app_fast(na, nb)) if is_oneshot else self._cons_app_fast(na, nb)
                _store_slot(self, ri, h, tag, depth, gen, r)
                return r
            arity = _s32(recs[base + F_INFO]) & _INFO_MASK
            na = _subst_child(self, a, sub, buf, n, tag, depth, gen, all_closed)
            smark = self._subst_top
            while smark + arity > self._subst_cap:
                self._grow_subst_stack(smark)
            self._subst_top = smark + arity
            changed = (na != a) if is_oneshot else True
            k = 0
            while k < arity:
                old_arg = _s32(self.app_args[b + k])
                new_arg = _subst_child(
                    self, old_arg, sub, buf, n, tag, depth, gen, all_closed,
                )
                self._subst_stack[smark + k] = _u32(new_arg)
                if is_oneshot and new_arg != old_arg:
                    changed = True
                k += 1
            r = (h if not changed else self.cons_apps_buf(na, self._subst_stack, smark, arity)) if is_oneshot else self.cons_apps_buf(na, self._subst_stack, smark, arity)
            self._subst_top = smark
            _store_slot(self, ri, h, tag, depth, gen, r)
            return r

        if not is_oneshot:
            if is_single:
                def _app_fn(self, h, ri, sub, tag):
                    d = 0 if is_d0 else (tag & 0xFF)
                    return _app_core(self, h, ri, sub, 0, 1, tag, d, 0, True)
            else:
                def _app_fn(self, h, ri, buf, n, tag):
                    d = 0 if is_d0 else (tag & 0xFF)
                    return _app_core(self, h, ri, 0, buf, n, tag, d, 0, True)
            app_helper = _app_fn

        @always_inline
        def _body(self, h, sub, buf, n, tag, depth, gen, all_closed):
            if is_closed:
                depth = tag & 0xFF
            if is_leaf(h):
                return _leaf_subst(self, h, sub, buf, n, depth, all_closed)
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
                tag = ((gen << 8) | depth) if depth < 256 else 0
                r = _oneshot_memo_get(self, ri, h, tag, depth, gen)
                if r != 0:
                    return r
            kind = hdr & _KIND_MASK
            if not is_oneshot:
                if kind > KIND_APPS:
                    return _non_app_rec(self, h, sub, buf, n, tag)
                return _app_rec(self, h, ri, sub, buf, n, tag)
            if kind <= KIND_APPS:
                return _app_core(self, h, ri, sub, buf, n, tag, depth, gen, all_closed)
            a = _s32(recs[base + F_A])
            b = _s32(recs[base + F_B])
            r = _non_app_body(
                self, h, ri, kind, a, b, sub, buf, n,
                tag, depth, gen, all_closed,
            )
            _store_slot(self, ri, h, tag, depth, gen, r)
            return r

        if is_single:
            if is_d0:
                def fn(self, h, sub, tag):
                    return _body(self, h, sub, 0, 1, tag, 0, 0, True)
                fn.__name__ = "_inst_d0"
            elif is_closed:
                def fn(self, h, sub, tag):
                    return _body(self, h, sub, 0, 1, tag, 0, 0, True)
                fn.__name__ = "_inst_closed"
            else:
                @dont_inline
                def fn(self, h, sub, depth, gen, sub_closed):
                    return _body(self, h, sub, 0, 1, 0, depth, gen, sub_closed)
                fn.__name__ = "_inst_oneshot"
        else:
            if is_d0:
                def fn(self, h, buf, n, tag):
                    return _body(self, h, 0, buf, n, tag, 0, 0, True)
                fn.__name__ = "_inst_multi_buf_d0"
            elif is_closed:
                def fn(self, h, buf, n, tag):
                    return _body(self, h, 0, buf, n, tag, 0, 0, True)
                fn.__name__ = "_inst_multi_buf_closed"
            else:
                @dont_inline
                def fn(self, h, buf, n, depth, gen, all_closed):
                    return _body(self, h, 0, buf, n, 0, depth, gen, all_closed)
                fn.__name__ = "_inst_multi_buf_oneshot"
        if non_app_helper is not None:
            non_app_helper.__name__ = fn.__name__ + "_non_app"
            # Pin stack checks on the cache-miss helpers so RPython's
            # `break_cycles_v` never inserts one into the leaf/cache-hit
            # fast-path entry points (`_inst_d0`, `_inst_closed`, etc.).
            non_app_helper.insert_stack_check_here = True
        if app_helper is not None:
            app_helper.__name__ = fn.__name__ + "_app"
            app_helper.insert_stack_check_here = True
        return fn, non_app_helper, app_helper

    for source, modes in (
        ('single', ('d0', 'closed', 'oneshot')),
        ('buf', ('d0', 'closed', 'oneshot')),
    ):
        for mode in modes:
            fn, non_app_helper, app_helper = _make_walker(source, mode)
            setattr(arena_cls, fn.__name__, fn)
            if non_app_helper is not None:
                setattr(arena_cls, non_app_helper.__name__, non_app_helper)
            if app_helper is not None:
                setattr(arena_cls, app_helper.__name__, app_helper)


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
        def _bind_child(
            self, x, fvar, fvars, n, depth, gen, tag, unchanged_tag,
            bind_lo, bind_span,
        ):
            if is_leaf(x):
                return _leaf_bind(self, x, fvar, fvars, n, depth, bind_lo, bind_span)
            xri = rec_index(x)
            if (_s32(self.recs[xri << 2]) & 8) == 0:
                return x
            xentry = self.call_slot[xri]
            xhi = xentry >> 32
            if xhi == unchanged_tag:
                return x
            if tag != 0 and xhi == tag:
                return xentry & _TABLE_SLOT_MASK
            return _rec(self, x, fvar, fvars, n, depth, gen)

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
            unchanged_tag = (gen << 8) | 0xFF
            tag = ((gen << 8) | depth) if depth < 255 else 0
            entry = self.call_slot[ri]
            hi = entry >> 32
            if hi == unchanged_tag:
                return h
            if tag != 0:
                if hi == tag:
                    return entry & _TABLE_SLOT_MASK
                if (hi >> 8) == gen:
                    r = self._call_memo.get((h << 16) | depth, 0)
                    if r != 0:
                        return r
            elif depth < (1 << 16):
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
                na = _bind_child(
                    self, a, fvar, fvars, n, depth, gen, tag, unchanged_tag,
                    bind_lo, bind_span,
                )
                nb = _bind_child(
                    self, b, fvar, fvars, n, depth, gen, tag, unchanged_tag,
                    bind_lo, bind_span,
                )
                r = h if (na == a and nb == b) else self.cons_app(na, nb)
            elif kind == KIND_APPS:
                bind_lo = self._bind_lo if multi else 0
                bind_span = self._bind_span if multi else r_uint(0)
                na = _bind_child(
                    self, a, fvar, fvars, n, depth, gen, tag, unchanged_tag,
                    bind_lo, bind_span,
                )
                arity = info & _INFO_MASK
                smark = self._subst_top
                while smark + arity > self._subst_cap:
                    self._grow_subst_stack(smark)
                self._subst_top = smark + arity
                changed = (na != a)
                k = 0
                while k < arity:
                    old_arg = _s32(self.app_args[b + k])
                    new_arg = _bind_child(
                        self, old_arg, fvar, fvars, n, depth, gen, tag,
                        unchanged_tag, bind_lo, bind_span,
                    )
                    self._subst_stack[smark + k] = _u32(new_arg)
                    if new_arg != old_arg:
                        changed = True
                    k += 1
                r = h if not changed else self.cons_apps_buf(na, self._subst_stack, smark, arity)
                self._subst_top = smark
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
            if r == h:
                self.call_slot[ri] = (unchanged_tag << 32) | h
            else:
                _oneshot_memo_set(self, ri, h, tag, depth, gen, r)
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
