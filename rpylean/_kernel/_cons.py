"""
Record hash-consing, table clearing, rehashing, and wide-table promotion mixin
for `ExprArena`.
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    try_inline,
)
from rpython.rlib.rarithmetic import intmask, r_uint
from rpython.rtyper.lltypesystem import lltype

from rpylean._kernel._ll import (
    _APP_PACK_LIMIT,
    _APP_SLOT_MASK,
    _HEAVY_ENC,
    _INFO_MASK,
    _KIND_MASK,
    _NO_INFO,
    _OTHER_PACK_LIMIT,
    _OTHER_SLOT_MASK,
    _PROJ_MASK,
    _PROJ_OVF_BASE,
    _PROJ_OVF_NAME,
    _PROJ_SHIFT,
    _SIGNED_ARRAY,
    _SIZE_SHIFT,
    _TABLE_SLOT_MASK,
    _TABLE_TAG_MASK,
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
    _alloc_words,
    _free_words,
    _grow_u32_uninit,
    _hash_rec,
    _s32,
    _spread,
    _u32,
    _zero_words,
    is_leaf,
    leaf_index,
    rec_id,
    rec_index,
)


@always_inline
def _spread_app(k):
    """Single-multiply hash for 42-bit packed `(fn << 21) | arg` keys."""
    x = r_uint(k) * r_uint(0xbf58476d1ce4e5b9)
    return intmask(x ^ (x >> 27))


@always_inline
def _hash_apps(head, buf, start, n):
    """64-bit hash for a flat-spine `KIND_APPS(head, buf[start:start+n])`."""
    if n == 2:
        x = (r_uint(head) * r_uint(0x9e3779b97f4a7c15)) ^ (
            (r_uint(_s32(buf[start])) << 32) | r_uint(_s32(buf[start + 1]))
        )
        x *= r_uint(0xbf58476d1ce4e5b9)
    elif n == 3:
        x = (r_uint(head) * r_uint(0x9e3779b97f4a7c15)) ^ (
            (r_uint(_s32(buf[start])) << 32) | r_uint(_s32(buf[start + 1]))
        )
        x = (x * r_uint(0xbf58476d1ce4e5b9)) ^ r_uint(_s32(buf[start + 2]))
        x *= r_uint(0x94d049bb133111eb)
    else:
        x = (r_uint(head) * r_uint(0x9e3779b97f4a7c15)) ^ r_uint(n)
        k = 0
        limit = n - 1
        while k < limit:
            pair = (
                (r_uint(_s32(buf[start + k])) << 32)
                | r_uint(_s32(buf[start + k + 1]))
            )
            x = (x ^ pair) * r_uint(0xbf58476d1ce4e5b9)
            k += 2
        if k < n:
            x = (x ^ r_uint(_s32(buf[start + k]))) * r_uint(0x94d049bb133111eb)
    x ^= x >> 32
    return intmask(x)


class _ConsMixin(object):
    """Hash-consing tables, constructors, and rehashing for `ExprArena`."""

    # ---- table clearing --------------------------------------------------

    def _clear_app_table(self, n):
        app_table = self.app_table
        amask = self.app_mask
        if self.napps * 16 > amask:
            _zero_words(app_table, amask + 1)
            return
        recs = self.recs
        idx = n - 1
        while idx >= 0:
            base = idx << 2
            if (_s32(recs[base]) & _KIND_MASK) == KIND_APP:
                pair = (_s32(recs[base + F_A]) << 21) | _s32(recs[base + F_B])
                expected = (pair << 21) | (idx + 1)
                i = _spread_app(pair) & amask
                while app_table[i] != expected:
                    i = (i + 1) & amask
                app_table[i] = 0
            idx -= 1

    def _clear_apps_table(self, n):
        if self.napps_multi == 0:
            return
        apps_table = self.apps_table
        amask = self.apps_mask
        if self.napps_multi * 16 > amask:
            _zero_words(apps_table, amask + 1)
            return
        recs = self.recs
        app_args = self.app_args
        idx = n - 1
        while idx >= 0:
            base = idx << 2
            if (_s32(recs[base]) & _KIND_MASK) == KIND_APPS:
                head = _s32(recs[base + F_A])
                off = _s32(recs[base + F_B])
                arity = _s32(recs[base + F_INFO]) & _INFO_MASK
                h64 = _hash_apps(head, app_args, off, arity)
                expected = (((h64 >> 32) & _TABLE_TAG_MASK) << 32) | (idx + 1)
                i = h64 & amask
                while apps_table[i] != expected:
                    i = (i + 1) & amask
                apps_table[i] = 0
            idx -= 1

    def _clear_table(self, n):
        table = self.table
        tmask = self.tmask
        if self.nother * 16 > tmask:
            _zero_words(table, tmask + 1)
            return
        recs = self.recs
        idx = n - 1
        while idx >= 0:
            base = idx << 2
            kind = _s32(recs[base]) & _KIND_MASK
            if kind > KIND_APPS:
                key = (
                    (kind << 40)
                    | (_s32(recs[base + F_A]) << 20)
                    | _s32(recs[base + F_B])
                )
                expected = (key << 20) | (idx + 1)
                i = _spread(key) & tmask
                while table[i] != expected:
                    i = (i + 1) & tmask
                table[i] = 0
            idx -= 1

    # ---- consing ---------------------------------------------------------

    @always_inline
    def _meta_for(self, kind, a, b):
        if kind == KIND_APP or kind == KIND_PAIR:
            ma = self.meta(a)
            mb = self.meta(b)
            la = ma & ~1
            lb = mb & ~1
            return (la if la > lb else lb) | ((ma | mb) & 1)
        if kind == KIND_LAMBDA or kind == KIND_FORALL:
            la = self.loose_bvar_range(a)
            lb = self.loose_bvar_range(b) - 1
            if lb < 0:
                lb = 0
            loose = la if la > lb else lb
            fvar = self.has_fvar(a) or self.has_fvar(b)
            return (loose << 1) | (1 if fvar else 0)
        if kind == KIND_PROJ:
            return self.meta(a)
        assert kind == KIND_LET
        la = self.loose_bvar_range(a)
        lv = self.loose_bvar_range(self.field_a(b))
        lb = self.loose_bvar_range(self.field_b(b)) - 1
        if lb < 0:
            lb = 0
        loose = la
        if lv > loose:
            loose = lv
        if lb > loose:
            loose = lb
        fvar = self.has_fvar(a) or self.has_fvar(b)
        return (loose << 1) | (1 if fvar else 0)

    @always_inline
    def _cons_app_impl(self, fn, arg):
        if (not is_leaf(fn)
                and (_s32(self.recs[rec_index(fn) << 2]) & _KIND_MASK) <= KIND_APPS):
            return self._cons_app_extend(fn, arg)
        if (fn | arg) >= self._app_limit:
            return self._cons_general_wide(KIND_APP, fn, arg, 0)
        pair = (fn << 21) | arg
        app_table = self.app_table
        amask = self.app_mask
        i = _spread_app(pair) & amask
        while True:
            entry = app_table[i]
            if (entry >> 21) == pair:
                return (entry & _APP_SLOT_MASK) << 1
            if entry == 0:
                return self._cons_app_miss(fn, arg, pair, i)
            i = (i + 1) & amask

    @try_inline
    def _cons_app_fast(self, fn, arg):
        """Inlineable fast path of `cons_app` for 1-arg applications; flattens
        automatically into `KIND_APPS` if ``fn`` is already an application."""
        return self._cons_app_impl(fn, arg)

    def cons_app(self, fn, arg):
        """Canonical application of ``fn`` to ``arg``: 1-arg `KIND_APP` in
        `app_table` when ``fn`` is non-application, or flattened `KIND_APPS`
        when ``fn`` is already `KIND_APP`/`KIND_APPS`."""
        return self._cons_app_impl(fn, arg)

    @dont_inline
    def _cons_app_extend(self, fn, arg):
        """Flatten ``cons_app(fn, arg)`` when ``fn`` is `KIND_APP` or `KIND_APPS`."""
        fbase = rec_index(fn) << 2
        fk = _s32(self.recs[fbase]) & _KIND_MASK
        head = _s32(self.recs[fbase + F_A])
        smark = self._spine_top
        if fk == KIND_APP:
            self.ensure_spine_room(2)
            buf = self._spine_buf
            buf[smark] = _u32(arg)
            buf[smark + 1] = self.recs[fbase + F_B]
            self._spine_top = smark + 2
            res = self._cons_apps_flat(head, buf, smark, 2)
            self._spine_top = smark
            return res
        assert fk == KIND_APPS
        off = _s32(self.recs[fbase + F_B])
        n = _s32(self.recs[fbase + F_INFO]) & _INFO_MASK
        self.ensure_spine_room(n + 1)
        buf = self._spine_buf
        buf[smark] = _u32(arg)
        app_args = self.app_args
        k = 0
        while k < n:
            buf[smark + 1 + k] = app_args[off + k]
            k += 1
        self._spine_top = smark + n + 1
        res = self._cons_apps_flat(head, buf, smark, n + 1)
        self._spine_top = smark
        return res

    def cons_apps_buf(self, head, buf, start, n):
        """Canonical application of ``head`` to ``n`` arguments stored reversed
        in ``buf[start : start + n]`` (`buf[start]` = last arg, `buf[start+n-1]`
        = first arg)."""
        if n <= 0:
            return head
        if n == 1:
            return self.cons_app(head, _s32(buf[start]))
        if not is_leaf(head):
            hbase = rec_index(head) << 2
            hk = _s32(self.recs[hbase]) & _KIND_MASK
            if hk <= KIND_APPS:
                return self._cons_apps_flatten_head(hbase, hk, buf, start, n)
        return self._cons_apps_flat(head, buf, start, n)

    @dont_inline
    def _cons_apps_flatten_head(self, hbase, hk, buf, start, n):
        recs = self.recs
        real_head = _s32(recs[hbase + F_A])
        hn = 1 if hk == KIND_APP else (_s32(recs[hbase + F_INFO]) & _INFO_MASK)
        smark = self._spine_top
        total = n + hn
        same_buf = (buf == self._spine_buf)
        self.ensure_spine_room(total)
        dst = self._spine_buf
        src = dst if same_buf else buf
        k = 0
        while k < n:
            dst[smark + k] = src[start + k]
            k += 1
        if hk == KIND_APP:
            dst[smark + n] = recs[hbase + F_B]
        else:
            off = _s32(recs[hbase + F_B])
            app_args = self.app_args
            k = 0
            while k < hn:
                dst[smark + n + k] = app_args[off + k]
                k += 1
        self._spine_top = smark + total
        res = self._cons_apps_flat(real_head, dst, smark, total)
        self._spine_top = smark
        return res

    @try_inline
    def _cons_apps_flat(self, head, buf, start, n):
        """Hash-cons a canonical `KIND_APPS` (`n >= 2`, ``head`` non-app) from
        reversed args ``buf[start : start + n]``."""
        h64 = _hash_apps(head, buf, start, n)
        tag = (h64 >> 32) & _TABLE_TAG_MASK
        apps_table = self.apps_table
        amask = self.apps_mask
        recs = self.recs
        app_args = self.app_args
        i = h64 & amask
        while True:
            entry = apps_table[i]
            if entry == 0:
                return self._cons_apps_miss(head, buf, start, n, tag, i)
            if ((entry >> 32) & _TABLE_TAG_MASK) == tag:
                ri = (entry & _TABLE_SLOT_MASK) - 1
                base = ri << 2
                if (_s32(recs[base + F_A]) == head
                        and (_s32(recs[base + F_INFO]) & _INFO_MASK) == n):
                    off = _s32(recs[base + F_B])
                    if n == 2:
                        if (_s32(app_args[off]) == _s32(buf[start])
                                and _s32(app_args[off + 1]) == _s32(buf[start + 1])):
                            return rec_id(ri)
                    elif n == 3:
                        if (_s32(app_args[off]) == _s32(buf[start])
                                and _s32(app_args[off + 1]) == _s32(buf[start + 1])
                                and _s32(app_args[off + 2]) == _s32(buf[start + 2])):
                            return rec_id(ri)
                    else:
                        k = 0
                        while k < n:
                            if _s32(app_args[off + k]) != _s32(buf[start + k]):
                                break
                            k += 1
                        if k == n:
                            return rec_id(ri)
            i = (i + 1) & amask

    @dont_inline
    def _grow_app_args(self, need):
        old_cap = self.app_args_cap
        cap = old_cap * 2
        while cap < need:
            cap *= 2
        self.app_args = _grow_u32_uninit(self.app_args, self.app_args_len, cap)
        self.app_args_cap = cap
        return self.app_args

    @dont_inline
    def _rehash_apps_multi(self, ret=0):
        if self.apps_table:
            _free_words(self.apps_table)
            self.apps_table = lltype.nullptr(_SIGNED_ARRAY)
        cap = (self.apps_mask + 1) * 2
        apps_table = _alloc_words(cap)
        amask = cap - 1
        self.apps_table = apps_table
        self.apps_mask = amask
        recs = self.recs
        app_args = self.app_args
        idx = 0
        n = self.nrecs
        while idx < n:
            base = idx << 2
            if (_s32(recs[base]) & _KIND_MASK) == KIND_APPS:
                head = _s32(recs[base + F_A])
                off = _s32(recs[base + F_B])
                arity = _s32(recs[base + F_INFO]) & _INFO_MASK
                h64 = _hash_apps(head, app_args, off, arity)
                i = h64 & amask
                while apps_table[i] != 0:
                    i = (i + 1) & amask
                apps_table[i] = (((h64 >> 32) & _TABLE_TAG_MASK) << 32) | (idx + 1)
            idx += 1
        return ret

    @dont_inline
    def _cons_apps_miss(self, head, buf, start, n, tag, i):
        idx = self.nrecs
        if idx == self.cap:
            self._grow_records()
        recs = self.recs
        leaf_meta = self.leaf_meta
        if is_leaf(head):
            mh = _s32(leaf_meta[leaf_index(head)])
            sz = 0
        else:
            hbase = rec_index(head) << 2
            mh = _s32(recs[hbase]) >> 3
            sz = _s32(recs[hbase + F_INFO]) >> _SIZE_SHIFT
        max_meta = mh
        fv_bit = mh
        off = self.app_args_len
        if off + n > self.app_args_cap:
            same_buf = (buf == self.app_args)
            app_args = self._grow_app_args(off + n)
            if same_buf:
                buf = app_args
        else:
            app_args = self.app_args
        k = 0
        while k < n:
            ah = _s32(buf[start + k])
            app_args[off + k] = _u32(ah)
            if is_leaf(ah):
                ma = _s32(leaf_meta[leaf_index(ah)])
            else:
                abase = rec_index(ah) << 2
                ma = _s32(recs[abase]) >> 3
                sz += _s32(recs[abase + F_INFO]) >> _SIZE_SHIFT
            if ma > max_meta:
                max_meta = ma
            fv_bit |= ma
            k += 1
        self.app_args_len = off + n
        sz += n * 2
        if sz > _HEAVY_ENC:
            sz = _HEAVY_ENC
        meta = (max_meta & ~1) | (fv_bit & 1)
        base = idx << 2
        recs[base] = _u32((meta << 3) | KIND_APPS)
        recs[base + F_A] = _u32(head)
        recs[base + F_B] = _u32(off)
        recs[base + F_INFO] = _u32((sz << _SIZE_SHIFT) | n)
        self.nrecs = idx + 1
        nm = self.napps_multi + 1
        self.napps_multi = nm
        h = rec_id(idx)
        if nm * 2 > self.apps_mask + 1:
            return self._rehash_apps_multi(h)
        self.apps_table[i] = (tag << 32) | (idx + 1)
        return h

    @always_inline
    def _write_app_rec(self, idx, fn, arg):
        recs = self.recs
        if is_leaf(fn):
            ma = _s32(self.leaf_meta[leaf_index(fn)])
            ea = 0
        else:
            fbase = rec_index(fn) << 2
            ma = _s32(recs[fbase]) >> 3
            ea = _s32(recs[fbase + F_INFO]) >> _SIZE_SHIFT
        if is_leaf(arg):
            mb = _s32(self.leaf_meta[leaf_index(arg)])
            eb = 0
        else:
            abase = rec_index(arg) << 2
            mb = _s32(recs[abase]) >> 3
            eb = _s32(recs[abase + F_INFO]) >> _SIZE_SHIFT
        la = ma & ~1
        lb = mb & ~1
        meta = (la if la > lb else lb) | ((ma | mb) & 1)
        sz = ea + eb + 2
        if sz > _HEAVY_ENC:
            sz = _HEAVY_ENC
        base = idx << 2
        recs[base] = _u32((meta << 3) | KIND_APP)
        recs[base + F_A] = _u32(fn)
        recs[base + F_B] = _u32(arg)
        recs[base + F_INFO] = _u32(sz << _SIZE_SHIFT)
        self.nrecs = idx + 1

    @dont_inline
    def _cons_app_miss(self, fn, arg, pair, i):
        idx = self.nrecs
        if idx + 1 >= _APP_PACK_LIMIT:
            return self._cons_general_wide(KIND_APP, fn, arg, 0)
        if idx == self.cap:
            self._grow_records()
        self._write_app_rec(idx, fn, arg)
        napps = self.napps + 1
        self.napps = napps
        h = rec_id(idx)
        if napps * 2 > self.app_mask + 1:
            return self._rehash_apps(h)
        self.app_table[i] = (pair << 21) | (idx + 1)
        return h

    @always_inline
    def cons(self, kind, a, b, info=_NO_INFO):
        """
        The record ``(kind, a, b)``, creating it if new. ``info`` is
        not part of the identity: the first recorded binder or name
        stands for every later alpha-equal request.
        """
        if kind == KIND_APP:
            return self.cons_app(a, b)
        return self._cons_general(kind, a, b, info)

    @always_inline
    def _size_enc_for(self, kind, a, b):
        recs = self.recs
        ea = 0 if is_leaf(a) else (_s32(recs[(rec_index(a) << 2) + F_INFO]) >> _SIZE_SHIFT)
        if kind == KIND_PROJ:
            sz = ea + 1
        else:
            eb = 0 if is_leaf(b) else (_s32(recs[(rec_index(b) << 2) + F_INFO]) >> _SIZE_SHIFT)
            sz = ea + eb + 2
        return _HEAVY_ENC if sz > _HEAVY_ENC else sz

    @always_inline
    def _probe_other(self, key):
        table = self.table
        tmask = self.tmask
        i = _spread(key) & tmask
        while True:
            entry = table[i]
            if (entry >> 20) == key:
                return (entry & _OTHER_SLOT_MASK) << 1
            if entry == 0:
                return ~i
            i = (i + 1) & tmask

    def _cons_general(self, kind, a, b, info):
        """Dedicated single-word packed `(kind:3 | a:20 | b:20 | slot:20)`
        hash table for non-`KIND_APP` records (zero `recs[]` load on hit),
        promoting losslessly to tag+`recs[]` mode above 2^20."""
        if (a | b) >= self._other_limit:
            return self._cons_general_wide(kind, a, b, info)
        key = (kind << 40) | (a << 20) | b
        res = self._probe_other(key)
        if res >= 0:
            return res
        return self._cons_general_miss(kind, a, b, info, key, ~res)

    @always_inline
    def _write_general_rec(self, idx, kind, a, b, info):
        meta = self._meta_for(kind, a, b)
        sz = self._size_enc_for(kind, a, b)
        base = idx << 2
        recs = self.recs
        recs[base] = _u32((meta << 3) | kind)
        recs[base + F_A] = _u32(a)
        recs[base + F_B] = _u32(b)
        recs[base + F_INFO] = _u32((sz << _SIZE_SHIFT) | (info & _INFO_MASK))
        self.nrecs = idx + 1

    @always_inline
    def _append_general_rec(self, idx, kind, a, b, info, binder):
        if binder is not None:
            info = self._info_index(binder) if self.record_nodes else 0
        if idx == self.cap:
            self._grow_records()
        self._write_general_rec(idx, kind, a, b, info)

    @dont_inline
    def _cons_general_miss_slow(self, kind, a, b, info, key, i, binder):
        idx = self.nrecs
        if idx + 1 >= _OTHER_PACK_LIMIT:
            return self._cons_general_wide(kind, a, b, info, binder)
        self._append_general_rec(idx, kind, a, b, info, binder)
        nother = self.nother + 1
        self.nother = nother
        h = rec_id(idx)
        if nother * 2 > self.tmask + 1:
            return self._rehash(h)
        self.table[i] = (key << 20) | (idx + 1)
        return h

    @dont_inline
    def _cons_general_miss(self, kind, a, b, info, key, i, binder=None):
        idx = self.nrecs
        if (idx + 1 >= _OTHER_PACK_LIMIT
                or idx == self.cap
                or (binder is not None and self.record_nodes)):
            return self._cons_general_miss_slow(kind, a, b, info, key, i, binder)
        if binder is not None:
            info = 0
        self._write_general_rec(idx, kind, a, b, info)
        nother = self.nother + 1
        self.nother = nother
        h = rec_id(idx)
        if nother * 2 > self.tmask + 1:
            return self._rehash(h)
        self.table[i] = (key << 20) | (idx + 1)
        return h

    @dont_inline
    def _rebuild_other_wide(self, cap):
        table = _alloc_words(cap)
        tmask = cap - 1
        recs = self.recs
        include_app = (self._app_limit == 0)
        idx = 0
        n = self.nrecs
        while idx < n:
            base = idx << 2
            kind = _s32(recs[base]) & _KIND_MASK
            if kind > KIND_APPS or (include_app and kind == KIND_APP):
                hh = _hash_rec(
                    kind, _s32(recs[base + F_A]), _s32(recs[base + F_B]),
                )
                i = hh & tmask
                while table[i] != 0:
                    i = (i + 1) & tmask
                table[i] = (((hh >> 32) & _TABLE_TAG_MASK) << 32) | (idx + 1)
            idx += 1
        _free_words(self.table)
        self.table = table
        self.tmask = tmask

    @dont_inline
    def _promote_other_to_wide(self):
        cap = self.tmask + 1
        while cap < self.nother * 2 + 2:
            cap *= 2
        self._rebuild_other_wide(cap)
        self._other_limit = 0

    @dont_inline
    def _promote_apps_to_wide(self):
        self._app_limit = 0
        self._other_limit = 0
        self.nother += self.napps
        self.napps = 0
        cap = self.tmask + 1
        while cap < self.nother * 2 + 2:
            cap *= 2
        self._rebuild_other_wide(cap)
        if self.app_table:
            _free_words(self.app_table)
            self.app_table = lltype.nullptr(_SIGNED_ARRAY)
            self.app_mask = 0

    @dont_inline
    def _cons_general_wide(self, kind, a, b, info, binder=None):
        if kind == KIND_APP:
            if self._app_limit != 0:
                self._promote_apps_to_wide()
        elif self._other_limit != 0:
            self._promote_other_to_wide()
        recs = self.recs
        table = self.table
        tmask = self.tmask
        hh = _hash_rec(kind, a, b)
        tag = (hh >> 32) & _TABLE_TAG_MASK
        i = hh & tmask
        while True:
            entry = table[i]
            if entry == 0:
                break
            if (entry >> 32) == tag:
                slot = entry & _TABLE_SLOT_MASK
                base = (slot - 1) << 2
                if ((_s32(recs[base]) & _KIND_MASK) == kind
                        and _s32(recs[base + F_A]) == a
                        and _s32(recs[base + F_B]) == b):
                    return rec_id(slot - 1)
            i = (i + 1) & tmask
        idx = self.nrecs
        self._append_general_rec(idx, kind, a, b, info, binder)
        nother = self.nother + 1
        self.nother = nother
        if nother * 2 > tmask + 1:
            self._rebuild_other_wide((tmask + 1) * 2)
        else:
            table[i] = (tag << 32) | (idx + 1)
        return rec_id(idx)

    @dont_inline
    def _rehash_apps(self, ret=0):
        if self.app_table:
            _free_words(self.app_table)
            self.app_table = lltype.nullptr(_SIGNED_ARRAY)
        cap = (self.app_mask + 1) * 2
        app_table = _alloc_words(cap)
        amask = cap - 1
        self.app_table = app_table
        self.app_mask = amask
        recs = self.recs
        idx = 0
        n = self.nrecs
        while idx < n:
            base = idx << 2
            if (_s32(recs[base]) & _KIND_MASK) == KIND_APP:
                pair = (_s32(recs[base + F_A]) << 21) | _s32(recs[base + F_B])
                i = _spread_app(pair) & amask
                while app_table[i] != 0:
                    i = (i + 1) & amask
                app_table[i] = (pair << 21) | (idx + 1)
            idx += 1
        return ret

    @dont_inline
    def _rehash(self, ret=0):
        if self.table:
            _free_words(self.table)
            self.table = lltype.nullptr(_SIGNED_ARRAY)
        cap = (self.tmask + 1) * 2
        table = _alloc_words(cap)
        tmask = cap - 1
        self.table = table
        self.tmask = tmask
        recs = self.recs
        idx = 0
        n = self.nrecs
        while idx < n:
            base = idx << 2
            kind = _s32(recs[base]) & _KIND_MASK
            if kind > KIND_APPS:
                key = (
                    (kind << 40)
                    | (_s32(recs[base + F_A]) << 20)
                    | _s32(recs[base + F_B])
                )
                i = _spread(key) & tmask
                while table[i] != 0:
                    i = (i + 1) & tmask
                table[i] = (key << 20) | (idx + 1)
            idx += 1
        return ret

    def _cons_binder(self, kind, binder, a, b):
        if (a | b) >= self._other_limit:
            return self._cons_general_wide(kind, a, b, 0, binder)
        key = (kind << 40) | (a << 20) | b
        res = self._probe_other(key)
        if res >= 0:
            return res
        return self._cons_general_miss(kind, a, b, 0, key, ~res, binder)

    @dont_inline
    def _cons_let_wide(self, name, a, pair):
        nid = self._name_index(name) if self.record_nodes else 0
        return self._cons_general_wide(KIND_LET, a, pair, nid)

    @dont_inline
    def _cons_let_miss(self, name, a, pair, key, i):
        nid = self._name_index(name) if self.record_nodes else 0
        return self._cons_general_miss(KIND_LET, a, pair, nid, key, i)

    @always_inline
    def lam(self, binder, type, body):
        return self._cons_binder(KIND_LAMBDA, binder, type, body)

    @always_inline
    def forall(self, binder, type, body):
        return self._cons_binder(KIND_FORALL, binder, type, body)

    def _proj_pack(self, name_id, field_index):
        if name_id < _PROJ_OVF_NAME and 0 <= field_index <= _PROJ_MASK:
            return (name_id << _PROJ_SHIFT) | field_index
        ov = self._proj_overflow
        ov_idx = -1
        for k in range(len(ov)):
            pair = ov[k]
            if pair[0] == name_id and pair[1] == field_index:
                ov_idx = k
                break
        if ov_idx < 0:
            ov_idx = len(ov)
            ov.append((name_id, field_index))
        return _PROJ_OVF_BASE + ov_idx

    def proj(self, struct_name, field_index, struct):
        name_id = self._name_index(struct_name)
        packed = self._proj_pack(name_id, field_index)
        return self.cons(KIND_PROJ, struct, packed, name_id)

    def let(self, name, type, value, body):
        pair = self.cons(KIND_PAIR, value, body)
        if (type | pair) >= self._other_limit:
            return self._cons_let_wide(name, type, pair)
        key = (KIND_LET << 40) | (type << 20) | pair
        res = self._probe_other(key)
        if res >= 0:
            return res
        return self._cons_let_miss(name, type, pair, key, ~res)
