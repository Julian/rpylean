"""
Wire-level opcode, skip, generic `0xff`, and primitive (`String`/`Nat`)
decoder mixin (`_LgzWireMixin`) for :class:`rpylean._parser._lgz._LgzDecoder`.

Mixed into `_LgzDecoder` via `import_from_mixin` so all hot stream/table
fields remain flat directly on `_LgzDecoder` with zero extra indirection.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import always_inline, dont_inline, newlist_hint
from rpython.rlib.rarithmetic import intmask, ovfcheck, r_ulonglong
from rpython.rlib.rbigint import rbigint

from rpylean._objects._dag import DAG_SHARED_BIT
from rpylean._objects._lean_abi import LIST_TAG_CONS, limbs_to_bigint
from rpylean._parser._lgz_wire import (
    _BK_BYTES,
    _BK_EXPR,
    _BK_LEVEL,
    _BK_MPZ,
    _BK_NAME,
    _BK_NONE,
    _BK_OBJ,
    _BK_SCALAR,
    _BK_STR,
    _EOP_APP_ARITY_MASK,
    _EOP_APP_MIN,
    _EOP_BINDER_BASE,
    _EOP_BINDER_MASK,
    _EOP_BVAR,
    _EOP_CONST_APP_BASE,
    _EOP_CONST_APP_MAX,
    _EOP_FVAR,
    _EOP_LET,
    _EOP_LET_NONDEP,
    _EOP_LEVEL_IMAX,
    _EOP_LEVEL_MAX,
    _EOP_LEVEL_MVAR,
    _EOP_LEVEL_PARAM,
    _EOP_LEVEL_SUCC,
    _EOP_LIT,
    _EOP_MDATA,
    _EOP_MVAR,
    _EOP_NAME_NUM,
    _EOP_NAME_STR,
    _EOP_OBJ_ESCAPE,
    _EOP_PROJ,
    _EOP_SORT,
    _MAX_LGZ_DEPTH,
    _MAX_MPZ_LIMBS,
    _OP_ARRAY,
    _OP_BREF_INLINE_BASE,
    _OP_BREF_INLINE_MASK,
    _OP_BREF_U8,
    _OP_BREF_U16,
    _OP_BREF_U32,
    _OP_BYTE_ARRAY,
    _OP_CSTR,
    _OP_CTOR_LONG,
    _OP_CTOR_SHORT_MAX,
    _OP_EXPRISH,
    _OP_I8,
    _OP_I16,
    _OP_I32,
    _OP_I64,
    _OP_MPZ,
    _OP_SCALAR_ARRAY,
    _OP_SCALAR_INLINE_MAX,
    _OP_SCALAR_ZERO,
    _OP_SHARE,
    _OP_STR,
    _OP_WRAP_50,
    _OP_WRAP_60,
    _OP_WRAP_70,
    _OP_WRAP_90,
    _append_idx,
    _LgzObj,
    _unbox_scalar_nat,
)
from rpylean._rlib.rraw import s32 as _s32, u32 as _u32
from rpylean.exceptions import LtarError


class _LgzWireMixin(object):
    """Low-level LGZ wire readers, skip/generic decoders, and `String`/`Nat`
    decoders mixed into `_LgzDecoder`."""

    # ---- Hot leaf helpers -------------------------------------------------

    @always_inline
    def _enter_depth(self):
        d = self.depth + 1
        if d > _MAX_LGZ_DEPTH:
            raise LtarError("LGZ nesting depth exceeded")
        self.depth = d

    @always_inline
    def _leave_depth(self):
        self.depth -= 1

    @always_inline
    def _alloc_nid(self):
        nid = self.next_nid
        self.next_nid = nid + 1
        return nid

    @always_inline
    def _mark_dag_shared(self, nid):
        nodes = self.dag.nodes
        base = nid * 3
        nodes[base] = _u32(_s32(nodes[base]) | DAG_SHARED_BIT)

    @always_inline
    def _push_bref(self, k, v):
        if k == _BK_EXPR:
            if v < 0:
                self.brefs.push(_BK_NONE, 0)
                return
            self._mark_dag_shared(v)
        elif k == _BK_LEVEL and v < 0:
            self.brefs.push(_BK_NONE, 0)
            return
        self.brefs.push(k, v)

    @always_inline
    def _is_backref_op(self, op):
        return (
            (op & _OP_BREF_INLINE_MASK) == _OP_BREF_INLINE_BASE
            or (_OP_BREF_U8 <= op <= _OP_BREF_U32)
        )

    @always_inline
    def _is_scalar_op(self, op):
        return (
            (_OP_SCALAR_ZERO <= op <= _OP_SCALAR_INLINE_MAX)
            or (_OP_I8 <= op <= _OP_I64)
        )

    @always_inline
    def _read_shared_op(self):
        """Read an opcode byte, peeling an optional leading `_OP_SHARE`."""
        zr = self.zr
        op = zr.read_u8()
        if op == _OP_SHARE:
            return zr.read_u8(), True
        return op, False

    @always_inline
    def _read_i64(self, op):
        if _OP_SCALAR_ZERO <= op <= _OP_SCALAR_INLINE_MAX:
            return op - _OP_SCALAR_ZERO
        zr = self.zr
        if op == _OP_I8:
            return zr.read_i8()
        if op == _OP_I16:
            return zr.read_i16_le()
        if op == _OP_I32:
            return zr.read_i32_le()
        if op == _OP_I64:
            return zr.read_i64_le()
        raise LtarError("unexpected LGZ integer opcode 0x%x" % op)

    def _read_nonneg_i64(self, op, what):
        n = self._read_i64(op)
        if n < 0:
            raise LtarError("negative %s count %d" % (what, n))
        return n

    @dont_inline
    def _raise_bad_bref_op(self, op):
        raise LtarError("unexpected LGZ backref opcode 0x%x" % op)

    @always_inline
    def _read_bref_idx(self, op):
        if (op & _OP_BREF_INLINE_MASK) == _OP_BREF_INLINE_BASE:
            return op & 7
        zr = self.zr
        if op == _OP_BREF_U8:
            return zr.read_u8()
        if op == _OP_BREF_U16:
            return zr.read_u16_le()
        if op == _OP_BREF_U32:
            return intmask(zr.read_u32_le())
        self._raise_bad_bref_op(op)

    @always_inline
    def _read_bref_kv(self, op):
        idx = self._read_bref_idx(op)
        brefs = self.brefs
        return brefs.get_kind(idx), brefs.get_val(idx)

    def _dec_bref_or_shared_kv(self, op):
        """Decode ``0xFF`` (storing its backref) or a backref opcode -> ``(k, v)``."""
        if op == _OP_SHARE:
            k, v = self._dec_any_obj()
            self._push_bref(k, v)
            return k, v
        return self._read_bref_kv(op)

    def _expect_zero_scalar(self, op, what):
        sc = self._read_i64(op)
        if sc != 0:
            raise LtarError("unexpected scalar %d for %s" % (sc, what))

    def _parse_ctor_header(self, op):
        """Parse an LGZ Ctor header byte into ``(tag, num_objs, sc_words)``."""
        if op == _OP_CTOR_LONG:
            zr = self.zr
            tag = zr.read_u8()
            num_objs = zr.read_u8()
            sc_words = zr.read_u16_le()
            return tag, num_objs, sc_words
        if op <= _OP_CTOR_SHORT_MAX and (op & 0x0F) != 0:
            return op >> 4, (op >> 1) & 7, op & 1
        raise LtarError("expected LGZ Ctor opcode, got 0x%x" % op)

    def _read_ctor_obj(self, op):
        """Decode a plain Ctor header + fields + scalar bytes into a transient
        `_LgzObj` (NOT stored in `self.shared_objs`)."""
        tag, num_objs, sc_words = self._parse_ctor_header(op)
        fks = newlist_hint(num_objs)
        fvs = newlist_hint(num_objs)
        i = 0
        while i < num_objs:
            fk, fv = self._dec_any_obj()
            fks.append(fk)
            fvs.append(fv)
            i += 1
        sc = self.zr.read_bytes(sc_words << 3) if sc_words > 0 else ""
        return _LgzObj(tag, fks, fvs, sc)

    def _dec_ctor_obj(self, what):
        """Decode a Ctor object (or `0xFF`/backref to one) into an `_LgzObj`."""
        op = self.zr.read_u8()
        if op == _OP_SHARE or self._is_backref_op(op):
            k, v = self._dec_bref_or_shared_kv(op)
            if k != _BK_OBJ:
                raise LtarError(
                    "expected %s object backref, got kind %d" % (what, k)
                )
            return self.shared_objs[v]
        return self._read_ctor_obj(op)

    def _read_scalar_u64(self, sc_words):
        """Read the first scalar 64-bit word from a Ctor and skip the rest."""
        if sc_words <= 0:
            return r_ulonglong(0)
        zr = self.zr
        w = zr.read_u64_le()
        if sc_words > 1:
            zr.skip((sc_words - 1) << 3)
        return w

    def _expect_cons_header(self, op, what):
        tag, num_objs, sc_words = self._parse_ctor_header(op)
        if tag != LIST_TAG_CONS or num_objs != 2:
            raise LtarError("unexpected %s List.cons header" % what)
        return sc_words

    def _unpack_list_obj(self, obj, what):
        out_k = []
        out_v = []
        cur = obj
        while True:
            if cur.tag != LIST_TAG_CONS or len(cur.field_kinds) != 2:
                raise LtarError("unexpected %s List.cons Ctor" % what)
            out_k.append(cur.field_kinds[0])
            out_v.append(cur.field_vals[0])
            tk = cur.field_kinds[1]
            tv = cur.field_vals[1]
            if tk == _BK_SCALAR and self.scalars[tv] == 0:
                return out_k, out_v
            if tk != _BK_OBJ:
                raise LtarError("unexpected %s list tail kind %d" % (what, tk))
            cur = self.shared_objs[tv]

    def _unpack_list_kv(self, k, v, what):
        """Walk a `List` encoded in ``(k, v)`` into parallel ``(kinds, vals)``."""
        if k == _BK_SCALAR and self.scalars[v] == 0:
            return [], []
        if k != _BK_OBJ:
            raise LtarError("unexpected %s list kind %d" % (what, k))
        return self._unpack_list_obj(self.shared_objs[v], what)

    def _require_valid_nid(self, nid, what):
        if nid <= 0 or nid >= self.next_nid:
            raise LtarError("invalid %s expression node %d" % (what, nid))
        return nid

    @always_inline
    def _read_mpz_header(self):
        sz = self._read_i64(self.zr.read_u8())
        n_limbs = sz & 0x7FFFFFFF
        if n_limbs > _MAX_MPZ_LIMBS:
            raise LtarError("MPZ limb count %d exceeds limit" % n_limbs)
        return n_limbs, (sz & 0x80000000) != 0

    def _read_mpz_body(self):
        zr = self.zr
        n_limbs, is_neg = self._read_mpz_header()
        if n_limbs == 0:
            return rbigint.fromint(0)
        # Append incrementally so truncated streams raise EOF without huge OOM.
        limbs = []
        i = 0
        while i < n_limbs:
            limbs.append(zr.read_u64_le())
            i += 1
        result = limbs_to_bigint(limbs, 0, n_limbs)
        if is_neg:
            result = result.neg()
        return result

    def _read_str_body(self, op):
        zr = self.zr
        if op == _OP_CSTR:
            return zr.read_cstr()
        if op == _OP_STR:
            slen = self._read_nonneg_i64(zr.read_u8(), "String")
            return zr.read_bytes(slen)
        raise LtarError("unexpected LGZ string opcode 0x%x" % op)

    # ---- Generic / skip decoding (always preserves 0xff backrefs!) --------

    def _skip_obj(self):
        prev = self.in_nonkernel
        self.in_nonkernel = True
        try:
            self._skip_obj_inner()
        finally:
            self.in_nonkernel = prev

    def _skip_scalar_array(self):
        zr = self.zr
        esz = zr.read_u8()
        n = self._read_nonneg_i64(zr.read_u8(), "ScalarArray")
        try:
            total = ovfcheck(n * esz)
        except OverflowError:
            raise LtarError("ScalarArray byte size overflow")
        zr.skip(total)

    def _skip_obj_inner(self):
        zr = self.zr
        while True:
            op = zr.read_u8()
            if op == _OP_SHARE:
                self._enter_depth()
                k, v = self._dec_any_obj()
                self._leave_depth()
                self._push_bref(k, v)
                return
            if self._is_backref_op(op):
                self._read_bref_idx(op)
                return
            if self._is_scalar_op(op):
                self._read_i64(op)
                return
            if op == _OP_CSTR:
                while zr.read_u8() != 0:
                    pass
                return
            if op == _OP_BYTE_ARRAY or op == _OP_STR:
                zr.skip(self._read_nonneg_i64(zr.read_u8(), "ByteArray/String"))
                return
            if op == _OP_SCALAR_ARRAY:
                self._skip_scalar_array()
                return
            if op == _OP_MPZ:
                n_limbs, _ = self._read_mpz_header()
                zr.skip(n_limbs << 3)
                return
            if (
                op == _OP_WRAP_50 or op == _OP_WRAP_60
                or op == _OP_WRAP_70 or op == _OP_WRAP_90
            ):
                continue
            self._enter_depth()
            if op == _OP_EXPRISH:
                self._skip_exprish_inner()
            elif op == _OP_ARRAY:
                n = self._read_nonneg_i64(zr.read_u8(), "Array")
                i = 0
                while i < n:
                    self._skip_obj_inner()
                    i += 1
            else:
                _tag, num_objs, sc_words = self._parse_ctor_header(op)
                if num_objs > 0 and sc_words == 0:
                    i = 0
                    while i < num_objs - 1:
                        self._skip_obj_inner()
                        i += 1
                    self._leave_depth()
                    continue  # tail-iterate last field (O(1) stack for Lists)
                i = 0
                while i < num_objs:
                    self._skip_obj_inner()
                    i += 1
                if sc_words > 0:
                    zr.skip(sc_words << 3)
            self._leave_depth()
            return

    def _skip_exprish_inner(self):
        zr = self.zr
        op = zr.read_u8()
        if op == _EOP_NAME_STR or op == _EOP_NAME_NUM:  # hot for binder names
            self._enter_depth()
            self._skip_exprish_inner()
            self._skip_obj_inner()
            self._leave_depth()
            return
        if op == _OP_SHARE:
            self._enter_depth()
            k, v = self._dec_any_exprish()
            self._leave_depth()
            self._push_bref(k, v)
            return
        if self._is_backref_op(op):
            self._read_bref_idx(op)
            return
        if self._is_scalar_op(op):
            self._read_i64(op)
            return
        self._enter_depth()
        if op == _EOP_MDATA:
            self._skip_obj_inner()
            self._skip_exprish_inner()
        elif (
            op == _EOP_LEVEL_SUCC or op == _EOP_LEVEL_PARAM
            or op == _EOP_LEVEL_MVAR or op == _EOP_FVAR
            or op == _EOP_MVAR or op == _EOP_SORT
        ):
            self._skip_exprish_inner()
        elif op == _EOP_LEVEL_MAX or op == _EOP_LEVEL_IMAX:
            self._skip_exprish_inner()
            self._skip_exprish_inner()
        elif op == _EOP_BVAR or op == _EOP_LIT or op == _EOP_OBJ_ESCAPE:
            self._skip_obj_inner()
        elif op == _EOP_PROJ:
            self._skip_exprish_inner()
            self._skip_obj_inner()
            self._skip_exprish_inner()
        elif op == _EOP_LET or op == _EOP_LET_NONDEP:
            self._skip_exprish_inner()
            self._skip_exprish_inner()
            self._skip_exprish_inner()
            self._skip_exprish_inner()
        elif (op & _EOP_BINDER_MASK) == _EOP_BINDER_BASE:
            self._skip_exprish_inner()
            self._skip_exprish_inner()
            self._skip_exprish_inner()
        elif _EOP_APP_MIN <= op <= _EOP_CONST_APP_MAX:
            self._skip_exprish_inner()
            if op >= _EOP_CONST_APP_BASE:
                self._skip_obj_inner()
            n = op & _EOP_APP_ARITY_MASK
            i = 0
            while i < n:
                self._skip_exprish_inner()
                i += 1
        else:
            raise LtarError("unexpected LGZ exprish opcode 0x%x" % op)
        self._leave_depth()

    def _dec_any_obj(self):
        """Decode an arbitrary LGZ object (used for `0xff` shared payloads) and
        return ``(bk_kind, bk_val)``."""
        zr = self.zr
        op = zr.read_u8()
        if op == _OP_SHARE:
            self._enter_depth()
            k, v = self._dec_any_obj()
            self._leave_depth()
            self._push_bref(k, v)
            return k, v
        if self._is_backref_op(op):
            return self._read_bref_kv(op)
        if self._is_scalar_op(op):
            return _BK_SCALAR, _append_idx(self.scalars, self._read_i64(op))
        if op == _OP_CSTR or op == _OP_STR:
            return _BK_STR, _append_idx(self.strings, self._read_str_body(op))
        if op == _OP_MPZ:
            return _BK_MPZ, _append_idx(self.bigints, self._read_mpz_body())
        if op == _OP_BYTE_ARRAY:
            blen = self._read_nonneg_i64(zr.read_u8(), "ByteArray")
            return _BK_BYTES, _append_idx(self.strings, zr.read_bytes(blen))
        if op == _OP_SCALAR_ARRAY:
            self._skip_scalar_array()
            return _BK_NONE, 0
        self._enter_depth()
        if op == _OP_EXPRISH:
            k, v = self._dec_any_exprish()
        elif op == _OP_ARRAY:
            n = self._read_nonneg_i64(zr.read_u8(), "Array")
            hint = n if n < 4096 else 4096
            fks = newlist_hint(hint)
            fvs = newlist_hint(hint)
            i = 0
            while i < n:
                fk, fv = self._dec_any_obj()
                fks.append(fk)
                fvs.append(fv)
                i += 1
            k, v = _BK_OBJ, _append_idx(
                self.shared_objs, _LgzObj(-1, fks, fvs, ""),
            )
        elif (
            op == _OP_WRAP_50 or op == _OP_WRAP_60
            or op == _OP_WRAP_70 or op == _OP_WRAP_90
        ):
            self._skip_obj()
            k, v = _BK_NONE, 0
        else:
            obj = self._read_ctor_obj(op)
            k, v = _BK_OBJ, _append_idx(self.shared_objs, obj)
        self._leave_depth()
        return k, v

    def _dec_any_exprish(self):
        """Decode an arbitrary exprish payload (Name, Level, or Expr) and
        return ``(bk_kind, bk_val)``."""
        op = self.zr.read_u8()
        if op == _OP_SHARE:
            self._enter_depth()
            k, v = self._dec_any_exprish()
            self._leave_depth()
            self._push_bref(k, v)
            return k, v
        if self._is_backref_op(op):
            return self._read_bref_kv(op)
        if self._is_scalar_op(op):
            return _BK_SCALAR, _append_idx(self.scalars, self._read_i64(op))
        if op == _EOP_OBJ_ESCAPE:
            self._enter_depth()
            k, v = self._dec_any_obj()
            self._leave_depth()
            return k, v
        self._enter_depth()
        if op == _EOP_NAME_STR or op == _EOP_NAME_NUM:
            k, v = _BK_NAME, self._dec_temp_name_exprish_op(op)
        elif _EOP_LEVEL_SUCC <= op <= _EOP_LEVEL_MVAR:
            lidx = self._dec_level_exprish_op(op)
            k, v = (_BK_NONE, 0) if lidx < 0 else (_BK_LEVEL, lidx)
        else:
            nid = self._dec_exprish_op(op)
            k, v = (_BK_NONE, 0) if nid < 0 else (_BK_EXPR, nid)
        self._leave_depth()
        return k, v

    # ---- Typed decoders: String, Nat --------------------------------------

    def _dec_str_obj(self):
        op = self.zr.read_u8()
        if op == _OP_SHARE:
            self._enter_depth()
            s = self._dec_str_obj()
            self._leave_depth()
            self.brefs.push(_BK_STR, _append_idx(self.strings, s))
            return s
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if k != _BK_STR:
                raise LtarError("expected String backref, got kind %d" % k)
            return self.strings[v]
        return self._read_str_body(op)

    def _nat_bigint_from_kv(self, k, v):
        if k == _BK_SCALAR:
            return rbigint.fromint(_unbox_scalar_nat(self.scalars[v]))
        if k == _BK_BYTES:
            return rbigint.frombytes(self.strings[v], "little", False)
        if k == _BK_MPZ:
            big = self.bigints[v]
            if big.get_sign() < 0:
                raise LtarError("negative MPZ Nat")
            return big
        raise LtarError("expected Nat backref, got kind %d" % k)

    def _nat_int_from_kv(self, k, v):
        if k == _BK_SCALAR:
            return _unbox_scalar_nat(self.scalars[v])
        if k == _BK_BYTES:
            return self._bigint_to_nonneg_int(
                rbigint.frombytes(self.strings[v], "little", False),
            )
        if k == _BK_MPZ:
            return self._bigint_to_nonneg_int(self.bigints[v])
        raise LtarError("expected Nat backref, got kind %d" % k)

    def _bigint_to_nonneg_int(self, big):
        if big.get_sign() < 0:
            raise LtarError("negative MPZ Nat")
        try:
            return big.toint()
        except OverflowError:
            raise LtarError("Nat overflows machine int")

    def _dec_nat_bigint_op(self, op):
        if self._is_scalar_op(op):
            return rbigint.fromint(_unbox_scalar_nat(self._read_i64(op)))
        if op == _OP_SHARE or self._is_backref_op(op):
            k, v = self._dec_bref_or_shared_kv(op)
            return self._nat_bigint_from_kv(k, v)
        if op == _OP_BYTE_ARRAY:
            blen = self._read_nonneg_i64(self.zr.read_u8(), "ByteArray")
            return rbigint.frombytes(self.zr.read_bytes(blen), "little", False)
        if op == _OP_MPZ:
            big = self._read_mpz_body()
            if big.get_sign() < 0:
                raise LtarError("negative MPZ Nat")
            return big
        raise LtarError("unexpected LGZ Nat opcode 0x%x" % op)

    @always_inline
    def _dec_nat_int_obj(self):
        """Decode a small `Lean.Nat` into a machine int (inline fast path for `bvar`)."""
        op = self.zr.read_u8()
        if self._is_scalar_op(op):
            return _unbox_scalar_nat(self._read_i64(op))
        return self._dec_nat_int_slow(op)

    @dont_inline
    def _dec_nat_int_slow(self, op):
        if op == _OP_SHARE or self._is_backref_op(op):
            k, v = self._dec_bref_or_shared_kv(op)
            return self._nat_int_from_kv(k, v)
        return self._bigint_to_nonneg_int(self._dec_nat_bigint_op(op))
