"""
`Name`, `Level`, `List Level`, `Literal`, and `Expr` -> `FlatDAG` decoder
mixin (`_LgzExprMixin`) for :class:`rpylean._parser._lgz._LgzDecoder`.

Mixed into `_LgzDecoder` via `import_from_mixin` so all hot stream/DAG
fields remain flat directly on `_LgzDecoder` with zero extra indirection.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import always_inline, dont_inline, newlist_hint

from rpylean._objects._dag import DAG_FORALL, DAG_LAM, DAG_SHARED_BIT
from rpylean._objects._exprs import _LOOSE_MASK, _mk_litnat, _mk_litstr
from rpylean._objects._lean_abi import (
    BINDER_STYLES,
    EXPR_TAG_APP,
    EXPR_TAG_BVAR,
    EXPR_TAG_CONST,
    EXPR_TAG_FORALL,
    EXPR_TAG_FVAR,
    EXPR_TAG_LAM,
    EXPR_TAG_LET,
    EXPR_TAG_LIT,
    EXPR_TAG_MDATA,
    EXPR_TAG_MVAR,
    EXPR_TAG_PROJ,
    EXPR_TAG_SORT,
    LEVEL_TAG_IMAX,
    LEVEL_TAG_MAX,
    LEVEL_TAG_MVAR,
    LEVEL_TAG_PARAM,
    LEVEL_TAG_SUCC,
    LIT_TAG_NAT,
    LIT_TAG_STR,
    NAME_TAG_NUM,
    NAME_TAG_STR,
)
from rpylean._objects._levels import level_imax, level_max
from rpylean._parser._lgz_wire import (
    _BK_EXPR,
    _BK_LEVEL,
    _BK_MPZ,
    _BK_NAME,
    _BK_NONE,
    _BK_OBJ,
    _BK_SCALAR,
    _BK_STR,
    _EOP_APP_ARITY_MASK,
    _EOP_APP_MAX,
    _EOP_APP_MIN,
    _EOP_BINDER_BASE,
    _EOP_BINDER_MASK,
    _EOP_BVAR,
    _EOP_CONST_APP_MAX,
    _EOP_FORALL_BASE,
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
    _MAX_PROJ_IDX,
    _OP_EXPRISH,
    _OP_SCALAR_ZERO,
    _OP_SHARE,
    _unbox_scalar_nat,
)
from rpylean._rlib.rraw import s32 as _s32
from rpylean._rlib.rrawmap import PairMap, U32Map
from rpylean.exceptions import LtarError


class _LgzExprMixin(object):
    """Typed decoders for `Name`, `Level`, `List Level`, `Literal`, and `Expr`
    mixed into `_LgzDecoder`."""

    # ---- Typed decoders: Name ---------------------------------------------

    def _temp_name_from_ctor(self, obj):
        if obj.cached_tid >= 0:
            return obj.cached_tid
        self._enter_depth()
        fks = obj.field_kinds
        fvs = obj.field_vals
        if obj.tag == NAME_TAG_STR and len(fks) == 2:
            ptid = self._temp_name_from_kv(fks[0], fvs[0])
            if fks[1] != _BK_STR:
                raise LtarError("expected String in Name.str")
            tid = self.name_pool.add_str(ptid, self.strings[fvs[1]])
        elif obj.tag == NAME_TAG_NUM and len(fks) == 2:
            ptid = self._temp_name_from_kv(fks[0], fvs[0])
            nk = fks[1]
            nv = fvs[1]
            if nk == _BK_SCALAR:
                tid = self.name_pool.add_num_int(
                    ptid, _unbox_scalar_nat(self.scalars[nv]),
                )
            elif nk == _BK_MPZ:
                tid = self.name_pool.add_num_big(ptid, self.bigints[nv])
            else:
                raise LtarError("expected Nat in Name.num")
        else:
            raise LtarError("unexpected Ctor tag %d for Name" % obj.tag)
        obj.cached_tid = tid
        self._leave_depth()
        return tid

    def _temp_name_from_kv(self, k, v):
        if k == _BK_NAME:
            return v
        if k == _BK_SCALAR:
            if self.scalars[v] == 0:
                return 0
            raise LtarError("unexpected scalar %d for Name" % self.scalars[v])
        if k == _BK_OBJ:
            return self._temp_name_from_ctor(self.shared_objs[v])
        raise LtarError("expected Name backref, got kind %d" % k)

    def _dec_temp_name_exprish(self):
        op = self.zr.read_u8()
        if op == _OP_SHARE:
            self._enter_depth()
            tid = self._dec_temp_name_exprish()
            self._leave_depth()
            self.brefs.push(_BK_NAME, tid)
            return tid
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            return self._temp_name_from_kv(k, v)
        if self._is_scalar_op(op):
            self._expect_zero_scalar(op, "Name")
            return 0
        if op == _EOP_OBJ_ESCAPE:
            self._enter_depth()
            tid = self._dec_temp_name_obj()
            self._leave_depth()
            return tid
        return self._dec_temp_name_exprish_op(op)

    def _dec_temp_name_exprish_op(self, op):
        self._enter_depth()
        if op == _EOP_NAME_STR:
            ptid = self._dec_temp_name_exprish()
            res = self.name_pool.add_str(ptid, self._dec_str_obj())
        elif op == _EOP_NAME_NUM:
            ptid = self._dec_temp_name_exprish()
            nop = self.zr.read_u8()
            if self._is_scalar_op(nop):
                res = self.name_pool.add_num_int(
                    ptid, _unbox_scalar_nat(self._read_i64(nop)),
                )
            else:
                res = self.name_pool.add_num_big(
                    ptid, self._dec_nat_bigint_op(nop),
                )
        else:
            raise LtarError("unexpected Name exprish opcode 0x%x" % op)
        self._leave_depth()
        return res

    def _dec_temp_name_obj(self):
        op = self.zr.read_u8()
        if op == _OP_EXPRISH:
            self._enter_depth()
            tid = self._dec_temp_name_exprish()
            self._leave_depth()
            return tid
        if op == _OP_SHARE:
            self._enter_depth()
            tid = self._dec_temp_name_obj()
            self._leave_depth()
            self.brefs.push(_BK_NAME, tid)
            return tid
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            return self._temp_name_from_kv(k, v)
        if self._is_scalar_op(op):
            self._expect_zero_scalar(op, "Name")
            return 0
        return self._temp_name_from_ctor(self._read_ctor_obj(op))

    def _dec_dag_name_exprish(self):
        return self.name_pool.to_dag_idx(self._dec_temp_name_exprish())

    def _dec_name_obj(self):
        return self.name_pool.materialize_obj(self._dec_temp_name_obj())

    def _dec_binder_name_exprish(self):
        if self.keep_binder_names:
            return self._dec_dag_name_exprish()
        self._skip_exprish_inner()
        return 0

    # ---- Typed decoders: Level & List Level -------------------------------

    @always_inline
    def _intern_level_succ(self, c):
        if c < 0:
            return -1
        return self.dag._intern_level(self.dag.levels[c].succ())

    @always_inline
    def _intern_level_binop(self, c0, c1, is_max):
        if c0 < 0 or c1 < 0:
            return -1
        lvls = self.dag.levels
        lvl = (
            level_max(lvls[c0], lvls[c1]) if is_max
            else level_imax(lvls[c0], lvls[c1])
        )
        return self.dag._intern_level(lvl)

    @always_inline
    def _intern_level_param(self, tid):
        return self.dag._intern_level(
            self.name_pool.materialize_obj(tid).as_level_param()
        )

    def _level_from_ctor(self, obj):
        cached = obj.cached_lidx
        if cached != -2:
            if cached < 0 and not self.in_nonkernel:
                raise LtarError("non-kernel Level.mvar in kernel context")
            return cached
        self._enter_depth()
        fks = obj.field_kinds
        fvs = obj.field_vals
        t = obj.tag
        if t == LEVEL_TAG_SUCC and len(fks) == 1:
            lidx = self._intern_level_succ(self._level_from_kv(fks[0], fvs[0]))
        elif (t == LEVEL_TAG_MAX or t == LEVEL_TAG_IMAX) and len(fks) == 2:
            c0 = self._level_from_kv(fks[0], fvs[0])
            c1 = self._level_from_kv(fks[1], fvs[1])
            lidx = self._intern_level_binop(c0, c1, t == LEVEL_TAG_MAX)
        elif t == LEVEL_TAG_PARAM and len(fks) == 1:
            lidx = self._intern_level_param(
                self._temp_name_from_kv(fks[0], fvs[0])
            )
        elif t == LEVEL_TAG_MVAR and len(fks) == 1:
            if not self.in_nonkernel:
                raise LtarError("Level.mvar not allowed in kernel ConstantInfo")
            lidx = -1
        else:
            raise LtarError("unexpected Ctor tag %d for Level" % t)
        obj.cached_lidx = lidx
        self._leave_depth()
        return lidx

    def _level_from_kv(self, k, v):
        if k == _BK_LEVEL:
            return v
        if k == _BK_NONE and self.in_nonkernel:
            return -1
        if k == _BK_SCALAR:
            if self.scalars[v] == 0:
                return 0
            raise LtarError("unexpected scalar %d for Level" % self.scalars[v])
        if k == _BK_OBJ:
            return self._level_from_ctor(self.shared_objs[v])
        raise LtarError("expected Level backref, got kind %d" % k)

    def _dec_level_exprish(self):
        op = self.zr.read_u8()
        if op == _OP_SHARE:
            self._enter_depth()
            lidx = self._dec_level_exprish()
            self._leave_depth()
            self._push_bref(_BK_LEVEL, lidx)
            return lidx
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            return self._level_from_kv(k, v)
        if self._is_scalar_op(op):
            self._expect_zero_scalar(op, "Level")
            return 0
        if op == _EOP_OBJ_ESCAPE:
            self._enter_depth()
            lidx = self._dec_level_obj()
            self._leave_depth()
            return lidx
        return self._dec_level_exprish_op(op)

    def _dec_level_exprish_op(self, op):
        self._enter_depth()
        if op == _EOP_LEVEL_SUCC:
            res = self._intern_level_succ(self._dec_level_exprish())
        elif op == _EOP_LEVEL_MAX or op == _EOP_LEVEL_IMAX:
            c0 = self._dec_level_exprish()
            c1 = self._dec_level_exprish()
            res = self._intern_level_binop(c0, c1, op == _EOP_LEVEL_MAX)
        elif op == _EOP_LEVEL_PARAM:
            res = self._intern_level_param(self._dec_temp_name_exprish())
        elif op == _EOP_LEVEL_MVAR:
            if not self.in_nonkernel:
                raise LtarError("Level.mvar not allowed in kernel ConstantInfo")
            self._skip_exprish_inner()
            res = -1
        else:
            raise LtarError("unexpected Level exprish opcode 0x%x" % op)
        self._leave_depth()
        return res

    def _dec_level_obj(self):
        op = self.zr.read_u8()
        if op == _OP_EXPRISH:
            self._enter_depth()
            lidx = self._dec_level_exprish()
            self._leave_depth()
            return lidx
        if op == _OP_SHARE:
            self._enter_depth()
            lidx = self._dec_level_obj()
            self._leave_depth()
            self._push_bref(_BK_LEVEL, lidx)
            return lidx
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            return self._level_from_kv(k, v)
        if self._is_scalar_op(op):
            self._expect_zero_scalar(op, "Level")
            return 0
        return self._level_from_ctor(self._read_ctor_obj(op))

    def _level_list_from_obj(self, obj):
        cached = obj.cached_lidxs
        if cached is not None:
            return cached, obj.cached_has_lp
        fks, fvs = self._unpack_list_obj(obj, "Level")
        lvls = self.dag.levels
        lidxs = newlist_hint(len(fks))
        has_lp = False
        for i in range(len(fks)):
            lidx = self._level_from_kv(fks[i], fvs[i])
            if lidx < 0:
                return None, False
            if lvls[lidx].has_param:
                has_lp = True
            lidxs.append(lidx)
        obj.cached_lidxs = lidxs
        obj.cached_has_lp = has_lp
        return lidxs, has_lp

    def _level_list_from_kv(self, k, v):
        if k == _BK_SCALAR and self.scalars[v] == 0:
            return [], False
        if k == _BK_OBJ:
            return self._level_list_from_obj(self.shared_objs[v])
        if k == _BK_NONE and self.in_nonkernel:
            return None, False
        raise LtarError("unexpected Level list kind %d" % k)

    def _dec_level_list_obj(self):
        """Decode `List Level` -> ``(level_idxs, has_level_param)``."""
        zr = self.zr
        op = zr.read_u8()
        if op == _OP_SCALAR_ZERO:  # List.nil (most common!)
            return [], False
        if op == _OP_SHARE or self._is_backref_op(op):
            k, v = self._dec_bref_or_shared_kv(op)
            return self._level_list_from_kv(k, v)
        if self._is_scalar_op(op):
            self._expect_zero_scalar(op, "List Level")
            return [], False

        lvls = self.dag.levels
        lidxs = []
        has_lp = False
        invalid = False
        while True:
            sc_words = self._expect_cons_header(op, "Level")
            lidx = self._dec_level_obj()
            if lidx < 0:
                invalid = True
            else:
                if lvls[lidx].has_param:
                    has_lp = True
                lidxs.append(lidx)
            if sc_words > 0:
                zr.skip(sc_words << 3)
            op = zr.read_u8()
            if op == _OP_SCALAR_ZERO:
                return (None, False) if invalid else (lidxs, has_lp)
            if op == _OP_SHARE or self._is_backref_op(op):
                k, v = self._dec_bref_or_shared_kv(op)
                tail, t_lp = self._level_list_from_kv(k, v)
                if invalid or tail is None:
                    return None, False
                for x in tail:
                    lidxs.append(x)
                return lidxs, has_lp or t_lp
            if self._is_scalar_op(op):
                self._expect_zero_scalar(op, "List Level")
                return (None, False) if invalid else (lidxs, has_lp)

    # ---- Typed decoders: Literal ------------------------------------------

    def _lit_from_ctor(self, obj):
        if obj.tag == LIT_TAG_NAT and len(obj.field_kinds) == 1:
            return _mk_litnat(
                self._nat_bigint_from_kv(obj.field_kinds[0], obj.field_vals[0])
            )
        if obj.tag == LIT_TAG_STR and len(obj.field_kinds) == 1:
            if obj.field_kinds[0] != _BK_STR:
                raise LtarError("expected String in Literal.strVal")
            return _mk_litstr(self.strings[obj.field_vals[0]])
        raise LtarError("unexpected Literal Ctor tag %d" % obj.tag)

    def _dec_lit_obj(self):
        return self._lit_from_ctor(self._dec_ctor_obj("Literal"))

    # ---- Typed decoders: Expr -> FlatDAG ----------------------------------

    def _check_bvar(self, bidx):
        if bidx < 0 or bidx >= _LOOSE_MASK:
            raise LtarError("bvar index out of range: %d" % bidx)
        return bidx

    def _check_proj_idx(self, fidx):
        if fidx < 0 or fidx > _MAX_PROJ_IDX:
            raise LtarError("projection field index out of range: %d" % fidx)
        return fidx

    def _emit_const(self, cnidx, lidxs, has_lp):
        dag = self.dag
        nl = len(lidxs)
        if nl == 0:
            m0 = self._const0_nids
            if m0 is None:
                m0 = self._const0_nids = U32Map(1 << 10, keep_cap=1 << 16)
            key = cnidx + 1
            nid = m0.get(key, 0)
            if nid != 0:
                if (_s32(dag.nodes[nid * 3]) & DAG_SHARED_BIT) == 0:
                    self._mark_dag_shared(nid)
                return nid
            nid = self._alloc_nid()
            dag.set_const0(nid, cnidx, 0)
            m0.set(key, nid)
            return nid
        if nl == 1:
            l0 = lidxs[0]
            m1 = self._const1_nids
            if m1 is None:
                m1 = self._const1_nids = PairMap(1 << 10, keep_cap=1 << 16)
            key = cnidx + 1
            nid = m1.get(key, l0, 0)
            if nid != 0:
                if (_s32(dag.nodes[nid * 3]) & DAG_SHARED_BIT) == 0:
                    self._mark_dag_shared(nid)
                return nid
            nid = self._alloc_nid()
            dag.set_const1(nid, cnidx, l0, has_lp, 0)
            m1.set(key, l0, nid)
            return nid
        if nl == 2:
            l0 = lidxs[0]
            l1 = lidxs[1]
            if 0 <= l0 < (1 << 31) and 0 <= l1 < (1 << 31):
                m2 = self._const2_nids
                if m2 is None:
                    m2 = self._const2_nids = PairMap(1 << 8, keep_cap=1 << 14)
                k1 = cnidx + 1
                k2 = (l0 << 32) | l1
                nid = m2.get(k1, k2, 0)
                if nid != 0:
                    if (_s32(dag.nodes[nid * 3]) & DAG_SHARED_BIT) == 0:
                        self._mark_dag_shared(nid)
                    return nid
                nid = self._alloc_nid()
                dag.set_const2(nid, cnidx, l0, l1, has_lp, 0)
                m2.set(k1, k2, nid)
                return nid
            nid = self._alloc_nid()
            dag.set_const2(nid, cnidx, l0, l1, has_lp, 0)
            return nid
        if nl == 3:
            l0 = lidxs[0]
            l1 = lidxs[1]
            l2 = lidxs[2]
            if (0 <= cnidx < (1 << 41) - 1
                    and 0 <= l0 < (1 << 21)
                    and 0 <= l1 < (1 << 31)
                    and 0 <= l2 < (1 << 31)):
                m3 = self._const3_nids
                if m3 is None:
                    m3 = self._const3_nids = PairMap(1 << 8, keep_cap=1 << 14)
                k1 = ((cnidx + 1) << 21) | l0
                k2 = (l1 << 32) | l2
                nid = m3.get(k1, k2, 0)
                if nid != 0:
                    if (_s32(dag.nodes[nid * 3]) & DAG_SHARED_BIT) == 0:
                        self._mark_dag_shared(nid)
                    return nid
                nid = self._alloc_nid()
                dag.set_const_many(nid, cnidx, lidxs, has_lp, 0)
                m3.set(k1, k2, nid)
                return nid
        nid = self._alloc_nid()
        dag.set_const_many(nid, cnidx, lidxs, has_lp, 0)
        return nid

    @always_inline
    def _emit_sort(self, lidx):
        if lidx < 0:
            return -1
        dag = self.dag
        nid = self._alloc_nid()
        dag.set_sort(nid, lidx, dag.levels[lidx].has_param, 0)
        return nid

    @always_inline
    def _emit_binder(self, tag, style, bnidx, tid, bid):
        if tid < 0 or bid < 0:
            return -1
        nid = self._alloc_nid()
        self.dag.set_binder(nid, tag, style, bnidx, tid, bid, 0)
        return nid

    @always_inline
    def _emit_let(self, bnidx, tid, vid, bid):
        if tid < 0 or vid < 0 or bid < 0:
            return -1
        nid = self._alloc_nid()
        self.dag.set_let(nid, bnidx, tid, vid, bid, 0)
        return nid

    @always_inline
    def _emit_proj(self, snidx, fidx, sid):
        if sid < 0:
            return -1
        nid = self._alloc_nid()
        self.dag.set_proj(nid, snidx, fidx, sid, 0)
        return nid

    @always_inline
    def _binder_name_from_kv(self, k, v):
        if self.keep_binder_names:
            return self.name_pool.to_dag_idx(self._temp_name_from_kv(k, v))
        return 0

    @always_inline
    def _expr_from_kv(self, k, v):
        if k == _BK_EXPR:
            return v
        return self._expr_from_kv_slow(k, v)

    @dont_inline
    def _expr_from_kv_slow(self, k, v):
        if k == _BK_NONE and self.in_nonkernel:
            return -1
        if k == _BK_OBJ:
            return self._expr_from_ctor_obj(self.shared_objs[v])
        raise LtarError("expected Expr backref, got kind %d" % k)

    def _expr_from_ctor_obj(self, obj):
        """Materialize a generic Ctor `_LgzObj` (tags 0..11) into `FlatDAG`."""
        cached = obj.cached_nid
        if cached != -2:
            if cached < 0:
                if not self.in_nonkernel:
                    raise LtarError("non-kernel fvar/mvar in kernel Expr")
            else:
                self._mark_dag_shared(cached)
            return cached
        self._enter_depth()
        dag = self.dag
        t = obj.tag
        fks = obj.field_kinds
        fvs = obj.field_vals
        nf = len(fks)
        nid = -1
        if t == EXPR_TAG_BVAR and nf == 1:
            bidx = self._check_bvar(self._nat_int_from_kv(fks[0], fvs[0]))
            nid = self._alloc_nid()
            dag.set_bvar(nid, bidx, 0)
        elif (t == EXPR_TAG_FVAR or t == EXPR_TAG_MVAR) and nf == 1:
            if not self.in_nonkernel:
                raise LtarError("Expr.fvar/mvar not allowed in kernel")
            nid = -1
        elif t == EXPR_TAG_SORT and nf == 1:
            nid = self._emit_sort(self._level_from_kv(fks[0], fvs[0]))
        elif t == EXPR_TAG_CONST and nf == 2:
            tid = self._temp_name_from_kv(fks[0], fvs[0])
            cnidx = self.name_pool.to_dag_idx(tid)
            lidxs, has_lp = self._level_list_from_kv(fks[1], fvs[1])
            if lidxs is not None:
                nid = self._emit_const(cnidx, lidxs, has_lp)
        elif t == EXPR_TAG_APP and nf == 2:
            fn_id = self._expr_from_kv(fks[0], fvs[0])
            arg_id = self._expr_from_kv(fks[1], fvs[1])
            if fn_id >= 0 and arg_id >= 0:
                nid = self._alloc_nid()
                dag.set_app(nid, fn_id, arg_id, 0)
        elif (t == EXPR_TAG_LAM or t == EXPR_TAG_FORALL) and nf == 3:
            bnidx = self._binder_name_from_kv(fks[0], fvs[0])
            tid_e = self._expr_from_kv(fks[1], fvs[1])
            bid_e = self._expr_from_kv(fks[2], fvs[2])
            binfo = ord(obj.scalars[8]) if len(obj.scalars) > 8 else 0
            nid = self._emit_binder(
                DAG_LAM if t == EXPR_TAG_LAM else DAG_FORALL,
                BINDER_STYLES[binfo & 3], bnidx, tid_e, bid_e,
            )
        elif t == EXPR_TAG_LET and nf == 4:
            bnidx = self._binder_name_from_kv(fks[0], fvs[0])
            tid_e = self._expr_from_kv(fks[1], fvs[1])
            vid_e = self._expr_from_kv(fks[2], fvs[2])
            bid_e = self._expr_from_kv(fks[3], fvs[3])
            nid = self._emit_let(bnidx, tid_e, vid_e, bid_e)
        elif t == EXPR_TAG_LIT and nf == 1:
            if fks[0] != _BK_OBJ:
                raise LtarError("expected Literal in Expr.lit")
            lit = self._lit_from_ctor(self.shared_objs[fvs[0]])
            nid = self._alloc_nid()
            dag.set_lit(nid, lit, 0)
        elif t == EXPR_TAG_MDATA and nf == 2:
            nid = self._expr_from_kv(fks[1], fvs[1])
        elif t == EXPR_TAG_PROJ and nf == 3:
            snidx = self.name_pool.to_dag_idx(
                self._temp_name_from_kv(fks[0], fvs[0])
            )
            fidx = self._check_proj_idx(self._nat_int_from_kv(fks[1], fvs[1]))
            nid = self._emit_proj(snidx, fidx, self._expr_from_kv(fks[2], fvs[2]))
        else:
            raise LtarError(
                "unexpected Expr Ctor tag=%d nobjs=%d" % (t, nf)
            )
        obj.cached_nid = nid
        self._leave_depth()
        return nid

    @always_inline
    def _dec_exprish_fast(self):
        op = self.zr.read_u8()
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if k == _BK_EXPR:
                return v
            return self._expr_from_kv_slow(k, v)
        return self._dec_exprish_non_bref(op)

    @dont_inline
    def _dec_exprish_non_bref(self, op):
        if op == _OP_SHARE:
            self._enter_depth()
            nid = self._dec_exprish_fast()
            self._leave_depth()
            self._push_bref(_BK_EXPR, nid)
            return nid
        if op == _EOP_OBJ_ESCAPE:
            self._enter_depth()
            nid = self._dec_expr_obj()
            self._leave_depth()
            return nid
        return self._dec_exprish_op(op)

    def _dec_exprish(self):
        return self._dec_exprish_fast()

    def _dec_exprish_op(self, op):
        self._enter_depth()
        dag = self.dag
        if _EOP_APP_MIN <= op <= _EOP_CONST_APP_MAX:
            if op <= _EOP_APP_MAX:
                fn_id = self._dec_exprish_fast()
            else:
                cnidx = self._dec_dag_name_exprish()
                lidxs, has_lp = self._dec_level_list_obj()
                fn_id = -1 if lidxs is None else self._emit_const(cnidx, lidxs, has_lp)
            n = op & _EOP_APP_ARITY_MASK
            i = 0
            while i < n:
                arg_id = self._dec_exprish_fast()
                if fn_id < 0 or arg_id < 0:
                    fn_id = -1
                else:
                    nid = self._alloc_nid()
                    dag.set_app(nid, fn_id, arg_id, 0)
                    fn_id = nid
                i += 1
            res = fn_id
        elif (op & _EOP_BINDER_MASK) == _EOP_BINDER_BASE:
            bnidx = self._dec_binder_name_exprish()
            tid = self._dec_exprish()
            bid = self._dec_exprish()
            res = self._emit_binder(
                DAG_LAM if op < _EOP_FORALL_BASE else DAG_FORALL,
                BINDER_STYLES[op & 3], bnidx, tid, bid,
            )
        elif op == _EOP_BVAR:
            bidx = self._check_bvar(self._dec_nat_int_obj())
            res = self._alloc_nid()
            dag.set_bvar(res, bidx, 0)
        elif op == _EOP_SORT:
            res = self._emit_sort(self._dec_level_exprish())
        elif op == _EOP_LET or op == _EOP_LET_NONDEP:
            bnidx = self._dec_binder_name_exprish()
            tid = self._dec_exprish()
            vid = self._dec_exprish()
            bid = self._dec_exprish()
            res = self._emit_let(bnidx, tid, vid, bid)
        elif op == _EOP_MDATA:
            self._skip_obj()
            res = self._dec_exprish()
        elif op == _EOP_PROJ:
            snidx = self._dec_dag_name_exprish()
            fidx = self._check_proj_idx(self._dec_nat_int_obj())
            res = self._emit_proj(snidx, fidx, self._dec_exprish())
        elif op == _EOP_LIT:
            lit = self._dec_lit_obj()
            res = self._alloc_nid()
            dag.set_lit(res, lit, 0)
        elif op == _EOP_FVAR or op == _EOP_MVAR:
            if not self.in_nonkernel:
                raise LtarError(
                    "Expr.fvar/mvar (0x%x) not allowed in kernel ConstantInfo" % op
                )
            self._skip_exprish_inner()
            res = -1
        else:
            raise LtarError("unexpected Expr exprish opcode 0x%x" % op)
        self._leave_depth()
        return res

    def _dec_expr_obj(self):
        op = self.zr.read_u8()
        if op == _OP_EXPRISH:
            self._enter_depth()
            nid = self._dec_exprish()
            self._leave_depth()
            return nid
        if op == _OP_SHARE:
            self._enter_depth()
            nid = self._dec_expr_obj()
            self._leave_depth()
            self._push_bref(_BK_EXPR, nid)
            return nid
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            return self._expr_from_kv(k, v)
        return self._expr_from_ctor_obj(self._read_ctor_obj(op))
