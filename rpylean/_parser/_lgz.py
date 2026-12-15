"""
Streaming decoder for `LGZ` (`LGZ!`/`LGZ1`/`LGZ2`/`LGZ3`) compressed Lean 4
`.olean` payloads.

Decodes `LGZ` bytecode directly into `FlatDAG` expression nodes and
`Declaration` objects while reusing `FlatDAG`'s persistent name/level interning
tables across all `.olean` entries in an `.ltar` archive.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import import_from_mixin
from rpython.rlib.rarithmetic import intmask, r_uint, r_ulonglong

from rpylean._objects._decls import (
    HINT_ABBREV,
    HINT_OPAQUE,
    RecRule,
    _freeze_level_names,
)
from rpylean._objects._lean_abi import (
    CI_EXPECTED_NOBJS,
    CI_TAG_AXIOM,
    CI_TAG_CTOR,
    CI_TAG_DEFN,
    CI_TAG_INDUCT,
    CI_TAG_OPAQUE,
    CI_TAG_QUOT,
    CI_TAG_THM,
    HINTS_TAG_ABBREV,
    HINTS_TAG_OPAQUE,
    HINTS_TAG_REGULAR,
    SAFETY_FROM_LEAN,
    def_mutual_all,
)
from rpylean._parser._lgz_expr import _LgzExprMixin
from rpylean._parser._lgz_ops import _LgzWireMixin
from rpylean._parser._lgz_wire import (
    _BK_CONSTANTS_ARR,
    _BK_CVAL,
    _BK_DECL,
    _BK_NONE,
    _BK_OBJ,
    _BK_SCALAR,
    _OP_ARRAY,
    _OP_SCALAR_ZERO,
    _OP_SHARE,
    _SPECULATIVE_FALLBACK_MAX,
    _append_idx,
    _BackrefTable,
    _LgzCVal,
    _LgzObj,
    _NamePool,
    _sc_byte,
    _unpack_u32_le_uint,
    read_lgz_header,  # noqa: F401
)
from rpylean._rlib import rposix
from rpylean.exceptions import LtarError

# ---- Streaming LGZ bytecode decoder ---------------------------------------

class _LgzDecoder(object):
    """Decodes an `LGZ!`..`LGZ3` stream directly into `FlatDAG` + `Declaration`s."""

    _attrs_ = [
        'zr', 'dag', 'next_nid', 'keep_binder_names',
        'brefs', 'name_pool',
        '_const0_nids', '_const1_nids', '_const2_nids', '_const3_nids',
        'scalars', 'strings', 'bigints', 'shared_objs', 'shared_cvals',
        'decls', 'decl_by_name', 'decl_part', 'entry_decl_start', 'cur_part',
        'in_nonkernel', 'depth',
    ]

    import_from_mixin(_LgzWireMixin)
    import_from_mixin(_LgzExprMixin)

    def __init__(
        self, zr, dag, next_nid, keep_binder_names, decls, decl_by_name,
        uncomp_size,
    ):
        self.zr = zr
        self.dag = dag
        self.next_nid = next_nid
        self.keep_binder_names = keep_binder_names
        self.brefs = None
        self.name_pool = None
        self._const0_nids = None
        self._const1_nids = None
        self._const2_nids = None
        self._const3_nids = None
        self.scalars = []
        self.strings = []
        self.bigints = []
        self.shared_objs = []
        self.shared_cvals = []
        self.decls = decls
        self.decl_by_name = decl_by_name
        self.decl_part = []
        self.entry_decl_start = len(decls)
        self.cur_part = 0
        self.in_nonkernel = False
        self.depth = 0
        # Demand-paged backref reservation on mmap platforms; fall back to a
        # small initial table if speculative reservation fails (e.g. RLIMIT_AS).
        if rposix.HAVE_MMAP_SHARED:
            bref_cap = uncomp_size >> 6
            if bref_cap < 4096:
                bref_cap = 4096
            elif bref_cap > (1 << 28):
                bref_cap = 1 << 28
        else:
            bref_cap = 4096
        name_cap = uncomp_size >> 10
        if name_cap < 4096:
            name_cap = 4096
        elif name_cap > 65536:
            name_cap = 65536
        try:
            try:
                self.brefs = _BackrefTable(
                    bref_cap, max_fallback_bytes=_SPECULATIVE_FALLBACK_MAX,
                )
            except MemoryError:
                self.brefs = _BackrefTable(4096)
            self.name_pool = _NamePool(dag, initial_cap=name_cap)
        except BaseException:
            self.free()
            raise

    def free(self):
        if self.brefs is not None:
            self.brefs.free()
            self.brefs = None
        if self.name_pool is not None:
            self.name_pool.free()
            self.name_pool = None
        if self._const0_nids is not None:
            self._const0_nids.free()
            self._const0_nids = None
        if self._const1_nids is not None:
            self._const1_nids.free()
            self._const1_nids = None
        if self._const2_nids is not None:
            self._const2_nids.free()
            self._const2_nids = None
        if self._const3_nids is not None:
            self._const3_nids.free()
            self._const3_nids = None

    # ---- Typed decoders: List Name, ReducibilityHints ---------------------

    def _name_list_from_kv(self, k, v, out):
        fks, fvs = self._unpack_list_kv(k, v, "Name")
        pool = self.name_pool
        for i in range(len(fks)):
            tid = self._temp_name_from_kv(fks[i], fvs[i])
            out.append(pool.materialize_obj(tid))

    def _dec_name_list_obj(self):
        zr = self.zr
        out = []
        while True:
            op = zr.read_u8()
            if op == _OP_SCALAR_ZERO:
                return out
            if op == _OP_SHARE or self._is_backref_op(op):
                k, v = self._dec_bref_or_shared_kv(op)
                self._name_list_from_kv(k, v, out)
                return out
            if self._is_scalar_op(op):
                self._expect_zero_scalar(op, "List Name")
                return out
            sc_words = self._expect_cons_header(op, "Name")
            out.append(self._dec_name_obj())
            if sc_words > 0:
                zr.skip(sc_words << 3)

    def _hints_from_u32(self, h):
        val = intmask(h)
        if val < 0:
            raise LtarError("ReducibilityHints.regular height out of range")
        return val

    def _hints_from_scalar(self, sc):
        if sc == HINTS_TAG_OPAQUE:
            return HINT_OPAQUE
        if sc == HINTS_TAG_ABBREV:
            return HINT_ABBREV
        raise LtarError("unexpected ReducibilityHints scalar %d" % sc)

    def _hints_from_kv(self, k, v):
        if k == _BK_SCALAR:
            return self._hints_from_scalar(self.scalars[v])
        if k == _BK_OBJ:
            obj = self.shared_objs[v]
            if obj.tag == HINTS_TAG_REGULAR and len(obj.scalars) >= 4:
                return self._hints_from_u32(_unpack_u32_le_uint(obj.scalars, 0))
            raise LtarError("unexpected ReducibilityHints Ctor tag %d" % obj.tag)
        raise LtarError("unexpected ReducibilityHints backref kind %d" % k)

    def _dec_hints_obj(self):
        op = self.zr.read_u8()
        if op == _OP_SHARE or self._is_backref_op(op):
            k, v = self._dec_bref_or_shared_kv(op)
            return self._hints_from_kv(k, v)
        if self._is_scalar_op(op):
            return self._hints_from_scalar(self._read_i64(op))
        tag, num_objs, sc_words = self._parse_ctor_header(op)
        if tag != HINTS_TAG_REGULAR or num_objs != 0 or sc_words < 1:
            raise LtarError("unexpected ReducibilityHints ctor tag=%d" % tag)
        w = self._read_scalar_u64(sc_words)
        return self._hints_from_u32(r_uint(w & r_ulonglong(0xFFFFFFFF)))

    # ---- ConstantVal, RecursorRule, ConstantInfo, ModuleData --------------

    def _dec_constant_val(self):
        op, shared = self._read_shared_op()
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if shared:
                self._push_bref(k, v)
            if k == _BK_CVAL:
                cv = self.shared_cvals[v]
                return cv.name, cv.levels, cv.type_id
            if k == _BK_OBJ:
                obj = self.shared_objs[v]
                if obj.tag != 0 or len(obj.field_kinds) != 3:
                    raise LtarError("unexpected ConstantVal Ctor")
                nm = self.name_pool.materialize_obj(
                    self._temp_name_from_kv(obj.field_kinds[0], obj.field_vals[0])
                )
                lvls_out = []
                self._name_list_from_kv(
                    obj.field_kinds[1], obj.field_vals[1], lvls_out,
                )
                type_id = self._require_valid_nid(
                    self._expr_from_kv(obj.field_kinds[2], obj.field_vals[2]),
                    "ConstantVal.type",
                )
                self._mark_dag_shared(type_id)
                return nm, _freeze_level_names(lvls_out), type_id
            raise LtarError("unexpected ConstantVal backref kind %d" % k)
        tag, num_objs, sc_words = self._parse_ctor_header(op)
        if tag != 0 or num_objs != 3:
            raise LtarError(
                "unexpected ConstantVal header tag=%d nobjs=%d" % (tag, num_objs)
            )
        name = self._dec_name_obj()
        levels = _freeze_level_names(self._dec_name_list_obj())
        type_id = self._require_valid_nid(self._dec_expr_obj(), "ConstantVal.type")
        if sc_words > 0:
            self.zr.skip(sc_words << 3)
        if shared:
            self._mark_dag_shared(type_id)
            self.brefs.push(
                _BK_CVAL,
                _append_idx(self.shared_cvals, _LgzCVal(name, levels, type_id)),
            )
        return name, levels, type_id

    def _rec_rule_from_ctor(self, obj):
        if obj.tag != 0 or len(obj.field_kinds) != 3:
            raise LtarError("unexpected RecursorRule Ctor")
        ctor_name = self.name_pool.materialize_obj(
            self._temp_name_from_kv(obj.field_kinds[0], obj.field_vals[0])
        )
        nfields = self._nat_int_from_kv(obj.field_kinds[1], obj.field_vals[1])
        rhs_id = self._require_valid_nid(
            self._expr_from_kv(obj.field_kinds[2], obj.field_vals[2]),
            "RecursorRule.rhs",
        )
        self._mark_dag_shared(rhs_id)
        return RecRule(ctor_name, nfields, None, rhs_id)

    def _dec_rec_rule_obj(self):
        return self._rec_rule_from_ctor(self._dec_ctor_obj("RecursorRule"))

    def _dec_rec_rules_list_obj(self):
        zr = self.zr
        rules = []
        while True:
            op = zr.read_u8()
            if op == _OP_SCALAR_ZERO:
                return rules
            if op == _OP_SHARE or self._is_backref_op(op):
                k, v = self._dec_bref_or_shared_kv(op)
                fks, fvs = self._unpack_list_kv(k, v, "RecursorRule")
                for i in range(len(fks)):
                    if fks[i] != _BK_OBJ:
                        raise LtarError("unexpected RecursorRule item")
                    rules.append(
                        self._rec_rule_from_ctor(self.shared_objs[fvs[i]])
                    )
                return rules
            if self._is_scalar_op(op):
                self._expect_zero_scalar(op, "List RecursorRule")
                return rules
            sc_words = self._expect_cons_header(op, "RecursorRule")
            rules.append(self._dec_rec_rule_obj())
            if sc_words > 0:
                zr.skip(sc_words << 3)

    def _dec_constant_info(self):
        op, shared_ci = self._read_shared_op()
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if shared_ci:
                self._push_bref(k, v)
            if k != _BK_DECL:
                raise LtarError("expected ConstantInfo backref, got kind %d" % k)
            return self.decls[v]

        ci_tag, ci_nobjs, ci_sc = self._parse_ctor_header(op)
        if ci_nobjs != 1 or ci_sc != 0:
            raise LtarError(
                "unexpected ConstantInfo wrapper tag=%d nobjs=%d" % (ci_tag, ci_nobjs)
            )
        if ci_tag < 0 or ci_tag >= len(CI_EXPECTED_NOBJS):
            raise LtarError("unexpected ConstantInfo tag %d" % ci_tag)

        vop, shared_val = self._read_shared_op()
        if self._is_backref_op(vop):
            raise LtarError("unexpected backref for *Val inside ConstantInfo")
        vtag, vnobjs, vsc = self._parse_ctor_header(vop)
        if vtag != 0 or vnobjs != CI_EXPECTED_NOBJS[ci_tag]:
            raise LtarError("unexpected ConstantInfo[%d] value header" % ci_tag)
        if (ci_tag == CI_TAG_THM and vsc != 0) or (ci_tag != CI_TAG_THM and vsc < 1):
            raise LtarError(
                "unexpected ConstantInfo[%d] scalar count %d" % (ci_tag, vsc)
            )

        name, levels, type_id = self._dec_constant_val()
        if ci_tag == CI_TAG_AXIOM:
            sc0 = self._read_scalar_u64(vsc)
            decl = name.axiom(
                type=None, levels=levels,
                is_unsafe=_sc_byte(sc0, 0) != 0, type_id=type_id,
            )
        elif ci_tag == CI_TAG_DEFN:
            value_id = self._require_valid_nid(
                self._dec_expr_obj(), "DefinitionVal.value",
            )
            hint = self._dec_hints_obj()
            all_names = self._dec_name_list_obj()
            sc0 = self._read_scalar_u64(vsc)
            sb = _sc_byte(sc0, 0)
            if sb >= len(SAFETY_FROM_LEAN):
                raise LtarError("unexpected DefinitionSafety byte %d" % sb)
            safety = SAFETY_FROM_LEAN[sb]
            decl = name.definition(
                type=None, value=None, hint=hint, levels=levels,
                safety=safety, all=def_mutual_all(name, safety, all_names),
                value_id=value_id, type_id=type_id,
            )
        elif ci_tag == CI_TAG_THM:
            value_id = self._require_valid_nid(
                self._dec_expr_obj(), "TheoremVal.value",
            )
            self._skip_obj()  # all
            decl = name.theorem(
                type=None, value=None, levels=levels,
                value_id=value_id, type_id=type_id,
            )
        elif ci_tag == CI_TAG_OPAQUE:
            value_id = self._require_valid_nid(
                self._dec_expr_obj(), "OpaqueVal.value",
            )
            self._skip_obj()  # all
            sc0 = self._read_scalar_u64(vsc)
            decl = name.opaque(
                type=None, value=None, levels=levels,
                is_unsafe=_sc_byte(sc0, 0) != 0,
                value_id=value_id, type_id=type_id,
            )
        elif ci_tag == CI_TAG_QUOT:
            sc0 = self._read_scalar_u64(vsc)
            qkind = _sc_byte(sc0, 0)
            if qkind < 0 or qkind > 3:
                raise LtarError("unexpected QuotKind byte %d" % qkind)
            decl = name.quotient(
                type=None, kind=qkind, levels=levels, type_id=type_id,
            )
        elif ci_tag == CI_TAG_INDUCT:
            num_params = self._dec_nat_int_obj()
            num_indices = self._dec_nat_int_obj()
            all_names = self._dec_name_list_obj()
            if not all_names:
                raise LtarError("InductiveVal has empty `all` list")
            ctor_names = self._dec_name_list_obj()
            num_nested = self._dec_nat_int_obj()
            sc0 = self._read_scalar_u64(vsc)
            decl = name.inductive(
                type=None,
                all=all_names,
                num_nested=num_nested,
                num_params=num_params,
                num_indices=num_indices,
                is_reflexive=_sc_byte(sc0, 16) != 0,
                is_recursive=_sc_byte(sc0, 0) != 0,
                levels=levels,
                ctor_names=ctor_names,
                is_unsafe=_sc_byte(sc0, 8) != 0,
                type_id=type_id,
            )
        elif ci_tag == CI_TAG_CTOR:
            induct = self._dec_name_obj()
            cidx = self._dec_nat_int_obj()
            num_params = self._dec_nat_int_obj()
            num_fields = self._dec_nat_int_obj()
            sc0 = self._read_scalar_u64(vsc)
            decl = name.constructor(
                type=None,
                num_params=num_params,
                num_fields=num_fields,
                cidx=cidx,
                levels=levels,
                is_unsafe=_sc_byte(sc0, 0) != 0,
                induct=induct,
                type_id=type_id,
            )
        else:  # CI_TAG_REC
            all_names = self._dec_name_list_obj()
            if not all_names:
                raise LtarError("RecursorVal has empty `all` list")
            num_params = self._dec_nat_int_obj()
            num_indices = self._dec_nat_int_obj()
            num_motives = self._dec_nat_int_obj()
            num_minors = self._dec_nat_int_obj()
            rules = self._dec_rec_rules_list_obj()
            sc0 = self._read_scalar_u64(vsc)
            decl = name.recursor(
                type=None,
                all=all_names,
                rules=rules,
                k=_sc_byte(sc0, 0) != 0,
                num_params=num_params,
                num_indices=num_indices,
                num_motives=num_motives,
                num_minors=num_minors,
                levels=levels,
                is_unsafe=_sc_byte(sc0, 8) != 0,
                type_id=type_id,
            )

        if shared_val:
            self.brefs.push(_BK_NONE, 0)

        decl_pos = self._record_decl(decl)
        if shared_ci:
            self.brefs.push(_BK_DECL, decl_pos)
        return decl

    def _record_decl(self, decl):
        prev_pos = self.decl_by_name.get(decl.name, -1)
        if prev_pos >= self.entry_decl_start:
            rel = prev_pos - self.entry_decl_start
            if self.decl_part[rel] < self.cur_part:
                # Multi-part LGZ3 (.olean -> .olean.server -> .olean.private):
                # a later part upgrades an earlier exported stub.
                self.decls[prev_pos] = decl
                self.decl_part[rel] = self.cur_part
                return prev_pos
        pos = len(self.decls)
        self.decls.append(decl)
        self.decl_part.append(self.cur_part)
        if prev_pos < 0:
            self.decl_by_name[decl.name] = pos
        return pos

    def _push_shared_array_bref(self, n, is_constants=False):
        if n == 0:
            self.brefs.push(
                _BK_OBJ,
                _append_idx(self.shared_objs, _LgzObj(-1, [], [], "")),
            )
        elif is_constants:
            self.brefs.push(_BK_CONSTANTS_ARR, 0)
        else:
            self.brefs.push(_BK_NONE, 0)

    def _begin_array_obj(self, label, is_constants=False):
        """Parse an Array field header (handling `0xFF` and backrefs).

        Returns ``(count, shared)``, with ``count == -1`` if a backref was
        consumed.
        """
        op, shared = self._read_shared_op()
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if shared:
                self._push_bref(k, v)
            if is_constants and k != _BK_CONSTANTS_ARR and (
                k != _BK_OBJ
                or self.shared_objs[v].tag != -1
                or len(self.shared_objs[v].field_kinds) != 0
            ):
                raise LtarError(
                    "unexpected non-empty backref for ModuleData.%s" % label
                )
            return -1, False
        if op != _OP_ARRAY:
            raise LtarError("expected Array for ModuleData.%s" % label)
        return self._read_nonneg_i64(self.zr.read_u8(), label), shared

    def decode_module_data(self, part_idx, skip_tail=True):
        """Decode one top-level `ModuleData` object from the `LGZ` stream."""
        self.cur_part = part_idx
        op, shared_md = self._read_shared_op()
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if shared_md:
                self._push_bref(k, v)
            return
        tag, num_objs, sc_words = self._parse_ctor_header(op)
        if tag != 0 or num_objs < 3:
            raise LtarError(
                "unexpected ModuleData header tag=%d nobjs=%d" % (tag, num_objs)
            )

        # Field 0: imports (skip, maintaining 0xff backrefs).
        self._skip_obj()

        # Field 1: constNames (Array Name).
        n_cn, shared_cn = self._begin_array_obj("constNames")
        if n_cn >= 0:
            pool = self.name_pool
            i = 0
            while i < n_cn:
                pool.to_dag_idx(self._dec_temp_name_obj())
                i += 1
            if shared_cn:
                self._push_shared_array_bref(n_cn)

        # Field 2: constants (Array ConstantInfo).
        n_cs, shared_cs = self._begin_array_obj(
            "constants", is_constants=True,
        )
        if n_cs >= 0:
            i = 0
            while i < n_cs:
                self._dec_constant_info()
                i += 1
            if shared_cs:
                self._push_shared_array_bref(n_cs, is_constants=True)

        # Remaining fields (extraConstNames, entries, ...): skip only when
        # another LGZ part follows in the same zstd stream.
        if skip_tail:
            f = 3
            while f < num_objs:
                self._skip_obj()
                f += 1
            if sc_words > 0:
                self.zr.skip(sc_words << 3)
            if shared_md:
                self.brefs.push(_BK_NONE, 0)


def decode_lgz_stream(
    zr, dag, next_nid, keep_binder_names, decls, decl_by_name,
    uncomp_size, part_count,
):
    """Decode ``part_count`` `ModuleData` parts from an `LGZ` stream into
    ``dag`` and ``decls``, returning the updated ``next_nid``."""
    dec = _LgzDecoder(
        zr, dag, next_nid, keep_binder_names,
        decls, decl_by_name, uncomp_size,
    )
    try:
        for p in range(part_count):
            dec.decode_module_data(p, skip_tail=(p + 1 < part_count))
        return dec.next_nid
    finally:
        dec.free()
