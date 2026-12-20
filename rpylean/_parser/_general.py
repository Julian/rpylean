"""
General ``rjson.Cursor`` NDJSON record decoder for lean4export streams.
"""

from __future__ import absolute_import

from rpython.rlib.rbigint import rbigint
from rpython.rlib.rstring import StringBuilder

from rpylean import objects
from rpylean._objects import _dag, _exprs
from rpylean._parser._inductive import (
    _check_nonempty,
    _level_names,
    parse_inductive,
    parse_recursor,
)
from rpylean._parser._refcount import _get_level
from rpylean._rlib.rjson import Cursor, JSONError, JsonObject, JsonStr
from rpylean.exceptions import ExportVersionError, MalformedLine

EXPORT_VERSION = "3.2.0"

_NAME_STR_KEYS = {"pre": None, "str": None}
_NAME_NUM_KEYS = {"pre": None, "i": None}
_APP_KEYS = {"fn": None, "arg": None}
_CONST_KEYS = {"name": None, "us": None}
_BINDER_KEYS = {"binderInfo": None, "body": None, "name": None, "type": None}
_LET_KEYS = {
    "body": None, "name": None, "nondep": None, "type": None, "value": None,
}
_PROJ_KEYS = {"idx": None, "struct": None, "typeName": None}
_MDATA_KEYS = {"expr": None, "data": None}


def _check_strict_keys(obj, allowed, what):
    _check_nonempty(obj, what)
    for key in obj.fields:
        if key not in allowed:
            raise MalformedLine("unexpected key %s in %s" % (key, what))


def validate_export_metadata(stream):
    """
    Read and validate the metadata line of an export. Raises
    ``ExportVersionError`` on mismatch.

    A metadata line carrying no version at all (e.g. the bare ``{}``
    of hand-written arena fixtures) is accepted: only an explicitly
    different version is grounds for rejecting the export.
    """
    line = stream.readline()
    if not line:
        raise ExportVersionError(None, EXPORT_VERSION)
    version = _parse_metadata_version(line)
    if version != "" and version != EXPORT_VERSION:
        raise ExportVersionError(version, EXPORT_VERSION)


def parse_cursor_general(cursor, builder):
    """General NDJSON line parser (whitespace/key-order agnostic)."""
    try:
        _parse_cursor_general(cursor, builder)
    except JSONError as err:
        raise MalformedLine(err.message)


def _parse_cursor_general(cursor, builder):
    obj = cursor.read_object()
    cursor.expect_eof()
    fields = obj.fields
    nfields = len(fields)
    if nfields == 0:
        raise MalformedLine("empty record")
    if "in" in fields:
        _parse_name(obj, builder)
    elif "il" in fields:
        _parse_universe(obj, builder)
    elif "ie" in fields:
        _parse_expr(obj, builder)
    elif nfields == 1:
        for kind, val in fields.iteritems():
            if (
                kind == "axiom" or kind == "def" or kind == "opaque"
                or kind == "thm" or kind == "quot"
            ):
                _parse_simple_decl(val.as_obj(), builder, kind)
            elif kind == "inductive":
                parse_inductive(val.as_obj(), builder)
            elif kind == "rec":
                parse_recursor(val.as_obj(), builder)
            else:
                raise MalformedLine("unknown record kind")
            break
    else:
        raise MalformedLine("unexpected keys in record")


# ---- Names ---------------------------------------------------------------

def _parse_name(obj, builder):
    """Parse `{"in":N,"str":...}` or `{"in":N,"num":...}`."""
    fields = obj.fields
    if len(fields) != 2:
        raise MalformedLine("expected 2 keys in name record")
    nidx = obj.get_uint("in")
    if "str" in fields:
        inner = obj.get_obj("str")
        _check_strict_keys(inner, _NAME_STR_KEYS, "name str")
        parent = builder.get_name(inner.get_uint("pre"))
        builder.register_name(nidx, parent.child(inner.get_str("str")))
    elif "num" in fields:
        inner = obj.get_obj("num")
        _check_strict_keys(inner, _NAME_NUM_KEYS, "name num")
        parent = builder.get_name(inner.get_uint("pre"))
        ival = inner.get("i")
        if ival is None:
            builder.register_name(nidx, parent.num_child_int(0))
        else:
            id_small, id_big = ival.as_uint_or_bigint()
            if id_big is None:
                builder.register_name(nidx, parent.num_child_int(id_small))
            else:
                builder.register_name(nidx, parent.num_child(id_big))
    else:
        raise MalformedLine("unknown name discriminator")


# ---- Universes -----------------------------------------------------------

def _parse_level_pair(items, uidx, is_max, builder):
    if len(items) != 2:
        raise MalformedLine("expected 2-element level array")
    left = _get_level(builder.levels, items[0].as_uint())
    right = _get_level(builder.levels, items[1].as_uint())
    level = (
        objects.level_max(left, right)
        if is_max
        else objects.level_imax(left, right)
    )
    builder.register_level(uidx, level)


def _parse_universe(obj, builder):
    """Parse `{"il":N,"<succ|max|imax|param>":...}`."""
    fields = obj.fields
    if len(fields) != 2:
        raise MalformedLine("expected 2 keys in universe record")
    uidx = obj.get_uint("il")
    if "succ" in fields:
        parent = obj.get_uint("succ")
        builder.register_level(uidx, _get_level(builder.levels, parent).succ())
    elif "max" in fields:
        _parse_level_pair(obj.get_list("max"), uidx, True, builder)
    elif "imax" in fields:
        _parse_level_pair(obj.get_list("imax"), uidx, False, builder)
    elif "param" in fields:
        nidx = obj.get_uint("param")
        builder.register_level(
            uidx, builder.get_name(nidx).as_level_param(),
        )
    else:
        raise MalformedLine("unknown universe discriminator")


# ---- Expressions ---------------------------------------------------------

def _parse_expr(obj, builder):
    """Slow-path JSON expression parser writing directly into `builder.dag`."""
    fields = obj.fields
    if len(fields) != 2:
        raise MalformedLine("expected 2 keys in expr record")
    eidx = obj.get_uint("ie")
    disc = ""
    val = None
    for k, v in fields.iteritems():
        if k != "ie":
            disc = k
            val = v
            break
    assert val is not None
    dag = builder.dag
    assert dag is not None

    if disc == "bvar":
        bidx = val.as_uint()
        if bidx >= _exprs._LOOSE_MASK:
            raise MalformedLine("bvar index out of range: %d" % bidx)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_bvar(dag.slot_for_ie(eidx), bidx, sbit)
        return
    if disc == "sort":
        lidx = val.as_uint()
        lvl = _get_level(builder.levels, lidx)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_sort(dag.slot_for_ie(eidx), lidx, lvl.has_param, sbit)
        return
    if disc == "app":
        app = val.as_obj()
        _check_strict_keys(app, _APP_KEYS, "app")
        fn_nid = builder.ref_dag_id(app.get_int("fn"))
        arg_nid = builder.ref_dag_id(app.get_int("arg"))
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_app(dag.slot_for_ie(eidx), fn_nid, arg_nid, sbit)
        return
    if disc == "const":
        c = val.as_obj()
        _check_strict_keys(c, _CONST_KEYS, "const")
        nidx = c.get_int("name")
        level_idxs = c.get_opt_uint_list("us")
        builder.get_name(nidx)
        has_lp = False
        if level_idxs is not None:
            for li in level_idxs:
                if _get_level(builder.levels, li).has_param:
                    has_lp = True
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dst_nid = dag.slot_for_ie(eidx)
            if level_idxs is None or len(level_idxs) == 0:
                dag.set_const0(dst_nid, nidx, sbit)
            else:
                dag.set_const_many(dst_nid, nidx, level_idxs, has_lp, sbit)
        return
    if disc == "lam" or disc == "forallE":
        b = val.as_obj()
        _check_strict_keys(b, _BINDER_KEYS, "binder")
        bcode = _binder_style_code(b.get_str("binderInfo"))
        name_idx = b.get_int("name")
        builder.check_name_exists(name_idx)
        type_nid = builder.ref_dag_id(b.get_int("type"))
        body_nid = builder.ref_dag_id(b.get_int("body"))
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            tag = _dag.DAG_LAM if disc == "lam" else _dag.DAG_FORALL
            dag.set_binder(
                dag.slot_for_ie(eidx), tag, bcode, name_idx,
                type_nid, body_nid, sbit,
            )
        return
    if disc == "letE":
        lt = val.as_obj()
        _check_strict_keys(lt, _LET_KEYS, "letE")
        name_idx = lt.get_int("name")
        builder.check_name_exists(name_idx)
        type_nid = builder.ref_dag_id(lt.get_int("type"))
        val_nid = builder.ref_dag_id(lt.get_int("value"))
        body_nid = builder.ref_dag_id(lt.get_int("body"))
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_let(
                dag.slot_for_ie(eidx), name_idx, type_nid, val_nid, body_nid,
                sbit,
            )
        return
    if disc == "natVal" or disc == "strVal" or disc == "byteArrayVal":
        raw = val.as_str()
        if disc == "natVal":
            if not raw:
                raise MalformedLine("empty natVal")
            for i in range(len(raw)):
                c = raw[i]
                if c < '0' or c > '9':
                    raise MalformedLine("invalid natVal: %s" % raw)
            lit = _exprs._mk_litnat(rbigint.fromstr(raw))
        elif disc == "strVal":
            lit = _exprs._mk_litstr(raw)
        else:
            lit = _exprs._mk_litbytearray(_decode_byte_array_hex(raw))
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_lit(dag.slot_for_ie(eidx), lit, sbit)
        return
    if disc == "proj":
        p = val.as_obj()
        _check_strict_keys(p, _PROJ_KEYS, "proj")
        idx = p.get_uint("idx")
        if idx >= (1 << 31):
            raise MalformedLine("projection field index out of range: %d" % idx)
        type_name_idx = p.get_int("typeName")
        builder.get_name(type_name_idx)
        struct_nid = builder.ref_dag_id(p.get_int("struct"))
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_proj(
                dag.slot_for_ie(eidx), type_name_idx, idx, struct_nid, sbit,
            )
        return
    if disc == "mdata":
        m = val.as_obj()
        _check_strict_keys(m, _MDATA_KEYS, "mdata")
        expr_val = m.get("expr")
        if expr_val is None:
            raise MalformedLine("mdata missing `expr`")
        src_nid = builder.ref_dag_id(expr_val.as_uint())
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.copy_node(dag.slot_for_ie(eidx), src_nid, sbit)
        return
    raise MalformedLine("unknown expr discriminator: %s" % disc)


def _hex_nibble_lower(ch):
    c = ord(ch)
    if 48 <= c <= 57:        # '0'..'9'
        return c - 48
    if 97 <= c <= 102:       # 'a'..'f'
        return c - 87
    return -1


def _decode_byte_array_hex(raw):
    """Decode a lowercase hexadecimal `byteArrayVal` string into raw bytes
    (Lean PR #16917). Rejects odd length, uppercase hex, or non-hex chars."""
    n = len(raw)
    if (n & 1) != 0:
        raise MalformedLine("byteArrayVal has odd hex length")
    if n == 0:
        return ""
    sb = StringBuilder(n >> 1)
    i = 0
    while i < n:
        hi = _hex_nibble_lower(raw[i])
        lo = _hex_nibble_lower(raw[i + 1])
        if hi < 0 or lo < 0:
            raise MalformedLine("invalid lowercase hex in byteArrayVal")
        sb.append(chr((hi << 4) | lo))
        i += 2
    return sb.build()


def _binder_style_code(info):
    if info == "default":
        return _exprs._BINDER_DEFAULT
    if info == "implicit":
        return _exprs._BINDER_IMPLICIT
    if info == "strictImplicit":
        return _exprs._BINDER_STRICT_IMPLICIT
    if info == "instImplicit":
        return _exprs._BINDER_INSTANCE
    raise MalformedLine("Unknown binder info %s" % info)


# ---- Declarations (axiom/def/opaque/thm/quot) ----------------------------

def _parse_simple_decl(rec, builder, decl_kind):
    """Parse ``axiom``, ``quot``, ``thm``, ``opaque``, or ``def``."""
    _check_nonempty(rec, decl_kind)
    level_names = _level_names(builder, rec)
    name = builder.get_name(rec.get_int("name"))
    type_eidx = rec.get_int("type")
    if decl_kind == "thm":
        decl = name.theorem(
            levels=level_names,
            type=None,
            value=None,
            value_id=builder.ref_dag_id(rec.get_int("value")),
            type_id=builder.ref_live_dag_id(type_eidx),
        )
    elif decl_kind == "opaque":
        decl = name.opaque(
            levels=level_names,
            type=None,
            value=None,
            is_unsafe=rec.get_bool("isUnsafe"),
            value_id=builder.ref_dag_id(rec.get_int("value")),
            type_id=builder.ref_live_dag_id(type_eidx),
        )
    elif decl_kind == "def":
        value_eidx = rec.get_int("value")
        all_idxs = rec.get_opt_uint_list("all")
        hint_val = rec.get("hints")
        hint = (
            objects.HINT_OPAQUE
            if hint_val is None
            else _parse_def_hint(hint_val)
        )
        safety_val = rec.get("safety")
        safety = (
            objects.SAFETY_SAFE
            if safety_val is None
            else _parse_safety(safety_val.as_str())
        )
        all_names = None
        if all_idxs is not None and len(all_idxs) > 1:
            all_names = [builder.get_name(i) for i in all_idxs]
        decl = name.definition(
            levels=level_names,
            type=None,
            value=None,
            hint=hint,
            safety=safety,
            all=all_names,
            value_id=builder.ref_live_dag_id(value_eidx),
            type_id=builder.ref_live_dag_id(type_eidx),
        )
    elif decl_kind == "axiom":
        decl = name.axiom(
            levels=level_names,
            type=None,
            is_unsafe=rec.get_bool("isUnsafe"),
            type_id=builder.ref_live_dag_id(type_eidx),
        )
    else:
        kind_val = rec.get("kind")
        if kind_val is None:
            raise MalformedLine("quot record missing `kind`")
        raw_kind = kind_val.as_str()
        try:
            quot_kind = objects.Quotient.kind_from_str(raw_kind)
        except ValueError:
            raise MalformedLine("unknown quotient kind: %s" % raw_kind)
        tid = builder.ref_live_dag_id(type_eidx)
        builder.register_quotient(
            name, None, level_names, quot_kind, type_id=tid,
        )
        return
    builder.register_declaration(decl)


def _parse_safety(raw):
    """Parse a definition's ``"safety"`` field."""
    if raw == "safe":
        return objects.SAFETY_SAFE
    if raw == "unsafe":
        return objects.SAFETY_UNSAFE
    if raw == "partial":
        return objects.SAFETY_PARTIAL
    raise MalformedLine("unknown definition safety: %s" % raw)


def _parse_def_hint(val):
    """Parse the polymorphic ``"hints"`` field — string or `{"regular":N}`."""
    if isinstance(val, JsonStr):
        raw = val.value
        if raw == "opaque":
            return objects.HINT_OPAQUE
        if raw == "abbrev":
            return objects.HINT_ABBREV
        raise MalformedLine("unknown def hint: %s" % raw)
    obj = val.as_obj()
    if len(obj.fields) != 1 or "regular" not in obj.fields:
        raise MalformedLine("invalid def hint object")
    return obj.get_uint("regular")


# ---- Metadata header -----------------------------------------------------

def _parse_metadata_version(line):
    """Read the ``version`` from the export's metadata line. Returns ``""``
    if no version is present."""
    try:
        cursor = Cursor(line)
        obj = cursor.read_object()
        cursor.expect_eof()
        meta = obj.get_opt_obj("meta")
        if meta is None:
            return ""
        fmt = meta.get_opt_obj("format")
        if fmt is not None:
            return fmt.get_str("version")
        exporter_val = meta.get("exporter")
        if isinstance(exporter_val, JsonObject):
            return exporter_val.get_str("version")
        return ""
    except JSONError as err:
        raise MalformedLine(err.message)
