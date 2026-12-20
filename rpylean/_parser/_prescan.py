"""
General whitespace/key-order-agnostic NDJSON expression reference-count
pre-scanner (fallback when SWAR compact matching misses).
"""

from rpylean._rlib.rjson import JSONError
from rpylean.exceptions import MalformedLine

_APP_KEYS = {"fn": None, "arg": None}
_BINDER_KEYS = {"binderInfo": None, "body": None, "name": None, "type": None}
_LET_KEYS = {
    "body": None, "name": None, "nondep": None, "type": None, "value": None,
}
_PROJ_KEYS = {"idx": None, "struct": None, "typeName": None}
_MDATA_KEYS = {"expr": None, "data": None}


# ---- General expression refcount pre-scanner -----------------------------

def _prescan_expr_value(counts, disc, val):
    if disc == "bvar" or disc == "sort":
        val.as_int()
        return
    if disc == "natVal" or disc == "strVal" or disc == "byteArrayVal":
        val.as_str()
        return
    if disc == "const":
        return
    if disc == "app":
        app = val.as_obj()
        app.check_keys(_APP_KEYS, "app")
        fn_eidx = app.get_int("fn")
        arg_eidx = app.get_int("arg")
        counts.bump(fn_eidx)
        counts.bump(arg_eidx)
        return
    if disc == "lam" or disc == "forallE":
        b = val.as_obj()
        b.check_keys(_BINDER_KEYS, "binder")
        b.get_str("binderInfo")
        b.get_int("name")
        type_eidx = b.get_int("type")
        body_eidx = b.get_int("body")
        counts.bump(type_eidx)
        counts.bump(body_eidx)
        return
    if disc == "letE":
        lt = val.as_obj()
        lt.check_keys(_LET_KEYS, "letE")
        lt.get_int("name")
        type_eidx = lt.get_int("type")
        value_eidx = lt.get_int("value")
        body_eidx = lt.get_int("body")
        counts.bump(type_eidx)
        counts.bump(value_eidx)
        counts.bump(body_eidx)
        return
    if disc == "proj":
        p = val.as_obj()
        p.check_keys(_PROJ_KEYS, "proj")
        p.get_int("idx")
        p.get_int("typeName")
        counts.bump(p.get_int("struct"))
        return
    if disc == "mdata":
        m = val.as_obj()
        m.check_keys(_MDATA_KEYS, "mdata")
        expr_val = m.get("expr")
        if expr_val is None:
            raise MalformedLine("mdata missing `expr`")
        counts.bump(expr_val.as_uint())
        return
    raise MalformedLine("unknown expr discriminator")


def _prescan_decl(counts, rec, has_value):
    rec.require_nonempty("decl")
    type_eidx = rec.get_int("type")
    value_eidx = rec.get_int("value") if has_value else 0
    counts.bump(type_eidx)
    if has_value:
        counts.bump(value_eidx)


def _prescan_recursor_record(counts, rec):
    rec.require_nonempty("rec")
    type_eidx = rec.get_int("type")
    for rule_val in rec.get_list("rules"):
        rule = rule_val.as_obj()
        rule.require_nonempty("rec rule")
        counts.bump(rule.get_int("rhs"))
    counts.bump(type_eidx)


def _prescan_type_array(counts, items):
    for item_val in items:
        item = item_val.as_obj()
        item.require_nonempty("inductive entry")
        counts.bump(item.get_int("type"))


def _prescan_inductive(counts, ind):
    ind.require_nonempty("inductive")
    _prescan_type_array(counts, ind.get_list("types"))
    _prescan_type_array(counts, ind.get_list("ctors"))
    for rec_val in ind.get_list("recs"):
        _prescan_recursor_record(counts, rec_val.as_obj())


def _prescan_obj_array_stream(cursor, counts, field_key, skip_depth, empty_msg):
    cursor.expect('[')
    if cursor.maybe(']'):
        return
    while True:
        cursor.expect('{')
        if cursor.maybe('}'):
            raise MalformedLine(empty_msg)
        eidx = 0
        seen_field = False
        while True:
            ks, ke, decoded = cursor.read_key_span_or_str()
            if cursor.key_eq(ks, ke, decoded, field_key):
                if seen_field:
                    raise MalformedLine("duplicate key %s" % field_key)
                seen_field = True
                eidx = cursor.read_int()
            else:
                cursor.skip_value(skip_depth)
            if cursor.maybe('}'):
                break
            cursor.expect(',')
        counts.bump(eidx)
        if cursor.maybe(']'):
            return
        cursor.expect(',')


def _prescan_rec_stream(cursor, counts):
    cursor.expect('{')
    if cursor.maybe('}'):
        raise MalformedLine("empty rec")
    type_eidx = 0
    seen_type = False
    seen_rules = False
    while True:
        ks, ke, decoded = cursor.read_key_span_or_str()
        if cursor.key_eq(ks, ke, decoded, "type"):
            if seen_type:
                raise MalformedLine("duplicate key type")
            seen_type = True
            type_eidx = cursor.read_int()
        elif cursor.key_eq(ks, ke, decoded, "rules"):
            if seen_rules:
                raise MalformedLine("duplicate key rules")
            seen_rules = True
            _prescan_obj_array_stream(cursor, counts, "rhs", 6, "empty rec rule")
        else:
            cursor.skip_value(4)
        if cursor.maybe('}'):
            break
        cursor.expect(',')
    counts.bump(type_eidx)


def _prescan_inductive_stream(cursor, counts):
    """Zero-allocation refcount prescan for ``{"inductive":{...}}`` lines."""
    if cursor.maybe('}'):
        raise MalformedLine("empty inductive")
    seen = 0
    while True:
        ks, ke, decoded = cursor.read_key_span_or_str()
        if cursor.key_eq(ks, ke, decoded, "types"):
            if seen & 1:
                raise MalformedLine("duplicate key types")
            seen |= 1
            _prescan_obj_array_stream(
                cursor, counts, "type", 4, "empty inductive entry",
            )
        elif cursor.key_eq(ks, ke, decoded, "ctors"):
            if seen & 2:
                raise MalformedLine("duplicate key ctors")
            seen |= 2
            _prescan_obj_array_stream(
                cursor, counts, "type", 4, "empty inductive entry",
            )
        elif cursor.key_eq(ks, ke, decoded, "recs"):
            if seen & 4:
                raise MalformedLine("duplicate key recs")
            seen |= 4
            cursor.expect('[')
            if not cursor.maybe(']'):
                while True:
                    _prescan_rec_stream(cursor, counts)
                    if cursor.maybe(']'):
                        break
                    cursor.expect(',')
        else:
            cursor.skip_value(2)
        if cursor.maybe('}'):
            break
        cursor.expect(',')
    cursor.expect('}')
    cursor.expect_eof()


def _prescan_line_general(cursor, counts):
    try:
        _prescan_line_general_inner(cursor, counts)
    except JSONError as err:
        raise MalformedLine(err.message)


def _prescan_line_general_inner(cursor, counts):
    if cursor.match_lit('{"inductive":{'):
        _prescan_inductive_stream(cursor, counts)
        return
    obj = cursor.read_object()
    cursor.expect_eof()
    fields = obj.fields
    nfields = len(fields)
    if nfields == 0:
        raise MalformedLine("empty record")
    if "in" in fields or "il" in fields:
        return
    if "ie" in fields:
        if nfields != 2:
            raise MalformedLine("expected 2 keys in expr record")
        eidx = obj.get_int("ie")
        disc = ""
        val = None
        for k, v in fields.iteritems():
            if k != "ie":
                disc = k
                val = v
                break
        assert val is not None
        _prescan_expr_value(counts, disc, val)
        counts.ensure(eidx)
        return
    if nfields != 1:
        raise MalformedLine("unexpected keys in record")
    key = ""
    val = None
    for k, v in fields.iteritems():
        key = k
        val = v
    assert val is not None
    if key == "thm" or key == "def" or key == "opaque":
        _prescan_decl(counts, val.as_obj(), True)
        return
    if key == "axiom" or key == "quot":
        _prescan_decl(counts, val.as_obj(), False)
        return
    if key == "inductive":
        _prescan_inductive(counts, val.as_obj())
        return
    if key == "rec":
        _prescan_recursor_record(counts, val.as_obj())
        return
    raise MalformedLine("unknown record kind")
