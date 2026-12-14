"""
General ``rjson.Cursor`` NDJSON record decoder for lean4export streams.
"""

from rpython.rlib.rbigint import rbigint

from rpylean._objects import _dag, _decls, _exprs
from rpylean._objects._decls import NO_GROUP
from rpylean import objects
from rpylean._parser._refcount import _get_level
from rpylean._rlib.rjson import Cursor, JSONError, JsonObject, JsonStr
from rpylean.exceptions import ExportVersionError, MalformedLine, ReflexiveKError


EXPORT_VERSION = "3.1.0"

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


def _check_nonempty(obj, what):
    if len(obj.fields) == 0:
        raise MalformedLine("empty %s" % what)


def _check_strict_keys(obj, allowed, what):
    if len(obj.fields) == 0:
        raise MalformedLine("empty %s" % what)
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
        if "axiom" in fields:
            _parse_simple_decl(obj.get_obj("axiom"), builder, "axiom")
        elif "def" in fields:
            _parse_simple_decl(obj.get_obj("def"), builder, "def")
        elif "opaque" in fields:
            _parse_simple_decl(obj.get_obj("opaque"), builder, "opaque")
        elif "thm" in fields:
            _parse_simple_decl(obj.get_obj("thm"), builder, "thm")
        elif "quot" in fields:
            _parse_simple_decl(obj.get_obj("quot"), builder, "quot")
        elif "inductive" in fields:
            _parse_inductive(obj.get_obj("inductive"), builder)
        elif "rec" in fields:
            rec = obj.get_obj("rec")
            _validate_recursor(rec)
            _register_recursor(builder, rec, NO_GROUP)
        else:
            raise MalformedLine("unknown record kind")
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
    if disc == "natVal":
        raw = val.as_str()
        if not raw:
            raise MalformedLine("empty natVal")
        for i in range(len(raw)):
            c = raw[i]
            if c < '0' or c > '9':
                raise MalformedLine("invalid natVal: %s" % raw)
        lit = _exprs._mk_litnat(rbigint.fromstr(raw))
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_lit(dag.slot_for_ie(eidx), lit, sbit)
        return
    if disc == "strVal":
        lit = _exprs._mk_litstr(val.as_str())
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
    level_names = _names_from_idxs(builder, rec.get_opt_uint_list("levelParams"))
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


# ---- Inductives + recursors ---------------------------------------------
#
# All fields on every entry in `types`, `ctors`, and `recs` are validated
# up front so a malformed record never partially registers declarations into
# `builder.env`. Registration order matches MutualInductive.compile:
#   - reflexive sanity check
#   - register each constructor
#   - register each recursor
#   - register each inductive itself


def _validate_inductive_type(t):
    _check_nonempty(t, "inductive type")
    t.get_opt_uint_list("all")
    t.get_opt_uint_list("ctors")
    t.get_opt_uint_list("levelParams")
    t.get_bool("isRec")
    t.get_bool("isReflexive")
    t.get_bool("isUnsafe")
    t.get_uint("name")
    t.get_uint("numIndices")
    t.get_uint("numNested")
    t.get_uint("numParams")
    t.get_uint("type")


def _validate_constructor(c):
    _check_nonempty(c, "constructor")
    c.get_uint("cidx")
    c.get_uint("induct")
    c.get_bool("isUnsafe")
    c.get_opt_uint_list("levelParams")
    c.get_uint("name")
    c.get_uint("numFields")
    c.get_uint("numParams")
    c.get_uint("type")


def _validate_recursor(r):
    _check_nonempty(r, "recursor")
    r.get_opt_uint_list("all")
    r.get_bool("isUnsafe")
    r.get_bool("k")
    r.get_opt_uint_list("levelParams")
    r.get_uint("name")
    r.get_uint("numIndices")
    r.get_uint("numMinors")
    r.get_uint("numMotives")
    r.get_uint("numParams")
    r.get_uint("type")
    for rule_val in r.get_list("rules"):
        rule = rule_val.as_obj()
        _check_nonempty(rule, "rec rule")
        rule.get_uint("ctor")
        rule.get_uint("nfields")
        rule.get_uint("rhs")


def _parse_inductive(ind, builder):
    """Parse `{"inductive":{...}}`."""
    _check_nonempty(ind, "inductive")
    types = [v.as_obj() for v in ind.get_list("types")]
    ctors = [v.as_obj() for v in ind.get_list("ctors")]
    recs = [v.as_obj() for v in ind.get_list("recs")]
    for t in types:
        _validate_inductive_type(t)
    for c in ctors:
        _validate_constructor(c)
    for r in recs:
        _validate_recursor(r)

    # Every member of the record shares one block: constructors and
    # recursors refer to the types, recursors to the constructors, and
    # the members of a mutual block to each other.
    block = len(builder.declarations)
    _register_inductive_block(builder, types, ctors, recs, block)


def _name_idxs_match(builder, idxs, expected):
    if len(idxs) != len(expected):
        return False
    for i in range(len(idxs)):
        if not builder.get_name(idxs[i]).syntactic_eq(expected[i]):
            return False
    return True


def _register_inductive_block(
    builder, types, ctor_records, rec_records, block,
):
    ntypes = len(types)
    if ntypes == 0:
        raise MalformedLine("inductive record has empty `types`")
    if ntypes == 1:
        t0 = types[0]
        first_name = builder.get_name(t0.get_uint("name"))
        t0_all = t0.get_uint_list("all")
        if len(t0_all) != 1:
            raise MalformedLine(
                "inductive record `types` does not match its `all` block"
            )
        if not builder.get_name(t0_all[0]).syntactic_eq(first_name):
            raise MalformedLine(
                "inductive %s is not in its record's `all` block"
                % first_name.str()
            )
        first_all = [first_name]
    else:
        first_all = [builder.get_name(i) for i in types[0].get_uint_list("all")]
        if len(first_all) != ntypes:
            raise MalformedLine(
                "inductive record `types` does not match its `all` block"
            )
        block_names = objects.name_dict()
        for n in first_all:
            if n in block_names:
                raise MalformedLine(
                    "duplicate type %s in inductive `all` block" % n.str()
                )
            block_names[n] = False
        for t in types:
            tname = builder.get_name(t.get_uint("name"))
            if tname not in block_names:
                raise MalformedLine(
                    "inductive %s is not in its record's `all` block"
                    % tname.str()
                )
            if block_names[tname]:
                raise MalformedLine(
                    "duplicate type %s in inductive `types`" % tname.str()
                )
            block_names[tname] = True
            if not _name_idxs_match(builder, t.get_uint_list("all"), first_all):
                raise MalformedLine(
                    "inductive record mixes multiple mutual blocks"
                )

    # The kernel generates each member's recursor itself, so its name
    # must be free before the block is added, whether or not the export
    # includes it — `check_inductive_types` (lean4 inductive.cpp)
    # checks both names up front. Without the `.rec` check an export
    # can park a foreign declaration at the recursor's name and present
    # its "real" recursor under some other name.
    first_num_nested = 0
    for t in types:
        name = builder.get_name(t.get_uint("name"))
        builder.check_name(name)
        builder.check_name(name.child("rec"))
        if name.syntactic_eq(first_all[0]):
            first_num_nested = t.get_uint("numNested")
    if first_num_nested > 0:
        for k in range(1, first_num_nested + 1):
            builder.check_name(first_all[0].child("rec_%d" % k))

    for t in types:
        if t.get_bool("isReflexive"):
            name = builder.get_name(t.get_uint("name"))
            for rec in rec_records:
                if rec.get_bool("k"):
                    raise ReflexiveKError(
                        name, builder.get_name(rec.get_uint("name")),
                    )

    allowed_by_ind = objects.name_dict()
    ctors_by_ind = objects.name_dict()
    recs_by_ind = objects.name_dict()
    for t in types:
        name = builder.get_name(t.get_uint("name"))
        allowed = objects.name_dict()
        for ci in t.get_uint_list("ctors"):
            allowed[builder.get_name(ci)] = True
        allowed_by_ind[name] = allowed
        ctors_by_ind[name] = []
        recs_by_ind[name] = []

    for ctor in ctor_records:
        induct_name = builder.get_name(ctor.get_uint("induct"))
        allowed = allowed_by_ind.get(induct_name, None)
        ctor_name = builder.get_name(ctor.get_uint("name"))
        in_block = allowed is not None and ctor_name in allowed
        decl = _register_constructor(
            builder, ctor, block if in_block else NO_GROUP,
        )
        if in_block:
            ctors_by_ind[induct_name].append(decl)

    for rec in rec_records:
        rec_all = rec.get_uint_list("all")
        rec_in_block = _name_idxs_match(builder, rec_all, first_all)
        decl = _register_recursor(
            builder, rec, block if rec_in_block else NO_GROUP,
        )
        if rec_in_block:
            for ind_nidx in rec_all:
                bucket = recs_by_ind.get(builder.get_name(ind_nidx), None)
                if bucket is not None:
                    bucket.append(decl)

    for t in types:
        name = builder.get_name(t.get_uint("name"))
        ctor_names = [builder.get_name(i) for i in t.get_uint_list("ctors")]
        ind_type_id = builder.ref_live_dag_id(t.get_uint("type"))
        inductive = name.inductive(
            levels=_names_from_idxs(builder, t.get_opt_uint_list("levelParams")),
            type=None,
            all=first_all if ntypes == 1 else list(first_all),
            constructors=ctors_by_ind[name],
            recursors=recs_by_ind[name],
            num_nested=t.get_uint("numNested"),
            num_params=t.get_uint("numParams"),
            num_indices=t.get_uint("numIndices"),
            is_reflexive=t.get_bool("isReflexive"),
            is_recursive=t.get_bool("isRec"),
            ctor_names=ctor_names,
            is_unsafe=t.get_bool("isUnsafe"),
            type_id=ind_type_id,
        )
        builder.register_declaration(inductive, group=block)


def _names_from_idxs(builder, idxs):
    """Convert a list of name indices into a fixed-size `list[Name]`."""
    if idxs is None or len(idxs) == 0:
        return _decls._EMPTY_LEVEL_NAMES
    return _decls._freeze_level_names([builder.get_name(i) for i in idxs])


def _register_constructor(builder, ctor, block):
    ctor_type_id = builder.ref_live_dag_id(ctor.get_uint("type"))
    decl = builder.get_name(ctor.get_uint("name")).constructor(
        levels=_names_from_idxs(builder, ctor.get_opt_uint_list("levelParams")),
        type=None,
        num_params=ctor.get_uint("numParams"),
        num_fields=ctor.get_uint("numFields"),
        cidx=ctor.get_uint("cidx"),
        is_unsafe=ctor.get_bool("isUnsafe"),
        induct=builder.get_name(ctor.get_uint("induct")),
        type_id=ctor_type_id,
    )
    return builder.register_declaration(decl, group=block)


def _register_recursor(builder, rec, block=NO_GROUP):
    rec_type_id = builder.ref_live_dag_id(rec.get_uint("type"))
    rules = []
    for rule_val in rec.get_list("rules"):
        rule = rule_val.as_obj()
        rules.append(
            objects.RecRule(
                ctor_name=builder.get_name(rule.get_uint("ctor")),
                num_fields=rule.get_uint("nfields"),
                rhs=None,
                rhs_id=builder.ref_live_dag_id(rule.get_uint("rhs")),
            )
        )
    decl = builder.get_name(rec.get_uint("name")).recursor(
        levels=_names_from_idxs(builder, rec.get_opt_uint_list("levelParams")),
        type=None,
        all=[builder.get_name(i) for i in rec.get_uint_list("all")],
        rules=rules,
        k=rec.get_bool("k"),
        num_params=rec.get_uint("numParams"),
        num_indices=rec.get_uint("numIndices"),
        num_motives=rec.get_uint("numMotives"),
        num_minors=rec.get_uint("numMinors"),
        is_unsafe=rec.get_bool("isUnsafe"),
        type_id=rec_type_id,
    )
    return builder.register_declaration(decl, group=block)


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
