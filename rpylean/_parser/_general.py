"""
General ``rjson.Cursor`` NDJSON record decoder for lean4export streams.
"""

from rpython.rlib.objectmodel import specialize
from rpython.rlib.rbigint import rbigint

from rpylean._objects import _dag, _decls, _exprs
from rpylean import objects
from rpylean._parser._refcount import _get_level
from rpylean._parser._swar import _parse_chunk_fast
from rpylean._rlib.rjson import Cursor, JSONError
from rpylean.exceptions import ExportVersionError, MalformedLine, ReflexiveKError
from rpylean._objects._decls import NO_GROUP


EXPORT_VERSION = "3.1.0"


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


def parse_cursor(cursor, builder):
    """
    Parse a single lean4export NDJSON record from ``cursor`` and apply it to
    ``builder`` via the appropriate ``register_*`` call.
    """
    start = cursor.pos
    res = _parse_chunk_fast(cursor.line, start, cursor.length, builder, True)
    if res >= 0:
        cursor.pos = res
        return
    cursor.pos = start
    parse_cursor_general(cursor, builder)


def parse_cursor_general(cursor, builder):
    """General NDJSON line parser (whitespace/key-order agnostic)."""
    try:
        _parse_cursor_general(cursor, builder)
    except JSONError as err:
        raise MalformedLine(err.message)


def _parse_cursor_general(cursor, builder):
    cursor.expect('{')
    first_key = cursor.read_key()

    if first_key == "in":
        _parse_name(cursor, builder)
    elif first_key == "il":
        _parse_universe(cursor, builder)
    elif first_key == "ie":
        _parse_expr_ie_first(cursor, builder)
    elif (first_key == "axiom" or first_key == "def" or first_key == "opaque"
            or first_key == "thm" or first_key == "quot"):
        _parse_simple_decl(cursor, builder, first_key)
    elif first_key == "inductive":
        _parse_inductive(cursor, builder)
    elif first_key == "rec":
        type_data = _parse_recursor_record(cursor)
        cursor.expect('}')
        _register_recursor(builder, type_data, NO_GROUP)
    else:
        # An expression where the discriminator (app, bvar, const, ...)
        # came before "ie" in this line.
        _parse_expr_disc_first(cursor, builder, first_key)


# ---- Names ---------------------------------------------------------------

def _parse_name(cursor, builder):
    """Parse `{"in":N,"str":...}` or `{"in":N,"num":...}` after `"in":`."""
    nidx = cursor.read_int()
    cursor.expect(',')
    second_key = cursor.read_key()
    if second_key == "str":
        parent_nidx, part = _parse_name_str_inner(cursor)
        cursor.expect('}')
        parent = builder.get_name(parent_nidx)
        builder.register_name(nidx, parent.child(part))
    elif second_key == "num":
        parent_nidx, id_small, id_big = _parse_name_num_inner(cursor)
        cursor.expect('}')
        parent = builder.get_name(parent_nidx)
        if id_big is None:
            builder.register_name(nidx, parent.num_child_int(id_small))
        else:
            builder.register_name(nidx, parent.num_child(id_big))
    else:
        raise MalformedLine("unknown name discriminator: %s" % second_key)


def _parse_name_str_inner(cursor):
    cursor.expect('{')
    parent_nidx = 0
    part = ""
    while True:
        key = cursor.read_key()
        if key == "pre":
            parent_nidx = cursor.read_uint()
        elif key == "str":
            part = cursor.read_string()
        else:
            raise MalformedLine("unexpected key %s in name str" % key)
        if cursor.maybe('}'):
            return parent_nidx, part
        cursor.expect(',')


def _parse_name_num_inner(cursor):
    cursor.expect('{')
    parent_nidx = 0
    id_small = 0
    id_big = None
    while True:
        key = cursor.read_key()
        if key == "pre":
            parent_nidx = cursor.read_uint()
        elif key == "i":
            id_small, id_big = cursor.read_uint_or_bigint()
        else:
            raise MalformedLine("unexpected key %s in name num" % key)
        if cursor.maybe('}'):
            return parent_nidx, id_small, id_big
        cursor.expect(',')


# ---- Universes -----------------------------------------------------------

def _parse_universe(cursor, builder):
    """Parse `{"il":N,"<succ|max|imax|param>":...}` after `"il":`."""
    uidx = cursor.read_uint()
    cursor.expect(',')
    disc = cursor.read_key()
    if disc == "succ":
        parent = cursor.read_uint()
        cursor.expect('}')
        builder.register_level(uidx, _get_level(builder.levels, parent).succ())
    elif disc == "max" or disc == "imax":
        cursor.expect('[')
        lhs = cursor.read_uint()
        cursor.expect(',')
        rhs = cursor.read_uint()
        cursor.expect(']')
        cursor.expect('}')
        left = _get_level(builder.levels, lhs)
        right = _get_level(builder.levels, rhs)
        level = (
            objects.level_max(left, right)
            if disc == "max"
            else objects.level_imax(left, right)
        )
        builder.register_level(uidx, level)
    elif disc == "param":
        nidx = cursor.read_uint()
        cursor.expect('}')
        builder.register_level(
            uidx, builder.get_name(nidx).as_level_param(),
        )
    else:
        raise MalformedLine("unknown universe discriminator: %s" % disc)


# ---- Expressions ---------------------------------------------------------

def _parse_expr_ie_first(cursor, builder):
    """Parse expression lines whose first key is ``"ie"``."""
    eidx = cursor.read_uint()
    cursor.expect(',')
    disc = cursor.read_key()
    if builder.dag is not None:
        _parse_expr_to_dag(cursor, builder, disc, eidx, False)
        return
    expr = _read_expr_value(cursor, builder, disc)
    cursor.expect('}')
    builder.register_expr(eidx, expr)


def _parse_expr_disc_first(cursor, builder, disc):
    """Parse expression lines whose first key is the discriminator."""
    if builder.dag is not None:
        _parse_expr_to_dag(cursor, builder, disc, -1, True)
        return
    expr = _read_expr_value(cursor, builder, disc)
    cursor.expect(',')
    cursor.expect_key("ie")
    eidx = cursor.read_uint()
    cursor.expect('}')
    builder.register_expr(eidx, expr)


def _finish_dag_eidx(cursor, eidx, disc_first):
    if disc_first:
        cursor.expect(',')
        cursor.expect_key("ie")
        eidx = cursor.read_uint()
    cursor.expect('}')
    return eidx


def _parse_expr_to_dag(cursor, builder, disc, eidx, disc_first):
    """Slow-path JSON expression parser writing directly into `builder.dag`."""
    dag = builder.dag
    assert dag is not None
    if disc == "bvar":
        bidx = cursor.read_uint()
        if bidx >= _exprs._LOOSE_MASK:
            raise MalformedLine("bvar index out of range: %d" % bidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_bvar(dag.slot_for_ie(eidx), bidx, sbit)
        return
    if disc == "sort":
        lidx = cursor.read_uint()
        lvl = _get_level(builder.levels, lidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_sort(dag.slot_for_ie(eidx), lidx, lvl.has_param, sbit)
        return
    if disc == "app":
        cursor.expect('{')
        fn_eidx = 0
        arg_eidx = 0
        while True:
            key = cursor.read_key()
            if key == "fn":
                fn_eidx = cursor.read_int()
            elif key == "arg":
                arg_eidx = cursor.read_int()
            else:
                raise MalformedLine("unexpected key %s in app" % key)
            if cursor.maybe('}'):
                break
            cursor.expect(',')
        fn_nid = builder.ref_dag_id(fn_eidx)
        arg_nid = builder.ref_dag_id(arg_eidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_app(dag.slot_for_ie(eidx), fn_nid, arg_nid, sbit)
        return
    if disc == "const":
        cursor.expect('{')
        nidx = 0
        level_idxs = None
        while True:
            key = cursor.read_key()
            if key == "name":
                nidx = cursor.read_int()
            elif key == "us":
                level_idxs = cursor.read_int_array()
            else:
                raise MalformedLine("unexpected key %s in const" % key)
            if cursor.maybe('}'):
                break
            cursor.expect(',')
        builder.get_name(nidx)
        has_lp = False
        if level_idxs is not None:
            for li in level_idxs:
                if _get_level(builder.levels, li).has_param:
                    has_lp = True
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dst_nid = dag.slot_for_ie(eidx)
            if level_idxs is None or len(level_idxs) == 0:
                dag.set_const0(dst_nid, nidx, sbit)
            else:
                dag.set_const_many(dst_nid, nidx, level_idxs, has_lp, sbit)
        return
    if disc == "lam" or disc == "forallE":
        cursor.expect('{')
        binder_info = ""
        body_eidx = 0
        name_idx = 0
        type_eidx = 0
        while True:
            key = cursor.read_key()
            if key == "binderInfo":
                binder_info = cursor.read_string()
            elif key == "body":
                body_eidx = cursor.read_int()
            elif key == "name":
                name_idx = cursor.read_int()
            elif key == "type":
                type_eidx = cursor.read_int()
            else:
                raise MalformedLine("unexpected key %s in binder" % key)
            if cursor.maybe('}'):
                break
            cursor.expect(',')
        bcode = _binder_style_code(binder_info)
        builder.check_name_exists(name_idx)
        type_nid = builder.ref_dag_id(type_eidx)
        body_nid = builder.ref_dag_id(body_eidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            tag = _dag.DAG_LAM if disc == "lam" else _dag.DAG_FORALL
            dag.set_binder(
                dag.slot_for_ie(eidx), tag, bcode, name_idx,
                type_nid, body_nid, sbit,
            )
        return
    if disc == "letE":
        cursor.expect('{')
        body_eidx = 0
        name_idx = 0
        type_eidx = 0
        value_eidx = 0
        while True:
            key = cursor.read_key()
            if key == "body":
                body_eidx = cursor.read_int()
            elif key == "name":
                name_idx = cursor.read_int()
            elif key == "nondep":
                cursor.skip_value()
            elif key == "type":
                type_eidx = cursor.read_int()
            elif key == "value":
                value_eidx = cursor.read_int()
            else:
                raise MalformedLine("unexpected key %s in letE" % key)
            if cursor.maybe('}'):
                break
            cursor.expect(',')
        builder.check_name_exists(name_idx)
        type_nid = builder.ref_dag_id(type_eidx)
        val_nid = builder.ref_dag_id(value_eidx)
        body_nid = builder.ref_dag_id(body_eidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_let(
                dag.slot_for_ie(eidx), name_idx, type_nid, val_nid, body_nid,
                sbit,
            )
        return
    if disc == "natVal":
        raw = cursor.read_string()
        if not raw:
            raise MalformedLine("empty natVal")
        for i in range(len(raw)):
            c = raw[i]
            if c < '0' or c > '9':
                raise MalformedLine("invalid natVal: %s" % raw)
        lit = _exprs._mk_litnat(rbigint.fromstr(raw))
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_lit(dag.slot_for_ie(eidx), lit, sbit)
        return
    if disc == "strVal":
        lit = _exprs._mk_litstr(cursor.read_string())
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_lit(dag.slot_for_ie(eidx), lit, sbit)
        return
    if disc == "proj":
        cursor.expect('{')
        idx = 0
        struct_eidx = 0
        type_name_idx = 0
        while True:
            key = cursor.read_key()
            if key == "idx":
                idx = cursor.read_uint()
            elif key == "struct":
                struct_eidx = cursor.read_int()
            elif key == "typeName":
                type_name_idx = cursor.read_int()
            else:
                raise MalformedLine("unexpected key %s in proj" % key)
            if cursor.maybe('}'):
                break
            cursor.expect(',')
        builder.get_name(type_name_idx)
        struct_nid = builder.ref_dag_id(struct_eidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_proj(
                dag.slot_for_ie(eidx), type_name_idx, idx, struct_nid, sbit,
            )
        return
    if disc == "mdata":
        cursor.expect('{')
        expr_eidx = -1
        while True:
            key = cursor.read_key()
            if key == "expr":
                expr_eidx = cursor.read_int()
            elif key == "data":
                cursor.skip_value()
            else:
                raise MalformedLine("unexpected key %s in mdata" % key)
            if cursor.maybe('}'):
                break
            cursor.expect(',')
        if expr_eidx < 0:
            raise MalformedLine("mdata missing `expr`")
        src_nid = builder.ref_dag_id(expr_eidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.copy_node(dag.slot_for_ie(eidx), src_nid, sbit)
        return
    raise MalformedLine("unknown expr discriminator: %s" % disc)


def _read_expr_value(cursor, builder, disc):
    """Read the value of an expression's discriminator and return its
    fully-resolved ``Expr``. The cursor is positioned just after the
    ``:`` following the discriminator key."""
    if disc == "bvar":
        bidx = cursor.read_uint()
        if bidx >= _exprs._LOOSE_MASK:
            raise MalformedLine("bvar index out of range: %d" % bidx)
        return _exprs._mk_bvar(bidx)
    if disc == "sort":
        return _get_level(builder.levels, cursor.read_uint()).sort()
    if disc == "app":
        return _read_app(cursor, builder)
    if disc == "const":
        return _read_const(cursor, builder)
    if disc == "lam":
        return _read_binder_expr(cursor, builder, is_lam=True)
    if disc == "forallE":
        return _read_binder_expr(cursor, builder, is_lam=False)
    if disc == "letE":
        return _read_let(cursor, builder)
    if disc == "natVal":
        raw = cursor.read_string()
        if not raw:
            raise MalformedLine("empty natVal")
        for i in range(len(raw)):
            c = raw[i]
            if c < '0' or c > '9':
                raise MalformedLine("invalid natVal: %s" % raw)
        return _exprs._mk_litnat(rbigint.fromstr(raw))
    if disc == "strVal":
        return _exprs._mk_litstr(cursor.read_string())
    if disc == "proj":
        return _read_proj(cursor, builder)
    if disc == "mdata":
        return _read_mdata(cursor, builder)
    raise MalformedLine("unknown expr discriminator: %s" % disc)


def _read_app(cursor, builder):
    cursor.expect('{')
    fn_eidx = 0
    arg_eidx = 0
    while True:
        key = cursor.read_key()
        if key == "fn":
            fn_eidx = cursor.read_int()
        elif key == "arg":
            arg_eidx = cursor.read_int()
        else:
            raise MalformedLine("unexpected key %s in app" % key)
        if cursor.maybe('}'):
            return builder.ref_expr(fn_eidx).app(builder.ref_expr(arg_eidx))
        cursor.expect(',')


def _read_const(cursor, builder):
    cursor.expect('{')
    nidx = 0
    level_idxs = None
    while True:
        key = cursor.read_key()
        if key == "name":
            nidx = cursor.read_int()
        elif key == "us":
            level_idxs = cursor.read_int_array()
        else:
            raise MalformedLine("unexpected key %s in const" % key)
        if cursor.maybe('}'):
            if level_idxs is None or len(level_idxs) == 0:
                return builder.get_name(nidx).const_empty()
            n = len(level_idxs)
            lvls = [objects.LEVEL_ZERO] * n
            i = 0
            while i < n:
                lvls[i] = _get_level(builder.levels, level_idxs[i])
                i += 1
            return builder.get_name(nidx).const(lvls)
        cursor.expect(',')


def _read_binder_expr(cursor, builder, is_lam):
    cursor.expect('{')
    binder_info = ""
    body_eidx = 0
    name_idx = 0
    type_eidx = 0
    while True:
        key = cursor.read_key()
        if key == "binderInfo":
            binder_info = cursor.read_string()
        elif key == "body":
            body_eidx = cursor.read_int()
        elif key == "name":
            name_idx = cursor.read_int()
        elif key == "type":
            type_eidx = cursor.read_int()
        else:
            raise MalformedLine("unexpected key %s in binder" % key)
        if cursor.maybe('}'):
            bcode = _binder_style_code(binder_info)
            btype = builder.ref_expr(type_eidx)
            body = builder.ref_expr(body_eidx)
            bname = builder.get_name(name_idx)
            if is_lam:
                return _exprs._mk_lambda_flat(bname, bcode, btype, body)
            return _exprs._mk_forall_flat(bname, bcode, btype, body)
        cursor.expect(',')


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


def _read_let(cursor, builder):
    cursor.expect('{')
    body_eidx = 0
    name_idx = 0
    type_eidx = 0
    value_eidx = 0
    while True:
        key = cursor.read_key()
        if key == "body":
            body_eidx = cursor.read_int()
        elif key == "name":
            name_idx = cursor.read_int()
        elif key == "nondep":
            cursor.skip_value()
        elif key == "type":
            type_eidx = cursor.read_int()
        elif key == "value":
            value_eidx = cursor.read_int()
        else:
            raise MalformedLine("unexpected key %s in letE" % key)
        if cursor.maybe('}'):
            return builder.get_name(name_idx).let(
                type=builder.ref_expr(type_eidx),
                value=builder.ref_expr(value_eidx),
                body=builder.ref_expr(body_eidx),
            )
        cursor.expect(',')


def _read_proj(cursor, builder):
    cursor.expect('{')
    idx = 0
    struct_eidx = 0
    type_name_idx = 0
    while True:
        key = cursor.read_key()
        if key == "idx":
            idx = cursor.read_uint()
        elif key == "struct":
            struct_eidx = cursor.read_int()
        elif key == "typeName":
            type_name_idx = cursor.read_int()
        else:
            raise MalformedLine("unexpected key %s in proj" % key)
        if cursor.maybe('}'):
            return builder.get_name(type_name_idx).proj(
                idx, builder.ref_expr(struct_eidx),
            )
        cursor.expect(',')


def _read_mdata(cursor, builder):
    cursor.expect('{')
    expr_eidx = -1
    while True:
        key = cursor.read_key()
        if key == "expr":
            expr_eidx = cursor.read_int()
        elif key == "data":
            cursor.skip_value()
        else:
            raise MalformedLine("unexpected key %s in mdata" % key)
        if cursor.maybe('}'):
            if expr_eidx < 0:
                raise MalformedLine("mdata missing `expr`")
            return builder.ref_expr(expr_eidx)
        cursor.expect(',')



# ---- Declarations (axiom/def/opaque/thm/quot) ----------------------------

def _parse_simple_decl(cursor, builder, decl_kind):
    """Parse ``axiom``, ``quot``, ``thm``, ``opaque``, or ``def`` after its key."""
    cursor.expect('{')
    levels = None
    name_idx = 0
    type_eidx = 0
    value_eidx = 0
    is_unsafe = False
    quot_kind = -1
    hint = objects.HINT_OPAQUE
    safety = objects.SAFETY_SAFE
    all_idxs = None
    while True:
        key = cursor.read_key()
        if key == "levelParams":
            levels = cursor.read_int_array()
        elif key == "name":
            name_idx = cursor.read_int()
        elif key == "type":
            type_eidx = cursor.read_int()
        elif key == "value" and (
            decl_kind == "thm" or decl_kind == "opaque" or decl_kind == "def"
        ):
            value_eidx = cursor.read_int()
        elif key == "isUnsafe" and (
            decl_kind == "axiom" or decl_kind == "opaque"
        ):
            is_unsafe = cursor.read_bool()
        elif key == "kind" and decl_kind == "quot":
            raw_kind = cursor.read_string()
            try:
                quot_kind = objects.Quotient.kind_from_str(raw_kind)
            except ValueError:
                raise MalformedLine("unknown quotient kind: %s" % raw_kind)
        elif key == "all" and decl_kind == "def":
            all_idxs = cursor.read_int_array()
        elif key == "hints" and decl_kind == "def":
            hint = _parse_def_hint(cursor)
        elif key == "safety" and decl_kind == "def":
            safety = _parse_safety(cursor)
        else:
            cursor.skip_value()
        if cursor.maybe('}'):
            cursor.expect('}')
            names = builder.names
            level_names = _names_from_idxs(builder, levels)
            name = builder.get_name(name_idx)
            if decl_kind == "thm" and builder.dag is not None:
                decl = name.theorem(
                    levels=level_names,
                    type=None,
                    value=None,
                    value_id=builder.ref_dag_id(value_eidx),
                    type_id=builder.ref_live_dag_id(type_eidx),
                )
                builder.register_declaration(decl)
                return
            if decl_kind == "opaque" and builder.dag is not None:
                decl = name.opaque(
                    levels=level_names,
                    type=None,
                    value=None,
                    is_unsafe=is_unsafe,
                    value_id=builder.ref_dag_id(value_eidx),
                    type_id=builder.ref_live_dag_id(type_eidx),
                )
                builder.register_declaration(decl)
                return
            if builder.dag is not None and decl_kind == "def":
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
                builder.register_declaration(decl)
                return
            if decl_kind == "axiom" and builder.dag is not None:
                decl = name.axiom(
                    levels=level_names,
                    type=None,
                    is_unsafe=is_unsafe,
                    type_id=builder.ref_live_dag_id(type_eidx),
                )
                builder.register_declaration(decl)
                return
            if decl_kind == "quot":
                if quot_kind < 0:
                    raise MalformedLine("quot record missing `kind`")
                if builder.dag is not None:
                    tid = builder.ref_live_dag_id(type_eidx)
                    type_expr = builder.dag.materialize(tid)
                else:
                    tid = -1
                    type_expr = builder.ref_expr(type_eidx)
                builder.register_quotient(
                    name, type_expr, level_names, quot_kind, type_id=tid,
                )
                return
            type_expr = builder.ref_expr(type_eidx)
            if decl_kind == "axiom":
                decl = name.axiom(
                    levels=level_names, type=type_expr, is_unsafe=is_unsafe,
                )
            elif decl_kind == "thm":
                if builder.dag is not None:
                    decl = name.theorem(
                        levels=level_names,
                        type=type_expr,
                        value=None,
                        value_id=builder.ref_dag_id(value_eidx),
                    )
                else:
                    decl = name.theorem(
                        levels=level_names,
                        type=type_expr,
                        value=builder.ref_expr(value_eidx),
                    )
            elif decl_kind == "opaque":
                if builder.dag is not None:
                    decl = name.opaque(
                        levels=level_names,
                        type=type_expr,
                        value=None,
                        is_unsafe=is_unsafe,
                        value_id=builder.ref_dag_id(value_eidx),
                    )
                else:
                    decl = name.opaque(
                        levels=level_names,
                        type=type_expr,
                        value=builder.ref_expr(value_eidx),
                        is_unsafe=is_unsafe,
                    )
            else:
                all_names = None
                if all_idxs is not None and len(all_idxs) > 1:
                    all_names = [builder.get_name(i) for i in all_idxs]
                decl = name.definition(
                    levels=level_names,
                    type=type_expr,
                    value=builder.ref_expr(value_eidx),
                    hint=hint,
                    safety=safety,
                    all=all_names,
                )
            builder.register_declaration(decl)
            return
        cursor.expect(',')


def _parse_safety(cursor):
    """Parse a definition's ``"safety"`` field."""
    raw = cursor.read_string()
    if raw == "safe":
        return objects.SAFETY_SAFE
    if raw == "unsafe":
        return objects.SAFETY_UNSAFE
    if raw == "partial":
        return objects.SAFETY_PARTIAL
    raise MalformedLine("unknown definition safety: %s" % raw)


def _parse_def_hint(cursor):
    """Parse the polymorphic ``"hints"`` field — string or `{"regular":N}`."""
    cursor.skip_ws()
    if cursor.pos < cursor.length and cursor.line[cursor.pos] == '"':
        raw = cursor.read_string()
        if raw == "opaque":
            return objects.HINT_OPAQUE
        if raw == "abbrev":
            return objects.HINT_ABBREV
        raise MalformedLine("unknown def hint: %s" % raw)
    cursor.expect('{')
    cursor.expect_key("regular")
    n = cursor.read_uint()
    cursor.expect('}')
    return n


# ---- Inductives + recursors ---------------------------------------------
#
# Inductive lines carry nested arrays of constructor and recursor records,
# so we can't directly stream them into the builder while parsing. Instead
# we collect the records into lightweight value carriers, then apply them
# after the close brace in the order the existing compile flow used:
#   - reflexive sanity check
#   - register each constructor
#   - register each recursor
#   - register the inductive itself
# (For mutual inductives, all inductives are registered first, then all
# constructors, then all recursors — matching MutualInductive.compile.)


class _IndType(object):
    """Fields of one entry in an inductive line's ``types`` array."""

    _attrs_ = [
        'nidx', 'type_idx', 'is_reflexive', 'is_recursive', 'is_unsafe',
        'num_nested', 'num_params', 'num_indices',
        'name_idxs', 'ctor_nidxs', 'levels',
    ]

    def __init__(self):
        self.nidx = 0
        self.type_idx = 0
        self.is_reflexive = False
        self.is_recursive = False
        self.is_unsafe = False
        self.num_nested = 0
        self.num_params = 0
        self.num_indices = 0
        self.name_idxs = []
        self.ctor_nidxs = []
        self.levels = []


class _IndCtor(object):
    """Fields of one entry in an inductive line's ``ctors`` array."""

    _attrs_ = [
        'nidx', 'induct_nidx', 'type_idx', 'is_unsafe',
        'num_params', 'num_fields', 'cidx', 'levels',
    ]

    def __init__(self):
        self.nidx = 0
        self.induct_nidx = 0
        self.type_idx = 0
        self.is_unsafe = False
        self.num_params = 0
        self.num_fields = 0
        self.cidx = 0
        self.levels = []


class _IndRec(object):
    """Fields of one entry in an inductive line's ``recs`` array, or of a
    standalone ``rec`` line."""

    _attrs_ = [
        'nidx', 'type_idx', 'k', 'is_unsafe',
        'num_params', 'num_indices', 'num_motives', 'num_minors',
        'ind_name_idxs', 'rules', 'levels',
    ]

    def __init__(self):
        self.nidx = 0
        self.type_idx = 0
        self.k = False
        self.is_unsafe = False
        self.num_params = 0
        self.num_indices = 0
        self.num_motives = 0
        self.num_minors = 0
        self.ind_name_idxs = []
        self.rules = []
        self.levels = []


class _IndRule(object):
    """Fields of one entry in a recursor's ``rules`` array."""

    _attrs_ = ['ctor_nidx', 'num_fields', 'rhs_eidx']

    def __init__(self, ctor_nidx, num_fields, rhs_eidx):
        self.ctor_nidx = ctor_nidx
        self.num_fields = num_fields
        self.rhs_eidx = rhs_eidx


def _parse_inductive(cursor, builder):
    """Parse `{"inductive":{...}}` after `"inductive":`."""
    cursor.expect('{')
    types = []
    ctors = []
    recs = []
    while True:
        key = cursor.read_key()
        if key == "types":
            types = _read_array(cursor, _parse_inductive_type)
        elif key == "ctors":
            ctors = _read_array(cursor, _parse_constructor)
        elif key == "recs":
            recs = _read_array(cursor, _parse_recursor_record)
        else:
            cursor.skip_value()
        if cursor.maybe('}'):
            cursor.expect('}')
            break
        cursor.expect(',')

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
    names = builder.names
    ntypes = len(types)
    if ntypes == 0:
        raise MalformedLine("inductive record has empty `types`")
    if ntypes == 1:
        t0 = types[0]
        first_name = builder.get_name(t0.nidx)
        if len(t0.name_idxs) != 1:
            raise MalformedLine(
                "inductive record `types` does not match its `all` block"
            )
        if not builder.get_name(t0.name_idxs[0]).syntactic_eq(first_name):
            raise MalformedLine(
                "inductive %s is not in its record's `all` block"
                % first_name.str()
            )
        first_all = [first_name]
    else:
        first_all = [builder.get_name(i) for i in types[0].name_idxs]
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
        for type_data in types:
            tname = builder.get_name(type_data.nidx)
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
            if not _name_idxs_match(builder, type_data.name_idxs, first_all):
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
    for type_data in types:
        name = builder.get_name(type_data.nidx)
        builder.check_name(name)
        builder.check_name(name.child("rec"))
        if name.syntactic_eq(first_all[0]):
            first_num_nested = type_data.num_nested
    if first_num_nested > 0:
        for k in range(1, first_num_nested + 1):
            builder.check_name(first_all[0].child("rec_%d" % k))

    for type_data in types:
        if type_data.is_reflexive:
            name = builder.get_name(type_data.nidx)
            for rec in rec_records:
                if rec.k:
                    raise ReflexiveKError(name, builder.get_name(rec.nidx))

    allowed_by_ind = objects.name_dict()
    ctors_by_ind = objects.name_dict()
    recs_by_ind = objects.name_dict()
    for type_data in types:
        name = builder.get_name(type_data.nidx)
        allowed = objects.name_dict()
        for ci in type_data.ctor_nidxs:
            allowed[builder.get_name(ci)] = True
        allowed_by_ind[name] = allowed
        ctors_by_ind[name] = []
        recs_by_ind[name] = []

    for ctor in ctor_records:
        induct_name = builder.get_name(ctor.induct_nidx)
        allowed = allowed_by_ind.get(induct_name, None)
        ctor_name = builder.get_name(ctor.nidx)
        in_block = allowed is not None and ctor_name in allowed
        decl = _register_constructor(
            builder, ctor, block if in_block else NO_GROUP,
        )
        if in_block:
            ctors_by_ind[induct_name].append(decl)

    for rec in rec_records:
        rec_in_block = _name_idxs_match(builder, rec.ind_name_idxs, first_all)
        decl = _register_recursor(
            builder, rec, block if rec_in_block else NO_GROUP,
        )
        if rec_in_block:
            for ind_nidx in rec.ind_name_idxs:
                bucket = recs_by_ind.get(builder.get_name(ind_nidx), None)
                if bucket is not None:
                    bucket.append(decl)

    for type_data in types:
        name = builder.get_name(type_data.nidx)
        ctor_names = [builder.get_name(i) for i in type_data.ctor_nidxs]
        if builder.dag is not None:
            ind_type = None
            ind_type_id = builder.ref_live_dag_id(type_data.type_idx)
        else:
            ind_type = builder.ref_expr(type_data.type_idx)
            ind_type_id = -1
        inductive = name.inductive(
            levels=_names_from_idxs(builder, type_data.levels),
            type=ind_type,
            all=first_all if ntypes == 1 else list(first_all),
            constructors=ctors_by_ind[name],
            recursors=recs_by_ind[name],
            num_nested=type_data.num_nested,
            num_params=type_data.num_params,
            num_indices=type_data.num_indices,
            is_reflexive=type_data.is_reflexive,
            is_recursive=type_data.is_recursive,
            ctor_names=ctor_names,
            is_unsafe=type_data.is_unsafe,
            type_id=ind_type_id,
        )
        builder.register_declaration(inductive, group=block)


def _names_from_idxs(builder, idxs):
    """Convert a list of name indices into a fixed-size `list[Name]`."""
    if idxs is None or len(idxs) == 0:
        return _decls._EMPTY_LEVEL_NAMES
    n = len(idxs)
    out = [objects.Name.ANONYMOUS] * n
    i = 0
    while i < n:
        out[i] = builder.get_name(idxs[i])
        i += 1
    return out


def _register_constructor(builder, ctor, block):
    if builder.dag is not None:
        ctor_type = None
        ctor_type_id = builder.ref_live_dag_id(ctor.type_idx)
    else:
        ctor_type = builder.ref_expr(ctor.type_idx)
        ctor_type_id = -1
    decl = builder.get_name(ctor.nidx).constructor(
        levels=_names_from_idxs(builder, ctor.levels),
        type=ctor_type,
        num_params=ctor.num_params,
        num_fields=ctor.num_fields,
        cidx=ctor.cidx,
        is_unsafe=ctor.is_unsafe,
        induct=builder.get_name(ctor.induct_nidx),
        type_id=ctor_type_id,
    )
    builder.register_declaration(decl, group=block)
    return decl


def _register_recursor(builder, rec, block=NO_GROUP):
    if builder.dag is not None:
        rec_type = None
        rec_type_id = builder.ref_live_dag_id(rec.type_idx)
        rules = [
            objects.RecRule(
                ctor_name=builder.get_name(r.ctor_nidx),
                num_fields=r.num_fields,
                rhs=None,
                rhs_id=builder.ref_live_dag_id(r.rhs_eidx),
            ) for r in rec.rules
        ]
    else:
        rec_type = builder.ref_expr(rec.type_idx)
        rec_type_id = -1
        rules = [
            objects.RecRule(
                ctor_name=builder.get_name(r.ctor_nidx),
                num_fields=r.num_fields,
                rhs=builder.ref_expr(r.rhs_eidx),
            ) for r in rec.rules
        ]
    decl = builder.get_name(rec.nidx).recursor(
        levels=_names_from_idxs(builder, rec.levels),
        type=rec_type,
        all=[builder.get_name(i) for i in rec.ind_name_idxs],
        rules=rules,
        k=rec.k,
        num_params=rec.num_params,
        num_indices=rec.num_indices,
        num_motives=rec.num_motives,
        num_minors=rec.num_minors,
        is_unsafe=rec.is_unsafe,
        type_id=rec_type_id,
    )
    builder.register_declaration(decl, group=block)
    return decl


@specialize.arg(1)
def _read_array(cursor, parse_item):
    cursor.expect('[')
    result = []
    if cursor.maybe(']'):
        return result
    while True:
        result.append(parse_item(cursor))
        if cursor.maybe(']'):
            return result
        cursor.expect(',')


def _parse_inductive_type(cursor):
    cursor.expect('{')
    type_data = _IndType()
    while True:
        key = cursor.read_key()
        if key == "all":
            type_data.name_idxs = cursor.read_int_array()
        elif key == "ctors":
            type_data.ctor_nidxs = cursor.read_int_array()
        elif key == "isRec":
            type_data.is_recursive = cursor.read_bool()
        elif key == "isReflexive":
            type_data.is_reflexive = cursor.read_bool()
        elif key == "isUnsafe":
            type_data.is_unsafe = cursor.read_bool()
        elif key == "levelParams":
            type_data.levels = cursor.read_int_array()
        elif key == "name":
            type_data.nidx = cursor.read_uint()
        elif key == "numIndices":
            type_data.num_indices = cursor.read_uint()
        elif key == "numNested":
            type_data.num_nested = cursor.read_uint()
        elif key == "numParams":
            type_data.num_params = cursor.read_uint()
        elif key == "type":
            type_data.type_idx = cursor.read_uint()
        else:
            cursor.skip_value()
        if cursor.maybe('}'):
            return type_data
        cursor.expect(',')


def _parse_constructor(cursor):
    cursor.expect('{')
    ctor = _IndCtor()
    while True:
        key = cursor.read_key()
        if key == "cidx":
            ctor.cidx = cursor.read_uint()
        elif key == "induct":
            ctor.induct_nidx = cursor.read_uint()
        elif key == "isUnsafe":
            ctor.is_unsafe = cursor.read_bool()
        elif key == "levelParams":
            ctor.levels = cursor.read_int_array()
        elif key == "name":
            ctor.nidx = cursor.read_uint()
        elif key == "numFields":
            ctor.num_fields = cursor.read_uint()
        elif key == "numParams":
            ctor.num_params = cursor.read_uint()
        elif key == "type":
            ctor.type_idx = cursor.read_uint()
        else:
            cursor.skip_value()
        if cursor.maybe('}'):
            return ctor
        cursor.expect(',')


def _parse_recursor_record(cursor):
    """Parse one recursor record. Used both inside an inductive's ``recs``
    array and as the body of a top-level ``rec`` line."""
    cursor.expect('{')
    rec = _IndRec()
    while True:
        key = cursor.read_key()
        if key == "all":
            rec.ind_name_idxs = cursor.read_int_array()
        elif key == "isUnsafe":
            rec.is_unsafe = cursor.read_bool()
        elif key == "k":
            rec.k = cursor.read_bool()
        elif key == "levelParams":
            rec.levels = cursor.read_int_array()
        elif key == "name":
            rec.nidx = cursor.read_uint()
        elif key == "numIndices":
            rec.num_indices = cursor.read_uint()
        elif key == "numMinors":
            rec.num_minors = cursor.read_uint()
        elif key == "numMotives":
            rec.num_motives = cursor.read_uint()
        elif key == "numParams":
            rec.num_params = cursor.read_uint()
        elif key == "rules":
            rec.rules = _read_array(cursor, _parse_rec_rule)
        elif key == "type":
            rec.type_idx = cursor.read_uint()
        else:
            cursor.skip_value()
        if cursor.maybe('}'):
            return rec
        cursor.expect(',')


def _parse_rec_rule(cursor):
    cursor.expect('{')
    ctor = 0
    nfields = 0
    rhs = 0
    while True:
        key = cursor.read_key()
        if key == "ctor":
            ctor = cursor.read_uint()
        elif key == "nfields":
            nfields = cursor.read_uint()
        elif key == "rhs":
            rhs = cursor.read_uint()
        else:
            cursor.skip_value()
        if cursor.maybe('}'):
            return _IndRule(ctor, nfields, rhs)
        cursor.expect(',')


# ---- Metadata header -----------------------------------------------------

def _parse_metadata_version(line):
    """Read the ``version`` from the export's metadata line. Returns ``""``
    if no version is present."""
    try:
        cursor = Cursor(line)
        cursor.expect('{')
        version = ""
        if cursor.maybe('}'):
            return version
        while True:
            key = cursor.read_key()
            if key == "meta":
                version = _parse_meta_inner(cursor)
            else:
                cursor.skip_value()
            if cursor.maybe('}'):
                return version
            cursor.expect(',')
    except JSONError as err:
        raise MalformedLine(err.message)


def _parse_meta_inner(cursor):
    cursor.expect('{')
    has_format = False
    format_version = ""
    exporter_version = ""
    if cursor.maybe('}'):
        return ""
    while True:
        key = cursor.read_key()
        if key == "format":
            has_format = True
            format_version = _parse_format_inner(cursor)
        elif key == "exporter":
            cursor.skip_ws()
            if cursor.pos < cursor.length and cursor.line[cursor.pos] == '{':
                exporter_version = _parse_format_inner(cursor)
            else:
                cursor.skip_value()
        else:
            cursor.skip_value()
        if cursor.maybe('}'):
            return format_version if has_format else exporter_version
        cursor.expect(',')


def _parse_format_inner(cursor):
    cursor.expect('{')
    version = ""
    if cursor.maybe('}'):
        return version
    while True:
        key = cursor.read_key()
        if key == "version":
            version = cursor.read_string()
        else:
            cursor.skip_value()
        if cursor.maybe('}'):
            return version
        cursor.expect(',')
