"""
Mutual-inductive block and recursor validation and registration for the
general ``rjson.Cursor`` lean4export decoder.

All fields on every entry in ``types``, ``ctors``, and ``recs`` are validated
up front so a malformed record never partially registers declarations into
``builder.env``. Registration order matches `MutualInductive.compile`:
  - register each constructor
  - register each recursor
  - register each inductive itself
"""

from __future__ import absolute_import

from rpylean import objects
from rpylean._objects import _decls
from rpylean.exceptions import MalformedLine

_IND_TYPE_UINTS = ["name", "numIndices", "numNested", "numParams", "type"]
_IND_TYPE_FLAGS = [
    "isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim",
]
_IND_TYPE_BOOLS = ["isRec", "isUnsafe"] + _IND_TYPE_FLAGS
_IND_TYPE_LISTS = ["all", "ctors", "levelParams"]

_CTOR_UINTS = ["cidx", "induct", "name", "numFields", "numParams", "type"]
_CTOR_BOOLS = ["isUnsafe"]
_CTOR_LISTS = ["levelParams"]

_REC_UINTS = [
    "name", "numIndices", "numMinors", "numMotives", "numParams", "type",
]
_REC_BOOLS = ["isUnsafe", "k"]
_REC_LISTS = ["all", "levelParams"]

_REC_RULE_UINTS = ["ctor", "nfields", "rhs"]


def _check_nonempty(obj, what):
    if len(obj.fields) == 0:
        raise MalformedLine("empty %s" % what)


def _validate_fields(obj, what, uint_keys, bool_keys=None, list_keys=None):
    _check_nonempty(obj, what)
    if list_keys is not None:
        for k in list_keys:
            obj.get_opt_uint_list(k)
    if bool_keys is not None:
        for k in bool_keys:
            obj.get_bool(k)
    for k in uint_keys:
        obj.get_uint(k)


def _validate_recursor(r):
    _validate_fields(r, "recursor", _REC_UINTS, _REC_BOOLS, _REC_LISTS)
    for rule_val in r.get_list("rules"):
        _validate_fields(rule_val.as_obj(), "rec rule", _REC_RULE_UINTS)


def _level_names(builder, obj):
    """Convert ``obj["levelParams"]`` into a fixed-size ``list[Name]``."""
    idxs = obj.get_opt_uint_list("levelParams")
    if idxs is None or len(idxs) == 0:
        return _decls._EMPTY_LEVEL_NAMES
    return _decls._freeze_level_names([builder.get_name(i) for i in idxs])


def _name_idxs_match(builder, idxs, expected):
    if len(idxs) != len(expected):
        return False
    for i in range(len(idxs)):
        if not builder.get_name(idxs[i]).syntactic_eq(expected[i]):
            return False
    return True


def _validate_mutual_block(builder, types):
    """Validate that ``types`` forms a single consistent mutual block.

    Returns ``(first_all, type_names)``.
    """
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
        return first_all, first_all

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
    type_names = []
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
        type_names.append(tname)
    return first_all, type_names


def _check_inductive_names(builder, types, type_names, first_all):
    # The kernel generates each member's recursor itself, so its name
    # must be free before the block is added, whether or not the export
    # includes it — `check_inductive_types` (lean4 inductive.cpp)
    # checks both names up front. Without the `.rec` check an export
    # can park a foreign declaration at the recursor's name and present
    # its "real" recursor under some other name.
    first_num_nested = 0
    for i in range(len(types)):
        name = type_names[i]
        builder.check_name(name)
        builder.check_name(name.child("rec"))
        if name.syntactic_eq(first_all[0]):
            first_num_nested = types[i].get_uint("numNested")
    for k in range(1, first_num_nested + 1):
        builder.check_name(first_all[0].child("rec_%d" % k))


def parse_inductive(ind, builder):
    """Parse `{"inductive":{...}}`."""
    _check_nonempty(ind, "inductive")
    types = [v.as_obj() for v in ind.get_list("types")]
    ctors = [v.as_obj() for v in ind.get_list("ctors")]
    recs = [v.as_obj() for v in ind.get_list("recs")]
    for t in types:
        _validate_fields(
            t, "inductive type",
            _IND_TYPE_UINTS, _IND_TYPE_BOOLS, _IND_TYPE_LISTS,
        )
        if "isReflexive" in t.fields:
            raise MalformedLine(
                "inductive type uses removed field isReflexive"
            )
        for fk in _IND_TYPE_FLAGS:
            if fk not in t.fields:
                raise MalformedLine("inductive type missing %s" % fk)
    for c in ctors:
        _validate_fields(
            c, "constructor", _CTOR_UINTS, _CTOR_BOOLS, _CTOR_LISTS,
        )
    for r in recs:
        _validate_recursor(r)

    # Every member of the record shares one block: constructors and
    # recursors refer to the types, recursors to the constructors, and
    # the members of a mutual block to each other.
    block = len(builder.declarations)
    _register_inductive_block(builder, types, ctors, recs, block)


def parse_recursor(rec, builder):
    """Parse standalone `{"rec":{...}}`."""
    _validate_recursor(rec)
    _register_recursor(builder, rec, _decls.NO_GROUP)


def _register_inductive_block(
    builder, types, ctor_records, rec_records, block,
):
    first_all, type_names = _validate_mutual_block(builder, types)
    _check_inductive_names(builder, types, type_names, first_all)

    ntypes = len(types)
    allowed_by_ind = objects.name_dict()
    ctors_by_ind = objects.name_dict()
    recs_by_ind = objects.name_dict()
    ctor_names_by_type = []
    for i in range(ntypes):
        name = type_names[i]
        cnames = [builder.get_name(ci) for ci in types[i].get_uint_list("ctors")]
        ctor_names_by_type.append(cnames)
        allowed = objects.name_dict()
        for cn in cnames:
            allowed[cn] = True
        allowed_by_ind[name] = allowed
        ctors_by_ind[name] = []
        recs_by_ind[name] = []

    for ctor in ctor_records:
        induct_name = builder.get_name(ctor.get_uint("induct"))
        allowed = allowed_by_ind.get(induct_name, None)
        ctor_name = builder.get_name(ctor.get_uint("name"))
        in_block = allowed is not None and ctor_name in allowed
        decl = _register_constructor(
            builder, ctor, ctor_name, induct_name,
            block if in_block else _decls.NO_GROUP,
        )
        if in_block:
            ctors_by_ind[induct_name].append(decl)

    for rec in rec_records:
        rec_all = rec.get_uint_list("all")
        rec_in_block = _name_idxs_match(builder, rec_all, first_all)
        all_names = (
            list(first_all) if rec_in_block
            else [builder.get_name(i) for i in rec_all]
        )
        decl = _register_recursor(
            builder, rec, block if rec_in_block else _decls.NO_GROUP, all_names,
        )
        if rec_in_block:
            for ind_name in first_all:
                recs_by_ind[ind_name].append(decl)

    for i in range(ntypes):
        t = types[i]
        name = type_names[i]
        ind_type_id = builder.ref_live_dag_id(t.get_uint("type"))
        inductive = name.inductive(
            levels=_level_names(builder, t),
            type=None,
            all=first_all if ntypes == 1 else list(first_all),
            constructors=ctors_by_ind[name],
            recursors=recs_by_ind[name],
            num_nested=t.get_uint("numNested"),
            num_params=t.get_uint("numParams"),
            num_indices=t.get_uint("numIndices"),
            is_recursive=t.get_bool("isRec"),
            ctor_names=ctor_names_by_type[i],
            is_unsafe=t.get_bool("isUnsafe"),
            type_id=ind_type_id,
            is_impredicative=t.get_bool("isImpredicative"),
            is_k=t.get_bool("isK"),
            has_projections=t.get_bool("hasProjections"),
            has_eta=t.get_bool("hasEta"),
            has_large_elim=t.get_bool("hasLargeElim"),
        )
        builder.register_declaration(inductive, group=block)


def _register_constructor(builder, ctor, ctor_name, induct_name, block):
    ctor_type_id = builder.ref_live_dag_id(ctor.get_uint("type"))
    decl = ctor_name.constructor(
        levels=_level_names(builder, ctor),
        type=None,
        num_params=ctor.get_uint("numParams"),
        num_fields=ctor.get_uint("numFields"),
        cidx=ctor.get_uint("cidx"),
        is_unsafe=ctor.get_bool("isUnsafe"),
        induct=induct_name,
        type_id=ctor_type_id,
    )
    return builder.register_declaration(decl, group=block)


def _register_recursor(builder, rec, block=_decls.NO_GROUP, all_names=None):
    rec_type_id = builder.ref_live_dag_id(rec.get_uint("type"))
    if all_names is None:
        all_names = [builder.get_name(i) for i in rec.get_uint_list("all")]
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
        levels=_level_names(builder, rec),
        type=None,
        all=all_names,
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
