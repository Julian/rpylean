"""
Emit a `lean4export`-format NDJSON stream from rpylean's declarations.

The format is documented at
https://github.com/leanprover/lean4export/blob/master/format_ndjson.md
(version 3.1.0). Each line is a self-contained JSON record; names,
levels, and expressions are emitted with integer IDs and referenced
by those IDs from later records. Anonymous Name has id 0 reserved;
Level.zero has id 0 reserved.

The traversal strategy follows lean4export's `Export.lean`:

* Walk each constant in two phases — first emit every transitive
  `Const` reference it uses (`dump_deps`), then emit the constant
  itself. This produces a dependency-ordered file.
* When the constant is part of an inductive mutual block, emit the
  whole `{"inductive": {types, ctors, recs}}` record in place, after
  dumping deps for every member's type plus every recursor rule's
  rhs. Constructors and recursors encountered later are short-circuited
  through their parent inductive.

Cross-validation use:

    rpylean ffi export Init >/tmp/init-ffi.ndjson
    rpylean check /tmp/init-ffi.ndjson

If both halves of rpylean (the FFI walker + the NDJSON parser) agree
on a declaration's shape, the second command type-checks the same
env and produces the same diagnostics as `rpylean ffi check Init`.
"""
from __future__ import print_function

from rpython.rlib.objectmodel import not_rpython, r_dict, specialize

from rpylean._rlib.rjson import (
    encode_bool as _json_bool,
    encode_str as json_string,
)
from rpylean._objects._exprs import _BINDER_INFO_NAMES
from rpylean.objects import (
    HINT_ABBREV,
    HINT_OPAQUE,
    SAFETY_PARTIAL,
    SAFETY_SAFE,
    SAFETY_UNSAFE,
    Name,
    NumName,
    StrName,
    App,
    BVar,
    Const,
    Constructor,
    Definition,
    ForAll,
    FunBase,
    Inductive,
    Lambda,
    Let,
    LevelIMax,
    LevelMax,
    LevelParam,
    LevelSucc,
    LevelZero,
    LitNat,
    LitStr,
    Opaque,
    Proj,
    Quotient,
    Recursor,
    Sort,
    Theorem,
    expr_id_dict,
    name_dict,
    syntactic_eq,
)
from rpylean import __version__ as _RPYLEAN_VERSION


EXPORT_VERSION = "3.1.0"


def _level_dict():
    """A content-keyed `r_dict` mapping `Level` -> int (level id)."""
    def _eq(a, b):
        return syntactic_eq(a, b)

    def _hash(level):
        return level.hash()

    return r_dict(_eq, _hash)


def _expr_dict():
    """A content-keyed `r_dict` mapping `Expr` -> int (expr id)."""
    def _eq(a, b):
        return syntactic_eq(a, b)

    def _hash(expr):
        return expr.hash()

    return r_dict(_eq, _hash)


_NAT_NAME = Name.simple("Nat")
_STRING_NAME = Name.simple("String")
_STRING_OF_LIST_NAME = _STRING_NAME.child("ofList")
_LIST_NAME = Name.simple("List")
_CHAR_NAME = Name.simple("Char")
_CHAR_OF_NAT_NAME = _CHAR_NAME.child("ofNat")


def _enqueue_dep(name, out, seen):
    if name not in seen:
        seen[name] = True
        out.append(name)


def collect_expr_deps(expr, out, seen, lit_flags=None):
    """Append every `Const` name (and `Proj.struct_name`, plus prelude
    literal dependencies when ``lit_flags`` is provided) reachable from
    ``expr`` into ``out``, using ``seen`` (a name-keyed dict) to dedup."""
    visited = expr_id_dict()
    stack = [expr]
    while stack:
        cur = stack.pop()
        if cur in visited:
            continue
        visited[cur] = True
        if isinstance(cur, Const):
            _enqueue_dep(cur.name, out, seen)
        elif isinstance(cur, App):
            stack.append(cur.arg)
            stack.append(cur.fn)
        elif isinstance(cur, FunBase):
            stack.append(cur.body)
            stack.append(cur.type)
        elif isinstance(cur, Let):
            stack.append(cur.body)
            stack.append(cur.value)
            stack.append(cur.type)
        elif isinstance(cur, Proj):
            _enqueue_dep(cur.struct_name, out, seen)
            stack.append(cur.struct_expr)
        elif lit_flags is not None:
            if isinstance(cur, LitNat):
                lit_flags[0] = True
                _enqueue_dep(_NAT_NAME, out, seen)
            elif isinstance(cur, LitStr):
                lit_flags[1] = True
                _enqueue_dep(_STRING_NAME, out, seen)
                _enqueue_dep(_STRING_OF_LIST_NAME, out, seen)
                _enqueue_dep(_LIST_NAME, out, seen)
                _enqueue_dep(_CHAR_NAME, out, seen)
                _enqueue_dep(_CHAR_OF_NAT_NAME, out, seen)


def _collect_consts_into(expr, out, seen):
    """Append every `Const` name (and `Proj.struct_name`) reachable from
    ``expr`` into ``out``, using ``seen`` (a name-keyed dict) to dedup."""
    collect_expr_deps(expr, out, seen, None)


def _meta_line(lean_version, lean_githash):
    # Keys in `meta` go in alphabetical order to match `lean4export`'s
    # output (which inherits Lean's `Json.compress` key sort): exporter,
    # format, lean.
    return (
        '{"meta":{"exporter":{"name":"rpylean","version":%s},'
        '"format":{"version":%s},'
        '"lean":{"githash":%s,"version":%s}}}\n'
        % (
            json_string(_RPYLEAN_VERSION),
            json_string(EXPORT_VERSION),
            json_string(lean_githash),
            json_string(lean_version),
        )
    )


#: The export format's spelling of each `SAFETY_*` value, by value.
_SAFETY_JSON = ["safe", "partial", "unsafe"]
assert _SAFETY_JSON[SAFETY_SAFE] == "safe"
assert _SAFETY_JSON[SAFETY_PARTIAL] == "partial"
assert _SAFETY_JSON[SAFETY_UNSAFE] == "unsafe"


class Exporter(object):
    """
    Two-pass export: callers feed every declaration via `register`,
    then call `dump_all` or `dump_named` to drive the topological emit.

    Index assignment for Name/Level/Expr is per-export, with content-keyed
    dedup for levels and expressions matching `lean4export`.
    """

    _attrs_ = [
        'stream',
        'decls', '_order', '_visited', '_names',
        '_next_name', '_next_level', '_next_expr',
        '_level_ids', '_expr_ids',
        '_induct_for_ctor', '_ctors_of', '_recs_of',
        '_indexed', '_lean_version', '_lean_githash',
    ]

    def __init__(self, stream):
        self.stream = stream
        self.decls = name_dict()                # name -> Declaration
        self._order = []                        # registration order of names
        self._visited = name_dict()             # name -> True (emitted)
        self._names = name_dict()
        self._names[Name.ANONYMOUS] = 0
        self._next_name = 1
        self._next_level = 1
        self._next_expr = 0
        self._level_ids = _level_dict()    # Level -> level_id
        self._expr_ids = _expr_dict()      # Expr -> expr_id
        self._induct_for_ctor = name_dict()     # ctor_name -> induct_name
        self._ctors_of = name_dict()            # induct_name -> [ctor_name]
        self._recs_of = name_dict()             # induct_name -> [rec_name]
        self._indexed = False
        self._lean_version = ""
        self._lean_githash = ""

    # ---- registration -------------------------------------------------

    def register(self, decl):
        """Add a declaration to the export pool.

        Must be called for every constant before `dump_all` / `dump_named`."""
        if decl.name not in self.decls:
            self._order.append(decl.name)
        self.decls[decl.name] = decl

    @specialize.argtype(1)
    def register_all(self, decls):
        """Register every declaration in ``decls``."""
        for decl in decls:
            self.register(decl)

    def set_lean_meta(self, version, githash):
        """Record the Lean toolchain's version + git hash, to be
        included on the `"lean"` field of the meta line."""
        self._lean_version = version
        self._lean_githash = githash

    def emit_meta(self):
        self.stream.write(_meta_line(self._lean_version, self._lean_githash))

    def export(self, names=None):
        """Emit the metadata line followed by the named declarations
        (or all registered declarations when ``names`` is ``None``)."""
        self.emit_meta()
        if names is not None:
            self.dump_named(names)
        else:
            self.dump_all()

    def _begin_decl(self, decl):
        self._visited[decl.name] = True
        self.dump_deps(decl.type)

    def _next_expr_id(self):
        eid = self._next_expr
        self._next_expr += 1
        return eid

    def _next_level_id(self):
        lid = self._next_level
        self._next_level += 1
        return lid

    def dump_all(self):
        """Emit every registered declaration in dependency order.

        Skips two kinds of roots, matching `lean4export`'s defaults:

        * Internal names (`Name.is_internal`: any component starts
          with `_`) aren't used as roots, though they still appear
          when reachable from a non-internal root.
        * Unsafe-flagged declarations are skipped entirely;
          `lean4export` only includes them with `--export-unsafe`.
        """
        self._index_inductive_members()
        for name in self._order:
            decl = self.decls[name]
            if name.is_internal:
                continue
            if decl.is_unsafe():
                continue
            self.dump_constant(decl)

    def dump_named(self, names):
        """Emit only the named declarations (and their transitive deps)."""
        self._index_inductive_members()
        for name in names:
            d = self.decls.get(name, None)
            if d is not None:
                self.dump_constant(d)

    def _index_inductive_members(self):
        if self._indexed:
            return
        self._indexed = True
        for name in self._order:
            kind = self.decls[name].kind
            if isinstance(kind, Inductive):
                self._ctors_of[name] = list(kind.ctor_names)
                for cname in kind.ctor_names:
                    self._induct_for_ctor[cname] = name
            elif isinstance(kind, Recursor):
                for induct_name in kind.all:
                    if induct_name not in self.decls:
                        continue
                    bucket = self._recs_of.get(induct_name, None)
                    if bucket is None:
                        bucket = []
                        self._recs_of[induct_name] = bucket
                    bucket.append(name)
                    break

    # ---- dump_constant: dispatch + dep walk ----------------------------

    def dump_constant(self, decl):
        if decl.name in self._visited:
            return
        kind = decl.kind
        if isinstance(kind, Definition):
            self._begin_decl(decl)
            self.dump_deps(kind.value)
            self._emit_def(decl, kind.value, kind.hint)
        elif isinstance(kind, Theorem):
            value = kind.value
            assert value is not None
            self._begin_decl(decl)
            self.dump_deps(value)
            self._emit_thm(decl, value)
        elif isinstance(kind, Opaque):
            value = kind.value
            assert value is not None
            self._begin_decl(decl)
            self.dump_deps(value)
            self._emit_opaque(decl, value)
        elif isinstance(kind, Quotient):
            self._begin_decl(decl)
            self._emit_quot(decl, kind.kind_str())
        elif isinstance(kind, Inductive):
            self._dump_inductive(decl, kind)
        elif isinstance(kind, Constructor):
            induct_name = self._induct_for_ctor.get(decl.name, None)
            if induct_name is not None and induct_name in self.decls:
                self.dump_constant(self.decls[induct_name])
                return
            self._begin_decl(decl)
            self._emit_axiom(decl)
        elif isinstance(kind, Recursor):
            for ind in kind.all:
                if ind in self.decls:
                    self.dump_constant(self.decls[ind])
        else:
            self._begin_decl(decl)
            self._emit_axiom(decl)

    def _dump_inductive(self, decl, kind):
        for n in kind.all:
            self._visited[n] = True
        ctor_pairs = []   # [(induct_name, ctor_decl)]
        rec_decls = []
        for n in kind.all:
            for cname in self._ctors_of.get(n, []):
                if cname in self._visited:
                    continue
                cd = self.decls.get(cname, None)
                if cd is not None:
                    self._visited[cname] = True
                    ctor_pairs.append((n, cd))
            for rname in self._recs_of.get(n, []):
                if rname in self._visited:
                    continue
                rd = self.decls.get(rname, None)
                if rd is not None:
                    self._visited[rname] = True
                    rec_decls.append(rd)
        for n in kind.all:
            d = self.decls.get(n, None)
            if d is not None:
                self.dump_deps(d.type)
        for (_n, cd) in ctor_pairs:
            self.dump_deps(cd.type)
        for rd in rec_decls:
            self.dump_deps(rd.type)
            rkind = rd.kind
            assert isinstance(rkind, Recursor)
            for rule in rkind.rules:
                self.dump_deps(rule.rhs)
        self._emit_inductive_block(decl, ctor_pairs, rec_decls)

    def dump_deps(self, expr):
        names = []
        seen = name_dict()
        _collect_consts_into(expr, names, seen)
        for n in names:
            d = self.decls.get(n, None)
            if d is not None:
                self.dump_constant(d)

    # ---- primitives ---------------------------------------------------

    def name_id(self, name):
        assert isinstance(name, Name)
        if name in self._names:
            return self._names[name]
        parent_id = self.name_id(name.parent)
        nid = self._next_name
        self._next_name += 1
        self._names[name] = nid
        if isinstance(name, NumName):
            payload = '{"i":%s,"pre":%d}' % (name.idx_str(), parent_id)
            self.stream.write('{"in":%d,"num":%s}\n' % (nid, payload))
        else:
            assert isinstance(name, StrName)
            payload = '{"pre":%d,"str":%s}' % (
                parent_id, json_string(name.suffix),
            )
            self.stream.write('{"in":%d,"str":%s}\n' % (nid, payload))
        return nid

    def level_id(self, level):
        if isinstance(level, LevelZero):
            return 0
        cached = self._level_ids.get(level, -1)
        if cached != -1:
            return cached
        if isinstance(level, LevelSucc):
            parent = self.level_id(level.parent)
            lid = self._next_level_id()
            self.stream.write('{"il":%d,"succ":%d}\n' % (lid, parent))
        elif isinstance(level, LevelMax):
            l = self.level_id(level.lhs)
            r = self.level_id(level.rhs)
            lid = self._next_level_id()
            self.stream.write('{"il":%d,"max":[%d,%d]}\n' % (lid, l, r))
        elif isinstance(level, LevelIMax):
            l = self.level_id(level.lhs)
            r = self.level_id(level.rhs)
            lid = self._next_level_id()
            self.stream.write('{"il":%d,"imax":[%d,%d]}\n' % (lid, l, r))
        elif isinstance(level, LevelParam):
            nid = self.name_id(level.name)
            lid = self._next_level_id()
            self.stream.write('{"il":%d,"param":%d}\n' % (lid, nid))
        else:
            raise RuntimeError("emit_level: unsupported level")
        self._level_ids[level] = lid
        return lid

    def expr_id(self, root):
        cached = self._expr_ids.get(root, -1)
        if cached != -1:
            return cached
        stack_expr = [root]
        stack_state = [0]
        while stack_expr:
            expr = stack_expr.pop()
            state = stack_state.pop()
            if self._expr_ids.get(expr, -1) != -1:
                continue
            if state == 0:
                if isinstance(expr, App):
                    stack_expr.append(expr)
                    stack_state.append(1)
                    if self._expr_ids.get(expr.arg, -1) == -1:
                        stack_expr.append(expr.arg)
                        stack_state.append(0)
                    if self._expr_ids.get(expr.fn, -1) == -1:
                        stack_expr.append(expr.fn)
                        stack_state.append(0)
                elif isinstance(expr, Const):
                    nid = self.name_id(expr.name)
                    level_ids = [self.level_id(l) for l in expr.levels]
                    eid = self._next_expr_id()
                    us = "[" + ",".join([str(l) for l in level_ids]) + "]"
                    self.stream.write(
                        '{"const":{"name":%d,"us":%s},"ie":%d}\n'
                        % (nid, us, eid),
                    )
                    self._expr_ids[expr] = eid
                elif isinstance(expr, BVar):
                    eid = self._next_expr_id()
                    self.stream.write('{"bvar":%d,"ie":%d}\n' % (expr.id, eid))
                    self._expr_ids[expr] = eid
                elif isinstance(expr, FunBase):
                    self.name_id(expr.name)
                    stack_expr.append(expr)
                    stack_state.append(1)
                    if self._expr_ids.get(expr.body, -1) == -1:
                        stack_expr.append(expr.body)
                        stack_state.append(0)
                    if self._expr_ids.get(expr.type, -1) == -1:
                        stack_expr.append(expr.type)
                        stack_state.append(0)
                elif isinstance(expr, Sort):
                    lid = self.level_id(expr.level)
                    eid = self._next_expr_id()
                    self.stream.write('{"ie":%d,"sort":%d}\n' % (eid, lid))
                    self._expr_ids[expr] = eid
                elif isinstance(expr, Let):
                    self.name_id(expr.name)
                    stack_expr.append(expr)
                    stack_state.append(1)
                    if self._expr_ids.get(expr.body, -1) == -1:
                        stack_expr.append(expr.body)
                        stack_state.append(0)
                    if self._expr_ids.get(expr.value, -1) == -1:
                        stack_expr.append(expr.value)
                        stack_state.append(0)
                    if self._expr_ids.get(expr.type, -1) == -1:
                        stack_expr.append(expr.type)
                        stack_state.append(0)
                elif isinstance(expr, Proj):
                    stack_expr.append(expr)
                    stack_state.append(1)
                    if self._expr_ids.get(expr.struct_expr, -1) == -1:
                        stack_expr.append(expr.struct_expr)
                        stack_state.append(0)
                elif isinstance(expr, LitNat):
                    eid = self._next_expr_id()
                    self.stream.write(
                        '{"ie":%d,"natVal":%s}\n'
                        % (eid, json_string(expr.val.str())),
                    )
                    self._expr_ids[expr] = eid
                elif isinstance(expr, LitStr):
                    eid = self._next_expr_id()
                    self.stream.write(
                        '{"ie":%d,"strVal":%s}\n'
                        % (eid, json_string(expr.val)),
                    )
                    self._expr_ids[expr] = eid
                else:
                    raise RuntimeError("emit_expr: unsupported expression")
            else:
                if isinstance(expr, App):
                    fn = self._expr_ids[expr.fn]
                    arg = self._expr_ids[expr.arg]
                    eid = self._next_expr_id()
                    self.stream.write(
                        '{"app":{"arg":%d,"fn":%d},"ie":%d}\n' % (arg, fn, eid),
                    )
                elif isinstance(expr, FunBase):
                    bnid = self.name_id(expr.name)
                    tid = self._expr_ids[expr.type]
                    bid = self._expr_ids[expr.body]
                    eid = self._next_expr_id()
                    bi = _BINDER_INFO_NAMES[expr.binder_style()]
                    if isinstance(expr, Lambda):
                        self.stream.write(
                            '{"ie":%d,"lam":{"binderInfo":"%s","body":%d,'
                            '"name":%d,"type":%d}}\n'
                            % (eid, bi, bid, bnid, tid),
                        )
                    else:
                        assert isinstance(expr, ForAll)
                        self.stream.write(
                            '{"forallE":{"binderInfo":"%s","body":%d,'
                            '"name":%d,"type":%d},"ie":%d}\n'
                            % (bi, bid, bnid, tid, eid),
                        )
                elif isinstance(expr, Let):
                    nid = self.name_id(expr.name)
                    tid = self._expr_ids[expr.type]
                    vid = self._expr_ids[expr.value]
                    bid = self._expr_ids[expr.body]
                    eid = self._next_expr_id()
                    self.stream.write(
                        '{"ie":%d,"letE":{"body":%d,"name":%d,"nondep":false,'
                        '"type":%d,"value":%d}}\n' % (eid, bid, nid, tid, vid),
                    )
                elif isinstance(expr, Proj):
                    sid = self._expr_ids[expr.struct_expr]
                    tid = self.name_id(expr.struct_name)
                    eid = self._next_expr_id()
                    self.stream.write(
                        '{"ie":%d,"proj":{"idx":%d,"struct":%d,'
                        '"typeName":%d}}\n'
                        % (eid, expr.field_index, sid, tid),
                    )
                else:
                    raise RuntimeError("emit_expr: unsupported expression")
                self._expr_ids[expr] = eid
        return self._expr_ids[root]

    # ---- declaration emit ---------------------------------------------

    def _level_param_ids(self, names):
        out = [self.name_id(n) for n in names]
        for n in names:
            self.level_id(n.as_level_param())
        return out

    def _ids_list(self, ids):
        return "[" + ",".join([str(i) for i in ids]) + "]"

    def _decl_header(self, decl):
        nid = self.name_id(decl.name)
        levels_json = self._ids_list(self._level_param_ids(decl.levels))
        tid = self.expr_id(decl.type)
        return nid, levels_json, tid

    def _emit_axiom(self, decl):
        nid, levels_json, tid = self._decl_header(decl)
        self.stream.write(
            '{"axiom":{"isUnsafe":%s,"levelParams":%s,'
            '"name":%d,"type":%d}}\n'
            % (_json_bool(decl.is_unsafe()), levels_json, nid, tid),
        )

    def _emit_quot(self, decl, kind):
        nid, levels_json, tid = self._decl_header(decl)
        self.stream.write(
            '{"quot":{"kind":"%s","levelParams":%s,"name":%d,"type":%d}}\n'
            % (kind, levels_json, nid, tid),
        )

    def _emit_def(self, decl, value, hint):
        nid, levels_json, tid = self._decl_header(decl)
        vid = self.expr_id(value)
        kind = decl.kind
        assert isinstance(kind, Definition)
        if kind.all is None:
            all_ids = [nid]
        else:
            all_ids = [self.name_id(each) for each in kind.all]
        self.stream.write(
            '{"def":{"all":%s,"hints":%s,"levelParams":%s,'
            '"name":%d,"safety":"%s","type":%d,"value":%d}}\n'
            % (self._ids_list(all_ids), self._hint_json(hint),
               levels_json, nid, _SAFETY_JSON[decl.safety], tid, vid),
        )

    def _emit_thm(self, decl, value):
        nid, levels_json, tid = self._decl_header(decl)
        vid = self.expr_id(value)
        self.stream.write(
            '{"thm":{"all":[%d],"levelParams":%s,"name":%d,'
            '"type":%d,"value":%d}}\n'
            % (nid, levels_json, nid, tid, vid),
        )

    def _emit_opaque(self, decl, value):
        nid, levels_json, tid = self._decl_header(decl)
        vid = self.expr_id(value)
        self.stream.write(
            '{"opaque":{"all":[%d],"isUnsafe":%s,"levelParams":%s,'
            '"name":%d,"type":%d,"value":%d}}\n'
            % (nid, _json_bool(decl.is_unsafe()), levels_json, nid, tid, vid),
        )

    def _hint_json(self, hint):
        if hint == HINT_OPAQUE:
            return '"opaque"'
        if hint == HINT_ABBREV:
            return '"abbrev"'
        return '{"regular":%d}' % hint

    # ---- inductive blocks ---------------------------------------------

    def _emit_inductive_block(self, ind_decl, ctor_pairs, rec_decls):
        kind = ind_decl.kind
        assert isinstance(kind, Inductive)

        type_records = []
        for n in kind.all:
            d = self.decls.get(n, None)
            if d is not None:
                type_records.append(self._inductive_val_json(d))

        ctor_records = []
        for (induct_name, cd) in ctor_pairs:
            ctor_records.append(self._constructor_val_json(cd, induct_name))

        rec_records = []
        for rd in rec_decls:
            rec_records.append(self._recursor_val_json(rd))

        self.stream.write(
            '{"inductive":{"ctors":[%s],"recs":[%s],"types":[%s]}}\n'
            % (",".join(ctor_records), ",".join(rec_records),
               ",".join(type_records)),
        )

    def _ctor_names_for(self, ind_name):
        out = []
        for cn in self._ctors_of.get(ind_name, []):
            out.append(self.name_id(cn))
        return out

    def _inductive_val_json(self, decl):
        kind = decl.kind
        assert isinstance(kind, Inductive)
        nid, levels_json, tid = self._decl_header(decl)
        all_ids = self._ids_list([self.name_id(n) for n in kind.all])
        ctor_ids = self._ids_list(self._ctor_names_for(decl.name))
        return (
            '{"all":%s,"ctors":%s,"isRec":%s,"isReflexive":%s,'
            '"isUnsafe":%s,"levelParams":%s,"name":%d,'
            '"numIndices":%d,"numNested":%d,"numParams":%d,"type":%d}'
            % (all_ids, ctor_ids,
               _json_bool(kind.is_recursive),
               _json_bool(kind.is_reflexive),
               _json_bool(decl.is_unsafe()),
               levels_json, nid,
               kind.num_indices, kind.num_nested, kind.num_params, tid)
        )

    def _constructor_val_json(self, decl, induct_name):
        kind = decl.kind
        assert isinstance(kind, Constructor)
        nid, levels_json, tid = self._decl_header(decl)
        induct_id = self.name_id(induct_name)
        return (
            '{"cidx":%d,"induct":%d,"isUnsafe":%s,"levelParams":%s,'
            '"name":%d,"numFields":%d,"numParams":%d,"type":%d}'
            % (kind.cidx, induct_id, _json_bool(decl.is_unsafe()),
               levels_json, nid, kind.num_fields, kind.num_params, tid)
        )

    def _recursor_val_json(self, decl):
        kind = decl.kind
        assert isinstance(kind, Recursor)
        nid, levels_json, tid = self._decl_header(decl)
        all_ids = self._ids_list([self.name_id(n) for n in kind.all])
        rule_parts = []
        for rule in kind.rules:
            ctor_id = self.name_id(rule.ctor_name)
            rhs_id = self.expr_id(rule.rhs)
            rule_parts.append(
                '{"ctor":%d,"nfields":%d,"rhs":%d}'
                % (ctor_id, rule.num_fields, rhs_id),
            )
        return (
            '{"all":%s,"isUnsafe":%s,"k":%s,"levelParams":%s,'
            '"name":%d,"numIndices":%d,"numMinors":%d,"numMotives":%d,'
            '"numParams":%d,"rules":[%s],"type":%d}'
            % (all_ids,
               _json_bool(decl.is_unsafe()),
               _json_bool(kind.k),
               levels_json, nid,
               kind.num_indices, kind.num_minors, kind.num_motives,
               kind.num_params, ",".join(rule_parts), tid)
        )


@not_rpython
def to_str(decls, names=None):
    """Serialize ``decls`` to a lean4export NDJSON string.

    Unlike `Environment.having`, this registers only the declarations
    explicitly present in ``decls`` (it does not auto-register constructors or
    recursors attached to an `Inductive`). Include those in ``decls``, or
    use `Environment.having(...).to_export_str()`.
    """
    from StringIO import StringIO

    buf = StringIO()
    exporter = Exporter(buf)
    exporter.register_all(decls)
    exporter.export(names)
    return buf.getvalue()
