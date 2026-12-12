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
from rpylean._objects._dag import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_FORALL,
    DAG_LAM,
    DAG_LET,
    DAG_LIT,
    DAG_PROJ,
    DAG_SORT,
    DAG_SUB_MASK,
    DAG_SUB_SHIFT,
    DAG_TAG_MASK,
    FlatDAG,
)
from rpylean._objects._exprs import _BINDER_INFO_NAMES
from rpylean._rlib.rraw import s32 as _s32
from rpylean.objects import (
    HINT_ABBREV,
    HINT_OPAQUE,
    SAFETY_PARTIAL,
    SAFETY_SAFE,
    SAFETY_UNSAFE,
    Name,
    NumName,
    StrName,
    Constructor,
    DeclKindVisitor,
    Definition,
    Inductive,
    LevelIMax,
    LevelMax,
    LevelParam,
    LevelSucc,
    LevelZero,
    LitNat,
    LitStr,
    Recursor,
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


def collect_dag_deps(dag, root_id, out, seen, lit_flags=None):
    """Append every `Const` name (and `Proj.struct_name`, plus prelude
    literal dependencies when ``lit_flags`` is provided) reachable from
    `FlatDAG` node ``root_id`` into ``out``, using ``seen`` to dedup."""
    if root_id < 0 or dag is None:
        return
    nodes = dag.nodes
    lpairs = dag.let_pairs
    ppairs = dag.proj_pairs
    visited = {}
    stack = [root_id]
    while stack:
        nid = stack.pop()
        if nid in visited:
            continue
        visited[nid] = True
        base = nid * 3
        tag = _s32(nodes[base]) & DAG_TAG_MASK
        if tag == DAG_CONST:
            _enqueue_dep(dag.get_name(_s32(nodes[base + 1])), out, seen)
        elif tag == DAG_APP or tag == DAG_LAM or tag == DAG_FORALL:
            stack.append(_s32(nodes[base + 2]))
            stack.append(_s32(nodes[base + 1]))
        elif tag == DAG_LET:
            pidx = _s32(nodes[base + 2])
            stack.append(_s32(lpairs[(pidx << 1) + 1]))
            stack.append(_s32(lpairs[pidx << 1]))
            stack.append(_s32(nodes[base + 1]))
        elif tag == DAG_PROJ:
            pidx = _s32(nodes[base + 2])
            _enqueue_dep(dag.get_name(_s32(ppairs[pidx << 1])), out, seen)
            stack.append(_s32(nodes[base + 1]))
        elif tag == DAG_LIT and lit_flags is not None:
            lit = dag.lits[_s32(nodes[base + 1])]
            if isinstance(lit, LitNat):
                lit_flags[0] = True
                _enqueue_dep(_NAT_NAME, out, seen)
            elif isinstance(lit, LitStr):
                lit_flags[1] = True
                _enqueue_dep(_STRING_NAME, out, seen)
                _enqueue_dep(_STRING_OF_LIST_NAME, out, seen)
                _enqueue_dep(_LIST_NAME, out, seen)
                _enqueue_dep(_CHAR_NAME, out, seen)
                _enqueue_dep(_CHAR_OF_NAT_NAME, out, seen)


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


class _DeclDumper(DeclKindVisitor):
    """Dispatch `Exporter.dump_constant` across all `DeclarationKind`s."""

    _attrs_ = ['exporter', 'decl']

    def __init__(self, exporter):
        self.exporter = exporter
        self.decl = None

    def visit_definition(self, kind):
        decl = self.decl
        exp = self.exporter
        exp._begin_decl(decl)
        vid = exp._resolve_id(kind.value_id, kind.value)
        exp.dump_deps(vid)
        exp._emit_def(decl, vid, kind.hint)

    def visit_theorem(self, kind):
        decl = self.decl
        exp = self.exporter
        exp._begin_decl(decl)
        vid = exp._resolve_id(kind.value_id, kind.value)
        exp.dump_deps(vid)
        exp._emit_thm(decl, vid)

    def visit_opaque(self, kind):
        decl = self.decl
        exp = self.exporter
        exp._begin_decl(decl)
        vid = exp._resolve_id(kind.value_id, kind.value)
        exp.dump_deps(vid)
        exp._emit_opaque(decl, vid)

    def visit_quotient(self, kind):
        decl = self.decl
        exp = self.exporter
        exp._begin_decl(decl)
        exp._emit_quot(decl, kind.kind_str())

    def visit_inductive(self, kind):
        self.exporter._dump_inductive(self.decl, kind)

    def visit_constructor(self, kind):
        decl = self.decl
        exp = self.exporter
        induct_name = exp._induct_for_ctor.get(decl.name, None)
        if induct_name is not None and induct_name in exp.decls:
            exp.dump_constant(exp.decls[induct_name])
            return
        exp._begin_decl(decl)
        exp._emit_axiom(decl)

    def visit_recursor(self, kind):
        exp = self.exporter
        for ind in kind.all:
            if ind in exp.decls:
                exp.dump_constant(exp.decls[ind])

    def visit_axiom(self, kind):
        decl = self.decl
        exp = self.exporter
        exp._begin_decl(decl)
        exp._emit_axiom(decl)


class Exporter(object):
    """
    Two-pass export: callers feed every declaration via `register`,
    then call `dump_all` or `dump_named` to drive the topological emit.

    Index assignment for Name/Level/Expr is per-export, with content-keyed
    dedup for levels and expressions matching `lean4export`.
    """

    _attrs_ = [
        'stream', 'dag', '_owns_dag',
        'decls', '_order', '_visited', '_names',
        '_next_name', '_next_level', '_next_expr',
        '_level_ids', '_dag_expr_ids', '_expr_by_key',
        '_induct_for_ctor', '_ctors_of', '_recs_of',
        '_indexed', '_lean_version', '_lean_githash',
        '_dumper',
    ]

    def __init__(self, stream, dag=None):
        self.stream = stream
        self.dag = dag
        self._owns_dag = False
        self.decls = name_dict()                # name -> Declaration
        self._order = []                        # registration order of names
        self._visited = name_dict()             # name -> True (emitted)
        self._names = name_dict()
        self._names[Name.ANONYMOUS] = 0
        self._next_name = 1
        self._next_level = 1
        self._next_expr = 0
        self._level_ids = _level_dict()    # Level -> level_id
        self._dag_expr_ids = {}            # FlatDAG nid -> exported expr_id
        self._expr_by_key = {}             # canonical JSON key -> expr_id
        self._induct_for_ctor = name_dict()     # ctor_name -> induct_name
        self._ctors_of = name_dict()            # induct_name -> [ctor_name]
        self._recs_of = name_dict()             # induct_name -> [rec_name]
        self._indexed = False
        self._lean_version = ""
        self._lean_githash = ""
        self._dumper = _DeclDumper(self)

    def set_dag(self, dag, owns=False):
        """Attach a `FlatDAG` holding registered declarations' expressions."""
        self.dag = dag
        self._owns_dag = owns

    def _ensure_dag(self):
        dag = self.dag
        if dag is None:
            dag = FlatDAG.new_interning(64)
            dag.enable_binder_names()
            self.dag = dag
            self._owns_dag = True
        return dag

    def _resolve_id(self, nid, expr):
        if nid >= 0:
            return nid
        assert expr is not None
        return self._ensure_dag().intern_expr(expr)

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
        try:
            self.emit_meta()
            if names is not None:
                self.dump_named(names)
            else:
                self.dump_all()
        finally:
            if self._owns_dag and self.dag is not None:
                self.dag.free()
                self.dag = None
                self._owns_dag = False

    def _begin_decl(self, decl):
        self._visited[decl.name] = True
        self.dump_deps(self._resolve_id(decl.type_id, decl.type))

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
        dumper = self._dumper
        dumper.decl = decl
        decl.kind.accept(dumper)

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
                self.dump_deps(self._resolve_id(d.type_id, d.type))
        for (_n, cd) in ctor_pairs:
            self.dump_deps(self._resolve_id(cd.type_id, cd.type))
        for rd in rec_decls:
            self.dump_deps(self._resolve_id(rd.type_id, rd.type))
            rkind = rd.kind
            assert isinstance(rkind, Recursor)
            for rule in rkind.rules:
                self.dump_deps(self._resolve_id(rule.rhs_id, rule.rhs))
        self._emit_inductive_block(decl, ctor_pairs, rec_decls)

    def dump_deps(self, root_nid):
        names = []
        seen = name_dict()
        collect_dag_deps(self._ensure_dag(), root_nid, names, seen, None)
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

    def _push_child(self, child_nid, stack_id, stack_state):
        if self._dag_expr_ids.get(child_nid, -1) == -1:
            stack_id.append(child_nid)
            stack_state.append(0)

    def _emit_or_reuse(self, key, ie_first, body):
        existing = self._expr_by_key.get(key, -1)
        if existing != -1:
            return existing
        eid = self._next_expr_id()
        if ie_first:
            self.stream.write('{"ie":%d,%s}\n' % (eid, body))
        else:
            self.stream.write('{%s,"ie":%d}\n' % (body, eid))
        self._expr_by_key[key] = eid
        return eid

    def expr_id(self, root_nid):
        cached = self._dag_expr_ids.get(root_nid, -1)
        if cached != -1:
            return cached
        dag = self._ensure_dag()
        nodes = dag.nodes
        lpairs = dag.let_pairs
        ppairs = dag.proj_pairs
        stack_id = [root_nid]
        stack_state = [0]
        while stack_id:
            nid = stack_id.pop()
            state = stack_state.pop()
            if self._dag_expr_ids.get(nid, -1) != -1:
                continue
            base = nid * 3
            hdr = _s32(nodes[base])
            tag = hdr & DAG_TAG_MASK
            if state == 0:
                if tag == DAG_APP:
                    stack_id.append(nid)
                    stack_state.append(1)
                    self._push_child(_s32(nodes[base + 2]), stack_id, stack_state)
                    self._push_child(_s32(nodes[base + 1]), stack_id, stack_state)
                elif tag == DAG_CONST:
                    cnid = self.name_id(dag.get_name(_s32(nodes[base + 1])))
                    sub = (hdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
                    if sub == 0:
                        level_ids = []
                    elif sub == 1:
                        level_ids = [self.level_id(dag.levels[_s32(nodes[base + 2])])]
                    else:
                        start = _s32(nodes[base + 2])
                        lids = dag.level_ids
                        nl = _s32(lids[start])
                        level_ids = [
                            self.level_id(dag.levels[_s32(lids[start + 1 + i])])
                            for i in range(nl)
                        ]
                    body = '"const":{"name":%d,"us":%s}' % (
                        cnid, self._ids_list(level_ids),
                    )
                    self._dag_expr_ids[nid] = self._emit_or_reuse(body, False, body)
                elif tag == DAG_BVAR:
                    body = '"bvar":%d' % _s32(nodes[base + 1])
                    self._dag_expr_ids[nid] = self._emit_or_reuse(body, False, body)
                elif tag == DAG_LAM or tag == DAG_FORALL:
                    self.name_id(dag.binder_name(nid))
                    stack_id.append(nid)
                    stack_state.append(1)
                    self._push_child(_s32(nodes[base + 2]), stack_id, stack_state)
                    self._push_child(_s32(nodes[base + 1]), stack_id, stack_state)
                elif tag == DAG_SORT:
                    lid = self.level_id(dag.levels[_s32(nodes[base + 1])])
                    body = '"sort":%d' % lid
                    self._dag_expr_ids[nid] = self._emit_or_reuse(body, True, body)
                elif tag == DAG_LET:
                    self.name_id(dag.binder_name(nid))
                    pidx = _s32(nodes[base + 2])
                    stack_id.append(nid)
                    stack_state.append(1)
                    self._push_child(_s32(lpairs[(pidx << 1) + 1]), stack_id, stack_state)
                    self._push_child(_s32(lpairs[pidx << 1]), stack_id, stack_state)
                    self._push_child(_s32(nodes[base + 1]), stack_id, stack_state)
                elif tag == DAG_PROJ:
                    stack_id.append(nid)
                    stack_state.append(1)
                    self._push_child(_s32(nodes[base + 1]), stack_id, stack_state)
                elif tag == DAG_LIT:
                    lit = dag.lits[_s32(nodes[base + 1])]
                    if isinstance(lit, LitNat):
                        body = '"natVal":%s' % json_string(lit.val.str())
                    elif isinstance(lit, LitStr):
                        body = '"strVal":%s' % json_string(lit.val)
                    else:
                        raise RuntimeError("emit_expr: unsupported literal")
                    self._dag_expr_ids[nid] = self._emit_or_reuse(body, True, body)
                else:
                    raise RuntimeError("emit_expr: unsupported expression")
            else:
                if tag == DAG_APP:
                    fn = self._dag_expr_ids[_s32(nodes[base + 1])]
                    arg = self._dag_expr_ids[_s32(nodes[base + 2])]
                    body = '"app":{"arg":%d,"fn":%d}' % (arg, fn)
                    eid = self._emit_or_reuse(body, False, body)
                elif tag == DAG_LAM or tag == DAG_FORALL:
                    bnid = self.name_id(dag.binder_name(nid))
                    tid = self._dag_expr_ids[_s32(nodes[base + 1])]
                    bid = self._dag_expr_ids[_s32(nodes[base + 2])]
                    bi = _BINDER_INFO_NAMES[(hdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK]
                    if tag == DAG_LAM:
                        body = (
                            '"lam":{"binderInfo":"%s","body":%d,'
                            '"name":%d,"type":%d}' % (bi, bid, bnid, tid)
                        )
                        eid = self._emit_or_reuse(body, True, body)
                    else:
                        body = (
                            '"forallE":{"binderInfo":"%s","body":%d,'
                            '"name":%d,"type":%d}' % (bi, bid, bnid, tid)
                        )
                        eid = self._emit_or_reuse(body, False, body)
                elif tag == DAG_LET:
                    lnid = self.name_id(dag.binder_name(nid))
                    pidx = _s32(nodes[base + 2])
                    tid = self._dag_expr_ids[_s32(nodes[base + 1])]
                    vid = self._dag_expr_ids[_s32(lpairs[pidx << 1])]
                    bid = self._dag_expr_ids[_s32(lpairs[(pidx << 1) + 1])]
                    body = (
                        '"letE":{"body":%d,"name":%d,"nondep":false,'
                        '"type":%d,"value":%d}' % (bid, lnid, tid, vid)
                    )
                    eid = self._emit_or_reuse(body, True, body)
                elif tag == DAG_PROJ:
                    pidx = _s32(nodes[base + 2])
                    sid = self._dag_expr_ids[_s32(nodes[base + 1])]
                    tnid = self.name_id(dag.get_name(_s32(ppairs[pidx << 1])))
                    fidx = _s32(ppairs[(pidx << 1) + 1])
                    body = (
                        '"proj":{"idx":%d,"struct":%d,"typeName":%d}'
                        % (fidx, sid, tnid)
                    )
                    eid = self._emit_or_reuse(body, True, body)
                else:
                    raise RuntimeError("emit_expr: unsupported expression")
                self._dag_expr_ids[nid] = eid
        return self._dag_expr_ids[root_nid]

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
        tid = self.expr_id(self._resolve_id(decl.type_id, decl.type))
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
            rhs_id = self.expr_id(self._resolve_id(rule.rhs_id, rule.rhs))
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
