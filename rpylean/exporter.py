"""
Emit a `lean4export`-format NDJSON stream from rpylean's declarations.

The format is documented at
https://github.com/leanprover/lean4export/blob/master/format_ndjson.md
(version 3.2.0). Each line is a self-contained JSON record; names,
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

from rpython.rlib.objectmodel import not_rpython, r_dict, specialize

from rpylean import __version__ as _RPYLEAN_VERSION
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
    DAG_TAG_MASK,
    FlatDAG,
)
from rpylean._objects._exprs import _BINDER_INFO_NAMES
from rpylean._rlib.rjson import (
    encode_bool as _json_bool,
    encode_str as json_string,
)
from rpylean._rlib.rraw import s32 as _s32
from rpylean.objects import (
    HINT_ABBREV,
    HINT_OPAQUE,
    SAFETY_PARTIAL,
    SAFETY_SAFE,
    SAFETY_UNSAFE,
    Constructor,
    DeclKindVisitor,
    DeclKindWalker,
    Inductive,
    LevelIMax,
    LevelMax,
    LevelParam,
    LevelSucc,
    LevelZero,
    LitByteArray,
    LitNat,
    LitStr,
    Name,
    NumName,
    Recursor,
    StrName,
    name_dict,
    syntactic_eq,
)

EXPORT_VERSION = "3.2.0"
_HEX_DIGITS = "0123456789abcdef"


def _encode_hex_bytes(data):
    n = len(data)
    out = [''] * (n * 2)
    i = 0
    while i < n:
        b = ord(data[i])
        out[i * 2] = _HEX_DIGITS[b >> 4]
        out[i * 2 + 1] = _HEX_DIGITS[b & 0xF]
        i += 1
    return "".join(out)


def _level_eq(a, b):
    return syntactic_eq(a, b)


def _level_hash(level):
    return level.hash()


def _level_dict():
    """A content-keyed `r_dict` mapping `Level` -> int (level id)."""
    return r_dict(_level_eq, _level_hash)


_NAT_NAME = Name.simple("Nat")
_STRING_NAME = Name.simple("String")
_BYTE_ARRAY_NAME = Name.simple("ByteArray")
_ARRAY_NAME = Name.simple("Array")
_LIST_NAME = Name.simple("List")
_UINT8_NAME = Name.simple("UInt8")
_UINT8_OF_NAT_NAME = _UINT8_NAME.child("ofNat")

_LIT_BYTE_ARRAY_PRELUDE_NAMES = [
    _BYTE_ARRAY_NAME,
    _ARRAY_NAME,
    _LIST_NAME,
    _UINT8_NAME,
    _UINT8_OF_NAT_NAME,
]

_LIT_STR_PRELUDE_NAMES = [_STRING_NAME] + _LIT_BYTE_ARRAY_PRELUDE_NAMES


def enqueue_dep(name, out, seen):
    """Append ``name`` to ``out`` if not already recorded in ``seen``."""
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
            enqueue_dep(dag.get_name(_s32(nodes[base + 1])), out, seen)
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
            enqueue_dep(dag.get_name(_s32(ppairs[pidx << 1])), out, seen)
            stack.append(_s32(nodes[base + 1]))
        elif tag == DAG_LIT and lit_flags is not None:
            lit = dag.lits[_s32(nodes[base + 1])]
            if isinstance(lit, LitNat):
                lit_flags[0] = True
                enqueue_dep(_NAT_NAME, out, seen)
            elif isinstance(lit, LitStr):
                lit_flags[1] = True
                for pname in _LIT_STR_PRELUDE_NAMES:
                    enqueue_dep(pname, out, seen)
            elif isinstance(lit, LitByteArray):
                if len(lit_flags) > 2:
                    lit_flags[2] = True
                for pname in _LIT_BYTE_ARRAY_PRELUDE_NAMES:
                    enqueue_dep(pname, out, seen)


class DeclDepEnqueuer(DeclKindWalker):
    """Enqueue every declaration name referenced by a `Declaration` (type,
    value, mutual block members, constructors, recursors, and literal prelude
    dependencies when ``lit_flags`` is provided) into ``queue``, deduplicating
    via ``seen``."""

    _attrs_ = ['dag', 'queue', 'seen', 'lit_flags']

    def __init__(self, dag, queue, seen, lit_flags=None):
        self.dag = dag
        self.queue = queue
        self.seen = seen
        self.lit_flags = lit_flags

    def enqueue(self, decl):
        collect_dag_deps(self.dag, decl.type_id, self.queue, self.seen, self.lit_flags)
        decl.kind.accept(self)

    def visit_definition(self, kind):
        collect_dag_deps(self.dag, kind.value_id, self.queue, self.seen, self.lit_flags)
        all_names = kind.all
        if all_names is not None:
            for n in all_names:
                enqueue_dep(n, self.queue, self.seen)

    def visit_theorem(self, kind):
        if kind.value_id >= 0:
            collect_dag_deps(self.dag, kind.value_id, self.queue, self.seen, self.lit_flags)

    def visit_opaque(self, kind):
        if kind.value_id >= 0:
            collect_dag_deps(self.dag, kind.value_id, self.queue, self.seen, self.lit_flags)

    def visit_inductive(self, kind):
        for n in kind.all:
            enqueue_dep(n, self.queue, self.seen)
            enqueue_dep(n.child("rec"), self.queue, self.seen)
        if kind.num_nested > 0 and kind.all:
            first_ind = kind.all[0]
            for k in range(1, kind.num_nested + 1):
                enqueue_dep(first_ind.child("rec_%d" % k), self.queue, self.seen)
        for cname in kind.ctor_names:
            enqueue_dep(cname, self.queue, self.seen)

    def visit_constructor(self, kind):
        induct = kind.induct
        if induct is not None:
            enqueue_dep(induct, self.queue, self.seen)

    def visit_recursor(self, kind):
        for n in kind.all:
            enqueue_dep(n, self.queue, self.seen)
        for rule in kind.rules:
            enqueue_dep(rule.ctor_name, self.queue, self.seen)
            collect_dag_deps(self.dag, rule.rhs_id, self.queue, self.seen, self.lit_flags)


def collect_decl_deps(decl, dag, queue, seen, lit_flags=None):
    """Append every declaration name referenced by ``decl`` (whose expressions
    live in ``dag``) into ``queue``, deduplicating via ``seen``."""
    DeclDepEnqueuer(dag, queue, seen, lit_flags).enqueue(decl)


@specialize.argtype(0)
def lit_prelude_roots(decls, lit_flags):
    """Return extra prelude root names present in ``decls`` that must be
    emitted ahead of user roots whenever `LitNat` / `LitStr` / `LitByteArray`
    terms appear (indicated by ``lit_flags = [has_nat, has_str, has_ba]``)."""
    extra_roots = []
    if lit_flags[0] and _NAT_NAME in decls:
        extra_roots.append(_NAT_NAME)
    if lit_flags[1]:
        for name in _LIT_STR_PRELUDE_NAMES:
            if name in decls:
                extra_roots.append(name)
    elif len(lit_flags) > 2 and lit_flags[2]:
        for name in _LIT_BYTE_ARRAY_PRELUDE_NAMES:
            if name in decls:
                extra_roots.append(name)
    return extra_roots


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
        nid, levels_json, tid, vid = exp._prepare_valued_decl(
            decl, kind.value_id, kind.value,
        )
        all_names = kind.all
        all_json = (
            "[%d]" % nid
            if all_names is None
            else exp._name_ids_json(all_names)
        )
        exp.stream.write(
            '{"def":{"all":%s,"hints":%s,"levelParams":%s,'
            '"name":%d,"safety":"%s","type":%d,"value":%d}}\n'
            % (all_json, exp._hint_json(kind.hint),
               levels_json, nid, _SAFETY_JSON[decl.safety], tid, vid),
        )

    def visit_theorem(self, kind):
        decl = self.decl
        exp = self.exporter
        nid, levels_json, tid, vid = exp._prepare_valued_decl(
            decl, kind.value_id, kind.value,
        )
        exp.stream.write(
            '{"thm":{"all":[%d],"levelParams":%s,"name":%d,'
            '"type":%d,"value":%d}}\n'
            % (nid, levels_json, nid, tid, vid),
        )

    def visit_opaque(self, kind):
        decl = self.decl
        exp = self.exporter
        nid, levels_json, tid, vid = exp._prepare_valued_decl(
            decl, kind.value_id, kind.value,
        )
        exp.stream.write(
            '{"opaque":{"all":[%d],"isUnsafe":%s,"levelParams":%s,'
            '"name":%d,"type":%d,"value":%d}}\n'
            % (nid, _json_bool(decl.is_unsafe()), levels_json, nid, tid, vid),
        )

    def visit_quotient(self, kind):
        decl = self.decl
        exp = self.exporter
        tdag, tnid = exp._begin_decl(decl)
        nid, levels_json, tid = exp._decl_header(decl, tdag, tnid)
        exp.stream.write(
            '{"quot":{"kind":"%s","levelParams":%s,"name":%d,"type":%d}}\n'
            % (kind.kind_str(), levels_json, nid, tid),
        )

    def visit_inductive(self, kind):
        self.exporter._dump_inductive(self.decl, kind)

    def visit_constructor(self, kind):
        decl = self.decl
        exp = self.exporter
        induct_name = exp._induct_for_ctor.get(decl.name, None)
        if induct_name is not None and induct_name in exp.decls:
            exp.dump_constant(exp.decls[induct_name])
            return
        self.visit_axiom(kind)

    def visit_recursor(self, kind):
        exp = self.exporter
        for ind in kind.all:
            if ind in exp.decls:
                exp.dump_constant(exp.decls[ind])

    def visit_axiom(self, kind):
        decl = self.decl
        exp = self.exporter
        tdag, tnid = exp._begin_decl(decl)
        nid, levels_json, tid = exp._decl_header(decl, tdag, tnid)
        exp.stream.write(
            '{"axiom":{"isUnsafe":%s,"levelParams":%s,'
            '"name":%d,"type":%d}}\n'
            % (_json_bool(decl.is_unsafe()), levels_json, nid, tid),
        )


class Exporter(object):
    """
    Two-pass export: callers feed every declaration via `register`,
    then call `dump_all` or `dump_named` to drive the topological emit.

    Index assignment for Name/Level/Expr is per-export, with content-keyed
    dedup for levels and expressions matching `lean4export`.
    """

    _attrs_ = [
        'stream', 'dag', '_owns_dag', '_ast_dag', '_ast_expr_ids',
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
        self._ast_dag = None
        self._ast_expr_ids = None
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

    def _new_intern_dag(self):
        dag = FlatDAG.new_interning(64)
        dag.enable_binder_names()
        return dag

    def _ensure_dag(self):
        dag = self.dag
        if dag is None:
            dag = self._new_intern_dag()
            self.dag = dag
            self._owns_dag = True
        return dag

    def _ensure_ast_dag(self):
        dag = self.dag
        if dag is None:
            return self._ensure_dag()
        if self._owns_dag and dag._intern_mode and dag.has_binder_names():
            return dag
        ast_dag = self._ast_dag
        if ast_dag is None:
            ast_dag = self._new_intern_dag()
            self._ast_dag = ast_dag
            self._ast_expr_ids = {}
        return ast_dag

    def _resolve(self, nid, expr):
        dag = self.dag
        if dag is not None and nid >= 0 and (expr is None or dag.has_binder_names()):
            return dag, nid
        assert expr is not None
        ast_dag = self._ensure_ast_dag()
        resolved = ast_dag.intern_expr(expr)
        if resolved < 0:
            raise RuntimeError("emit_expr: unsupported expression")
        return ast_dag, resolved

    def _close_owned_dags(self):
        if self._owns_dag and self.dag is not None:
            self.dag.free()
            self.dag = None
            self._owns_dag = False
        if self._ast_dag is not None:
            self._ast_dag.free()
            self._ast_dag = None
            self._ast_expr_ids = None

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
            self._close_owned_dags()

    def _dump_expr_deps(self, nid, expr):
        dag, resolved = self._resolve(nid, expr)
        self.dump_deps(resolved, dag)
        return dag, resolved

    def _begin_decl(self, decl):
        self._visited[decl.name] = True
        return self._dump_expr_deps(decl.type_id, decl.type)

    def _prepare_valued_decl(self, decl, value_id, value):
        tdag, tnid = self._begin_decl(decl)
        vdag, vnid = self._dump_expr_deps(value_id, value)
        nid, levels_json, tid = self._decl_header(decl, tdag, tnid)
        return nid, levels_json, tid, self.expr_id(vnid, vdag)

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
                self._dump_expr_deps(d.type_id, d.type)
        for (_n, cd) in ctor_pairs:
            self._dump_expr_deps(cd.type_id, cd.type)
        for rd in rec_decls:
            self._dump_expr_deps(rd.type_id, rd.type)
            rkind = rd.kind
            assert isinstance(rkind, Recursor)
            for rule in rkind.rules:
                self._dump_expr_deps(rule.rhs_id, rule.rhs)
        self._emit_inductive_block(decl, ctor_pairs, rec_decls)

    def dump_deps(self, root_nid, dag=None):
        if dag is None:
            dag = self._ensure_dag()
        names = []
        seen = name_dict()
        collect_dag_deps(dag, root_nid, names, seen, None)
        for n in names:
            d = self.decls.get(n, None)
            if d is not None:
                self.dump_constant(d)

    # ---- primitives ---------------------------------------------------

    def name_id(self, name):
        assert isinstance(name, Name)
        cached = self._names.get(name, -1)
        if cached != -1:
            return cached
        parent_id = self.name_id(name.parent)
        nid = self._next_name
        self._next_name = nid + 1
        self._names[name] = nid
        if isinstance(name, NumName):
            self.stream.write(
                '{"in":%d,"num":{"i":%s,"pre":%d}}\n'
                % (nid, name.idx_str(), parent_id),
            )
        else:
            assert isinstance(name, StrName)
            self.stream.write(
                '{"in":%d,"str":{"pre":%d,"str":%s}}\n'
                % (nid, parent_id, json_string(name.suffix)),
            )
        return nid

    def level_id(self, level):
        if isinstance(level, LevelZero):
            return 0
        cached = self._level_ids.get(level, -1)
        if cached != -1:
            return cached
        if isinstance(level, LevelSucc):
            body = '"succ":%d' % self.level_id(level.parent)
        elif isinstance(level, LevelMax):
            l = self.level_id(level.lhs)
            r = self.level_id(level.rhs)
            body = '"max":[%d,%d]' % (l, r)
        elif isinstance(level, LevelIMax):
            l = self.level_id(level.lhs)
            r = self.level_id(level.rhs)
            body = '"imax":[%d,%d]' % (l, r)
        elif isinstance(level, LevelParam):
            body = '"param":%d' % self.name_id(level.name)
        else:
            raise RuntimeError("emit_level: unsupported level")  # noqa: TRY004
        lid = self._next_level
        self._next_level = lid + 1
        self.stream.write('{"il":%d,%s}\n' % (lid, body))
        self._level_ids[level] = lid
        return lid

    def _push_child(self, child_nid, id_cache, stack_id, stack_state):
        if id_cache.get(child_nid, -1) == -1:
            stack_id.append(child_nid)
            stack_state.append(0)

    def _emit_or_reuse(self, body, ie_first):
        existing = self._expr_by_key.get(body, -1)
        if existing != -1:
            return existing
        eid = self._next_expr
        self._next_expr = eid + 1
        if ie_first:
            self.stream.write('{"ie":%d,%s}\n' % (eid, body))
        else:
            self.stream.write('{%s,"ie":%d}\n' % (body, eid))
        self._expr_by_key[body] = eid
        return eid

    def _emit_dag_leaf(self, dag, nid, tag):
        if tag == DAG_CONST:
            cnid = self.name_id(dag.node_const_name(nid))
            sub = dag.node_sub(nid)
            if sub == 0:
                body = '"const":{"name":%d,"us":[]}' % cnid
            elif sub == 1:
                lid = self.level_id(dag.levels[dag.node_b(nid)])
                body = '"const":{"name":%d,"us":[%d]}' % (cnid, lid)
            else:
                level_ids = [
                    self.level_id(lv) for lv in dag.node_const_levels(nid)
                ]
                body = '"const":{"name":%d,"us":%s}' % (
                    cnid, self._ids_list(level_ids),
                )
            return self._emit_or_reuse(body, False)
        if tag == DAG_BVAR:
            return self._emit_or_reuse('"bvar":%d' % dag.node_a(nid), False)
        if tag == DAG_SORT:
            lid = self.level_id(dag.node_sort_level(nid))
            return self._emit_or_reuse('"sort":%d' % lid, True)
        if tag == DAG_LIT:
            lit = dag.node_lit(nid)
            if isinstance(lit, LitNat):
                body = '"natVal":%s' % json_string(lit.val.str())
                return self._emit_or_reuse(body, True)
            if isinstance(lit, LitStr):
                body = '"strVal":%s' % json_string(lit.val)
                return self._emit_or_reuse(body, True)
            if isinstance(lit, LitByteArray):
                body = '"byteArrayVal":"%s"' % _encode_hex_bytes(lit.val)
                return self._emit_or_reuse(body, False)
            raise RuntimeError("emit_expr: unsupported literal")
        raise RuntimeError("emit_expr: unsupported expression")

    def _emit_dag_compound(self, dag, nid, tag, id_cache):
        if tag == DAG_APP:
            fn = id_cache[dag.node_a(nid)]
            arg = id_cache[dag.node_b(nid)]
            return self._emit_or_reuse(
                '"app":{"arg":%d,"fn":%d}' % (arg, fn), False,
            )
        if tag == DAG_LAM or tag == DAG_FORALL:
            bnid = self.name_id(dag.binder_name(nid))
            tid = id_cache[dag.node_a(nid)]
            bid = id_cache[dag.node_b(nid)]
            bi = _BINDER_INFO_NAMES[dag.node_sub(nid)]
            key = "lam" if tag == DAG_LAM else "forallE"
            body = (
                '"%s":{"binderInfo":"%s","body":%d,'
                '"name":%d,"type":%d}' % (key, bi, bid, bnid, tid)
            )
            return self._emit_or_reuse(body, tag == DAG_LAM)
        if tag == DAG_LET:
            lnid = self.name_id(dag.binder_name(nid))
            tid = id_cache[dag.node_a(nid)]
            vid = id_cache[dag.node_let_value(nid)]
            bid = id_cache[dag.node_let_body(nid)]
            body = (
                '"letE":{"body":%d,"name":%d,"nondep":false,'
                '"type":%d,"value":%d}' % (bid, lnid, tid, vid)
            )
            return self._emit_or_reuse(body, True)
        if tag == DAG_PROJ:
            sid = id_cache[dag.node_a(nid)]
            tnid = self.name_id(dag.node_proj_struct_name(nid))
            fidx = dag.node_proj_field_index(nid)
            body = (
                '"proj":{"idx":%d,"struct":%d,"typeName":%d}'
                % (fidx, sid, tnid)
            )
            return self._emit_or_reuse(body, True)
        raise RuntimeError("emit_expr: unsupported expression")

    def expr_id(self, root_nid, dag=None):
        if dag is None:
            dag = self._ensure_dag()
        if dag is self.dag:
            id_cache = self._dag_expr_ids
        else:
            assert dag is self._ast_dag
            id_cache = self._ast_expr_ids
            assert id_cache is not None
        cached = id_cache.get(root_nid, -1)
        if cached != -1:
            return cached
        stack_id = [root_nid]
        stack_state = [0]
        while stack_id:
            nid = stack_id.pop()
            state = stack_state.pop()
            if id_cache.get(nid, -1) != -1:
                continue
            tag = dag.tag(nid)
            if state == 0:
                if tag == DAG_APP or tag == DAG_LAM or tag == DAG_FORALL:
                    if tag != DAG_APP:
                        self.name_id(dag.binder_name(nid))
                    stack_id.append(nid)
                    stack_state.append(1)
                    self._push_child(dag.node_b(nid), id_cache, stack_id, stack_state)
                    self._push_child(dag.node_a(nid), id_cache, stack_id, stack_state)
                elif tag == DAG_LET:
                    self.name_id(dag.binder_name(nid))
                    stack_id.append(nid)
                    stack_state.append(1)
                    self._push_child(
                        dag.node_let_body(nid), id_cache, stack_id, stack_state,
                    )
                    self._push_child(
                        dag.node_let_value(nid), id_cache, stack_id, stack_state,
                    )
                    self._push_child(dag.node_a(nid), id_cache, stack_id, stack_state)
                elif tag == DAG_PROJ:
                    stack_id.append(nid)
                    stack_state.append(1)
                    self._push_child(dag.node_a(nid), id_cache, stack_id, stack_state)
                else:
                    id_cache[nid] = self._emit_dag_leaf(dag, nid, tag)
            else:
                id_cache[nid] = self._emit_dag_compound(dag, nid, tag, id_cache)
        return id_cache[root_nid]

    # ---- declaration emit ---------------------------------------------

    def _level_param_ids(self, names):
        out = [self.name_id(n) for n in names]
        for n in names:
            self.level_id(n.as_level_param())
        return out

    def _ids_list(self, ids):
        return "[" + ",".join([str(i) for i in ids]) + "]"

    @specialize.argtype(1)
    def _name_ids_json(self, names):
        return self._ids_list([self.name_id(n) for n in names])

    def _decl_header(self, decl, tdag=None, tnid=-1):
        nid = self.name_id(decl.name)
        levels_json = self._ids_list(self._level_param_ids(decl.levels))
        if tdag is None:
            tdag, tnid = self._resolve(decl.type_id, decl.type)
        tid = self.expr_id(tnid, tdag)
        return nid, levels_json, tid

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
        type_records = [
            self._inductive_val_json(self.decls[n])
            for n in kind.all
            if n in self.decls
        ]
        ctor_records = [
            self._constructor_val_json(cd, induct_name)
            for (induct_name, cd) in ctor_pairs
        ]
        rec_records = [self._recursor_val_json(rd) for rd in rec_decls]
        self.stream.write(
            '{"inductive":{"ctors":[%s],"recs":[%s],"types":[%s]}}\n'
            % (",".join(ctor_records), ",".join(rec_records),
               ",".join(type_records)),
        )

    def _inductive_val_json(self, decl):
        kind = decl.kind
        assert isinstance(kind, Inductive)
        nid, levels_json, tid = self._decl_header(decl)
        all_ids = self._name_ids_json(kind.all)
        ctor_ids = self._name_ids_json(self._ctors_of.get(decl.name, []))
        return (
            '{"all":%s,"ctors":%s,"hasEta":%s,"hasLargeElim":%s,'
            '"hasProjections":%s,"isImpredicative":%s,"isK":%s,'
            '"isRec":%s,"isUnsafe":%s,"levelParams":%s,"name":%d,'
            '"numIndices":%d,"numNested":%d,"numParams":%d,"type":%d}'
            % (all_ids, ctor_ids,
               _json_bool(kind.has_eta),
               _json_bool(kind.has_large_elim),
               _json_bool(kind.has_projections),
               _json_bool(kind.is_impredicative),
               _json_bool(kind.is_k),
               _json_bool(kind.is_recursive),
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
        all_ids = self._name_ids_json(kind.all)
        rule_parts = []
        for rule in kind.rules:
            ctor_id = self.name_id(rule.ctor_name)
            rdag, rnid = self._resolve(rule.rhs_id, rule.rhs)
            rhs_id = self.expr_id(rnid, rdag)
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
