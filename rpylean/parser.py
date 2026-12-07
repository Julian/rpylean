"""
Parse lean4export NDJSON exports directly into an EnvironmentBuilder.

See https://ammkrn.github.io/type_checking_in_lean4/export_format.html

Each line is a self-describing record (a name, a level, an expression, or
a declaration). We walk the bytes of each line directly via ``rjson.Cursor``
and call ``builder.register_X`` immediately — no intermediate AST nodes,
no JSON tree, no per-line ``compile()`` step.
"""

from __future__ import print_function

import os
from StringIO import StringIO
from textwrap import dedent

from rpython.rlib import streamio
from rpython.rlib.objectmodel import (
    newlist_hint, not_rpython, specialize, we_are_translated,
)
from rpython.rlib.rarithmetic import intmask
from rpython.rlib.rbigint import rbigint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean import objects
from rpylean._objects._dag import _U32_ARRAY
from rpylean._parser._prescan import (
    _prescan_line,
    _prescan_line_general,
)
from rpylean._parser._refcount import (
    ParallelDagTarget,
    RefCountTable,
    _MAX_CAP,
    _PrescanOverflow,
    _RC_U8_ARRAY,
    _SCAN_SCAFFOLD,
    _bad_index,
    _get_level,
    _get_name,
    _register_at,
)
from rpylean._parser._swar import (
    _STREAM_BUF_CAP,
    _find_nl,
    _parse_chunk_fast,
    _parse_chunk_fast_dag_raw,
    _parse_chunk_fast_raw,
    _prescan_chunk_fast,
    _prescan_chunk_fast_raw,
    _prescan_dag_chunk_fast_raw,
    _read_uint,
    _rfind_nl,
    _skip_uint,
)
from rpylean._rlib import rposix
from rpylean._rlib.rjson import Cursor, JSONError
from rpylean._rlib.rposix import raw_read as _raw_read_fd
from rpylean._rlib.rraw import (
    IS_64BIT as _IS_64BIT,
    copy_str_to_raw_buf as _copy_str_to_raw_buf,
    grow_raw_buf as _grow_raw_buf,
    load_u8 as _load_u8,
    move_raw_buf as _move_raw_buf,
    pack_u32_le as _pack_u32,
    sat_add_u8 as _sat_add_u8,
    slice_buf as _slice_buf,
    unpack_u32_le as _unpack_u32,
)
from rpylean.environment import NO_GROUP, Environment
from rpylean.exceptions import (
    ExportError, ExportVersionError, MalformedLine, ReflexiveKError,
    UnknownQuotient,
)
from rpylean.exporter import EXPORT_VERSION


# ---- EnvironmentBuilder & public entry points ----------------------------

class DeclarationHook(object):
    """
    Base class for streaming hooks invoked on each newly-registered declaration.
    """

    _attrs_ = []

    def on_declaration(self, decl):
        """Return a truthy value to abort the consume loop early."""
        return False

    def should_skip(self, decl):
        """Whether ``decl`` is filtered out before type-checking."""
        return False

    def uncount_skipped(self):
        """Undo a prior seen-count increment when a skipped decl is re-queued."""

    def finish(self):
        """Flush any buffered work at end-of-stream. Return truthy if aborted."""
        return False

    def abort(self):
        """Clean up any in-flight background work on unexpected exception."""


class EnvironmentBuilder(object):
    """
    A mutable environment builder.

    Incrementally builds up an environment as we parse an export file.
    """

    _attrs_ = [
        'levels', 'exprs', 'names', 'declarations', 'env',
        '_refcount', '_scanning', 'ordered', 'dag', 'flat_names',
    ]

    def __init__(self, levels=None, exprs=None, names=None, env=None):
        self.levels = [objects.LEVEL_ZERO] if levels is None else levels
        self.exprs = [] if exprs is None else exprs
        self.names = (
            [objects.Name.ANONYMOUS] if names is None
            else [objects.Name.ANONYMOUS] + names
        )
        self.declarations = []
        self.env = (
            Environment(declarations=objects.name_dict())
            if env is None else env
        )
        # Whether registration order is declaration order. True for exports,
        # which list each declaration after everything it uses.
        self.ordered = True
        # Expr-pool pruning (see `ref_expr`). `_refcount` is `None` on the
        # default path (no pruning — REPL, tests, stdin); a `RefCountTable`
        # when a pre-scan has run. While `_scanning` is True this builder IS
        # that counting pre-pass (used as a test oracle for `prescan_refcounts`).
        self._refcount = None
        self._scanning = False
        self.dag = None
        self.flat_names = None

    def get_name(self, nidx):
        if nidx == 0:
            return objects.Name.ANONYMOUS
        names = self.names
        if 0 < nidx < len(names):
            nm = names[nidx]
            if nm is not objects.Name.ANONYMOUS:
                return nm
        fn = self.flat_names
        if fn is not None:
            try:
                return fn.materialize(nidx, names)
            except objects.OutOfOrderDAG:
                raise _bad_index("name", nidx)
        return _get_name(names, nidx)

    def check_name_exists(self, nidx):
        if nidx == 0:
            return
        if nidx < 0:
            raise _bad_index("name", nidx)
        fn = self.flat_names
        if fn is not None and nidx < fn.cap and rffi.cast(lltype.Signed, fn.nodes[nidx * 3]) != 0:
            return
        if nidx < len(self.names):
            return
        raise _bad_index("name", nidx)

    def start_scan(self):
        """Configure this builder as the reference-counting pre-pass."""
        self._scanning = True
        self._refcount = RefCountTable(4096)

    def clear_refcount(self):
        """Detach any attached `RefCountTable` and drop the temporary expr pool."""
        self._refcount = None
        self.exprs = []

    def release_pools(self):
        """Drop all temporary parse-time index tables (`exprs`, `names`,
        `levels`, `declarations`) and detach any attached `RefCountTable`."""
        self._refcount = None
        self.exprs = []
        self.names = []
        self.levels = []
        self.declarations = []
        self.dag = None
        self.flat_names = None

    def set_refcount(self, counts, use_dag=False):
        """Attach pre-scanned reference counts and pre-size the expr/name pools.

        When ``use_dag`` is True, expressions are stored directly in a compact
        unmanaged `FlatDAG` (16 bytes/node, zero GC `Expr` allocations during
        parsing) instead of `self.exprs`.
        """
        self._refcount = counts
        n = counts.length
        if len(self.names) == 1 and n > 16384:
            nhint = n >> 4
            names = newlist_hint(nhint if nhint >= 1024 else 1024)
            names.append(objects.Name.ANONYMOUS)
            self.names = names
        if use_dag and len(self.exprs) == 0:
            dag = objects.FlatDAG(n if n > 0 else 16, self.names, self.levels)
            fn = objects.FlatNames(n >> 3 if n > 512 else 64)
            dag.flat_names = fn
            self.flat_names = fn
            self.dag = dag
            self.env.dag = dag
            return
        cur_len = len(self.exprs)
        if cur_len == 0 and n > 0:
            self.exprs = [None] * n
        elif cur_len < n:
            self.exprs.extend([None] * (n - cur_len))
        elif cur_len > n:
            counts.ensure(cur_len - 1)

    def ref_dag_id(self, eidx):
        """Validate ``eidx`` in `self.dag` and return it."""
        dag = self.dag
        assert dag is not None
        if dag.preparsed and eidx >= dag.prop_hi:
            counts = self._refcount
            assert counts is not None
            try:
                dag.propagate_up_to(eidx, counts.data, counts.length)
            except objects.OutOfOrderDAG:
                raise _bad_index("expr", eidx)
        if not dag.has_node(eidx):
            raise _bad_index("expr", eidx)
        return eidx

    def _dag_sbit(self, eidx):
        counts = self._refcount
        if counts is not None and eidx < counts.length:
            c = rffi.cast(lltype.Signed, counts.data[eidx])
            if c == 0:
                return -1
            return 0 if c == 1 else objects.DAG_SHARED_BIT
        if counts is not None:
            return -1
        return objects.DAG_SHARED_BIT

    def ref_expr(self, eidx):
        """
        Resolve one parse-time reference to expression index ``eidx``.

        Every ``builder.exprs[...]`` read in the parser goes through here,
        enabling expr-pool pruning when `_refcount` is attached: once a
        slot's count hits 0, the pool drops its hold so checked proof terms
        can be reclaimed.
        """
        dag = self.dag
        if dag is not None:
            if dag.preparsed and eidx >= dag.prop_hi:
                counts = self._refcount
                assert counts is not None
                try:
                    dag.propagate_up_to(eidx, counts.data, counts.length)
                except objects.OutOfOrderDAG:
                    raise _bad_index("expr", eidx)
            if not dag.has_node(eidx):
                raise _bad_index("expr", eidx)
            return dag.materialize(eidx)
        counts = self._refcount
        if counts is None:
            exprs = self.exprs
            if eidx < 0 or eidx >= len(exprs):
                raise _bad_index("expr", eidx)
            assert eidx >= 0
            e = exprs[eidx]
            if e is None:
                raise _bad_index("expr", eidx)
            return e
        if self._scanning:
            counts.bump(eidx)
            return _SCAN_SCAFFOLD
        exprs = self.exprs
        if eidx < 0 or eidx >= len(exprs):
            raise _bad_index("expr", eidx)
        assert eidx >= 0
        e = exprs[eidx]
        if e is None:
            raise _bad_index("expr", eidx)
        if counts.dec(eidx) == 0:
            exprs[eidx] = None
        return e

    def __eq__(self, other):
        if self.__class__ is not other.__class__:
            return NotImplemented
        return (
            self.levels == other.levels
            and self.exprs == other.exprs
            and self.names == other.names
            and self.declarations == other.declarations
        )

    def __ne__(self, other):
        if self.__class__ is not other.__class__:
            return NotImplemented
        return not self == other

    def __repr__(self):
        return "<EnvironmentBuilder with %s declarations>" % (len(self.declarations),)

    def consume(self, stream, hook=None):
        """
        Parse NDJSON lines from ``stream`` directly into this builder.

        If ``hook`` is given, its ``on_declaration`` is invoked for each
        declaration as it is registered, with the partially-built environment
        available at ``self.env`` for streaming type-checking. Returning a
        truthy value from ``on_declaration`` aborts the loop early.

        Returns self.
        """
        _consume_stream(stream, self, hook)
        return self

    def consume_preparsed_dag(self, preparse, hook=None):
        """Consume a `ParallelDagPreparse` whose expression nodes are already
        populated in a `MAP_SHARED` `FlatDAG.nodes` array, parsing only the
        per-slice remainder buffers (`in`, `il`, `let`, `proj`, `const2+`,
        `lit`, and declarations) in exact file order."""
        counts = preparse.refcount
        self._refcount = counts
        n = counts.length
        if len(self.names) == 1 and n > 16384:
            nhint = n >> 4
            names = newlist_hint(nhint if nhint >= 1024 else 1024)
            names.append(objects.Name.ANONYMOUS)
            self.names = names
        dag = preparse.take_dag(self.names, self.levels)
        fn = preparse.take_flat_names()
        dag.flat_names = fn
        self.flat_names = fn
        self.dag = dag
        self.env.dag = dag
        cursor = Cursor("")
        n = 0
        stop_on_decl = hook is not None
        nslices = len(preparse.rem_bufs)
        for w in range(nslices):
            buf = preparse.rem_bufs[w]
            blen = preparse.rem_lens[w]
            pos = 0
            while pos < blen:
                res = _parse_chunk_fast_dag_raw(
                    buf, pos, blen, self, stop_on_decl,
                )
                if res >= 0:
                    pos = res
                else:
                    pos = ~res
                    assert pos >= 0
                    nl_next = _find_nl(buf, pos, blen)
                    end = nl_next - 1
                    if end > pos and _load_u8(buf, end - 1) == 13:
                        end -= 1
                    line = _slice_buf(buf, pos, end)
                    cursor.reset(line, 0, len(line))
                    parse_cursor_general(cursor, self)
                    pos = nl_next
                if hook is not None:
                    n, aborted = _drain_hook(self, hook, n)
                    if aborted:
                        return self
            preparse.release_rem(w)
        return self

    # Skipped `in`/`ie`/`il` indices are padded with a same-typed placeholder
    # so the tables stay homogeneous lists rather than `Optional` ones.
    def register_name(self, nidx, name):
        _register_at(self.names, nidx, name, objects.Name.ANONYMOUS)

    def register_expr(self, eidx, expr):
        if self._scanning:
            self._refcount.set_zero(eidx)
            return
        if eidx < 0:
            raise _bad_index("expr", eidx)
        exprs = self.exprs
        if eidx < len(exprs):
            exprs[eidx] = expr
        elif self._refcount is not None:
            # In RC mode, `len(exprs) == self._refcount.length` is invariant:
            # any index past `counts.length` was never referenced in prescan.
            return
        elif eidx == len(exprs):
            exprs.append(expr)
        else:
            _register_at(exprs, eidx, expr, None)

    def register_level(self, uidx, level):
        _register_at(self.levels, uidx, level, objects.LEVEL_ZERO)

    def register_quotient(self, name, type, levels, kind):
        # Allowed: Quot, Quot.mk, Quot.ind, Quot.lift (all `Name.str` chains
        # rooted at the anonymous name).
        if not isinstance(name, objects.StrName):
            raise UnknownQuotient(name, type)
        parent = name.parent
        if parent.is_anonymous():
            if name.suffix != "Quot":
                raise UnknownQuotient(name, type)
        elif (
            isinstance(parent, objects.StrName)
            and parent.parent.is_anonymous()
            and parent.suffix == "Quot"
            and name.suffix in ("mk", "ind", "lift")
        ):
            pass
        else:
            raise UnknownQuotient(name, type)
        self.register_declaration(
            name.quotient(type=type, kind=kind, levels=levels),
        )

    def check_name(self, name):
        self.env.check_name(name)

    def register_declaration(self, decl, group=-1):
        self.env.register_declaration(decl, group=group, ordered=self.ordered)
        self.declarations.append(decl)

    def finish(self):
        """
        Finish building, returning the live environment.
        """
        return self.env


def from_export(export):
    """
    Load an environment out of some lean4export-formatted export.
    """
    validate_export_metadata(export)
    return EnvironmentBuilder().consume(export).finish()


@not_rpython
def from_export_str(text):
    """
    Parse a complete lean4export NDJSON string (including its metadata
    header) into an ``Environment``.
    """
    return from_export(StringIO(text))


def from_str(text):
    """
    Parse a lean4export-formatted string (no metadata header) into a fresh
    ``EnvironmentBuilder`` and return it.
    """
    return EnvironmentBuilder().consume(StringIO(dedent(text).strip()))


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
        if bidx >= objects._LOOSE_MASK:
            raise MalformedLine("bvar index out of range: %d" % bidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_bvar(eidx, bidx, sbit)
        return
    if disc == "sort":
        lidx = cursor.read_uint()
        lvl = _get_level(builder.levels, lidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_sort(eidx, lidx, lvl.has_param, sbit)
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
        builder.ref_dag_id(fn_eidx)
        builder.ref_dag_id(arg_eidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_app(eidx, fn_eidx, arg_eidx, sbit)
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
            if level_idxs is None or len(level_idxs) == 0:
                dag.set_const0(eidx, nidx, sbit)
            else:
                dag.set_const_many(eidx, nidx, level_idxs, has_lp, sbit)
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
        builder.ref_dag_id(type_eidx)
        builder.ref_dag_id(body_eidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            tag = objects.DAG_LAM if disc == "lam" else objects.DAG_FORALL
            dag.set_binder(eidx, tag, bcode, name_idx, type_eidx, body_eidx, sbit)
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
        builder.ref_dag_id(type_eidx)
        builder.ref_dag_id(value_eidx)
        builder.ref_dag_id(body_eidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_let(eidx, name_idx, type_eidx, value_eidx, body_eidx, sbit)
        return
    if disc == "natVal":
        raw = cursor.read_string()
        if not raw:
            raise MalformedLine("empty natVal")
        for i in range(len(raw)):
            c = raw[i]
            if c < '0' or c > '9':
                raise MalformedLine("invalid natVal: %s" % raw)
        lit = objects._mk_litnat(rbigint.fromstr(raw))
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_lit(eidx, lit, sbit)
        return
    if disc == "strVal":
        lit = objects._mk_litstr(cursor.read_string())
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_lit(eidx, lit, sbit)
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
        builder.ref_dag_id(struct_eidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.set_proj(eidx, type_name_idx, idx, struct_eidx, sbit)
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
        builder.ref_dag_id(expr_eidx)
        eidx = _finish_dag_eidx(cursor, eidx, disc_first)
        sbit = builder._dag_sbit(eidx)
        if sbit >= 0:
            dag.copy_node(eidx, expr_eidx, sbit)
        return
    raise MalformedLine("unknown expr discriminator: %s" % disc)


def _read_expr_value(cursor, builder, disc):
    """Read the value of an expression's discriminator and return its
    fully-resolved ``Expr``. The cursor is positioned just after the
    ``:`` following the discriminator key."""
    if disc == "bvar":
        bidx = cursor.read_uint()
        if bidx >= objects._LOOSE_MASK:
            raise MalformedLine("bvar index out of range: %d" % bidx)
        return objects._mk_bvar(bidx)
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
        return objects._mk_litnat(rbigint.fromstr(raw))
    if disc == "strVal":
        return objects._mk_litstr(cursor.read_string())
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
                return objects._mk_lambda_flat(bname, bcode, btype, body)
            return objects._mk_forall_flat(bname, bcode, btype, body)
        cursor.expect(',')


def _binder_style_code(info):
    if info == "default":
        return objects._BINDER_DEFAULT
    if info == "implicit":
        return objects._BINDER_IMPLICIT
    if info == "strictImplicit":
        return objects._BINDER_STRICT_IMPLICIT
    if info == "instImplicit":
        return objects._BINDER_INSTANCE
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
                    type_id=builder.ref_dag_id(type_eidx),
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
                    type_id=builder.ref_dag_id(type_eidx),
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
                    value_id=builder.ref_dag_id(value_eidx),
                    type_id=builder.ref_dag_id(type_eidx),
                )
                builder.register_declaration(decl)
                return
            if decl_kind == "axiom" and builder.dag is not None:
                decl = name.axiom(
                    levels=level_names,
                    type=None,
                    is_unsafe=is_unsafe,
                    type_id=builder.ref_dag_id(type_eidx),
                )
                builder.register_declaration(decl)
                return
            type_expr = builder.ref_expr(type_eidx)
            if decl_kind == "axiom":
                decl = name.axiom(
                    levels=level_names, type=type_expr, is_unsafe=is_unsafe,
                )
            elif decl_kind == "quot":
                if quot_kind < 0:
                    raise MalformedLine("quot record missing `kind`")
                builder.register_quotient(name, type_expr, level_names, quot_kind)
                return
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
            ind_type_id = builder.ref_dag_id(type_data.type_idx)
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
        return objects._EMPTY_LEVEL_NAMES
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
        ctor_type_id = builder.ref_dag_id(ctor.type_idx)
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
        rec_type_id = builder.ref_dag_id(rec.type_idx)
        rules = [
            objects.RecRule(
                ctor_name=builder.get_name(r.ctor_nidx),
                num_fields=r.num_fields,
                rhs=None,
                rhs_id=builder.ref_dag_id(r.rhs_eidx),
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



def _drain_hook(target, hook, n):
    """Feed any newly-registered declarations to ``hook``, returning ``(n, aborted)``."""
    decls = target.declarations
    total = len(decls)
    while n < total:
        if hook.on_declaration(decls[n]):
            return n, True
        n += 1
    return n, False


def _make_stream_driver(prescan):
    """Import-time factory generating both 256KB raw-buffer chunk-streaming loops
    (``_consume_stream`` for `EnvironmentBuilder.consume`, ``_prescan_stream``
    for `prescan_refcounts`) with zero per-chunk GC string allocations."""

    def _stream_lines(stream, target, hook=None):
        cursor = Cursor("")
        n = 0
        stop_on_decl = (not prescan) and (hook is not None)
        if not we_are_translated():
            tail = ""
            while True:
                chunk = stream.read(_STREAM_BUF_CAP)
                if not chunk:
                    if tail:
                        end = len(tail)
                        if end > 0 and tail[end - 1] == '\r':
                            end -= 1
                        cursor.reset(tail, 0, end)
                        if prescan:
                            _prescan_line(cursor, target)
                        else:
                            parse_cursor(cursor, target)
                            if hook is not None:
                                n, aborted = _drain_hook(target, hook, n)
                                if aborted:
                                    return
                    return
                if tail:
                    chunk = tail + chunk
                    tail = ""
                clen = len(chunk)
                last_nl = chunk.rfind('\n')
                if last_nl < 0:
                    tail = chunk
                    continue
                limit = last_nl + 1
                pos = 0
                while pos <= last_nl:
                    if prescan:
                        res = _prescan_chunk_fast_raw(chunk, pos, limit, target)
                    else:
                        res = _parse_chunk_fast_raw(
                            chunk, pos, limit, target, stop_on_decl,
                        )
                    if res >= 0:
                        pos = res
                    else:
                        pos = ~res
                        nl = chunk.find('\n', pos)
                        end = nl - 1 if nl > pos and chunk[nl - 1] == '\r' else nl
                        cursor.reset(chunk, pos, end)
                        if prescan:
                            _prescan_line_general(cursor, target)
                        else:
                            parse_cursor_general(cursor, target)
                        pos = nl + 1
                    if not prescan and hook is not None:
                        n, aborted = _drain_hook(target, hook, n)
                        if aborted:
                            return
                if pos < clen:
                    tail = chunk[pos:]
        fd = -1
        if isinstance(stream, streamio.DiskFile) and stream.signal_checker is None:
            fd = stream.fd
        cap = _STREAM_BUF_CAP
        buf = lltype.malloc(rffi.CCHARP.TO, cap, flavor='raw')
        rem = 0
        try:
            while True:
                avail = cap - rem
                if fd >= 0:
                    got = _raw_read_fd(fd, rffi.ptradd(buf, rem), avail)
                else:
                    chunk = stream.read(avail)
                    if not chunk:
                        got = 0
                    else:
                        assert chunk is not None
                        got = len(chunk)
                        if rem + got > cap:
                            if rem + got > _MAX_CAP:
                                raise MalformedLine("line buffer overflow")
                            new_cap = cap * 2
                            while new_cap < rem + got:
                                new_cap *= 2
                            buf = _grow_raw_buf(buf, rem, new_cap)
                            cap = new_cap
                        _copy_str_to_raw_buf(buf, rem, chunk)
                if got == 0:
                    if rem > 0:
                        end = rem
                        if _load_u8(buf, end - 1) == 13:
                            end -= 1
                        if prescan:
                            res = _prescan_chunk_fast_raw(buf, 0, end, target)
                            if res < 0:
                                tail = _slice_buf(buf, 0, end)
                                cursor.reset(tail, 0, end)
                                _prescan_line_general(cursor, target)
                        else:
                            res = _parse_chunk_fast_raw(
                                buf, 0, end, target, False,
                            )
                            if res < 0:
                                tail = _slice_buf(buf, 0, end)
                                cursor.reset(tail, 0, end)
                                parse_cursor_general(cursor, target)
                            if hook is not None:
                                n, aborted = _drain_hook(target, hook, n)
                                if aborted:
                                    return
                    return
                clen = rem + got
                last_nl = _rfind_nl(buf, rem, clen)
                if last_nl < 0:
                    if clen == cap:
                        buf = _grow_raw_buf(buf, clen, cap * 2)
                        cap *= 2
                    rem = clen
                    continue
                limit = last_nl + 1
                pos = 0
                while pos <= last_nl:
                    if prescan:
                        res = _prescan_chunk_fast_raw(buf, pos, limit, target)
                    else:
                        res = _parse_chunk_fast_raw(
                            buf, pos, limit, target, stop_on_decl,
                        )
                    if res >= 0:
                        pos = res
                    else:
                        pos = ~res
                        assert pos >= 0
                        nl_next = _find_nl(buf, pos, limit)
                        nl = nl_next - 1
                        end = nl
                        if end > pos and _load_u8(buf, end - 1) == 13:
                            end -= 1
                        line = _slice_buf(buf, pos, end)
                        cursor.reset(line, 0, len(line))
                        if prescan:
                            _prescan_line_general(cursor, target)
                        else:
                            parse_cursor_general(cursor, target)
                        pos = nl_next
                    if not prescan and hook is not None:
                        n, aborted = _drain_hook(target, hook, n)
                        if aborted:
                            return
                rem = clen - pos
                if rem > 0:
                    _move_raw_buf(buf, 0, pos, rem)
        finally:
            lltype.free(buf, flavor='raw')

    _stream_lines.__name__ = (
        "_prescan_stream" if prescan else "_consume_stream"
    )
    return _stream_lines


_consume_stream = _make_stream_driver(False)
_prescan_stream = _make_stream_driver(True)


_HAVE_FORK = hasattr(os, "fork")
_MIN_PARALLEL_PRESCAN_BYTES = 16 * 1024 * 1024
_MAX_PRESCAN_WORKERS = 4
_RC_U8_PTR = lltype.Ptr(_RC_U8_ARRAY)
_PRESCAN_STATUS_OK = 0
_PRESCAN_STATUS_EXPORT_ERR = 1
_PRESCAN_STATUS_FALLBACK = 2


def _pack_u64(v):
    lo = intmask(v & 0xFFFFFFFF)
    hi = intmask((v >> 32) & 0xFFFFFFFF) if _IS_64BIT else 0
    return _pack_u32(lo) + _pack_u32(hi)


def _unpack_u64(buf, pos):
    lo = _unpack_u32(buf, pos)
    if _IS_64BIT:
        return lo | (_unpack_u32(buf, pos + 4) << 32)
    return lo


def _prescan_fd_range(fd, start_off, end_off, target, cursor):
    """Prescan complete NDJSON lines in byte range ``[start_off, end_off)``
    of ``fd`` via ``pread`` (safe across forked workers sharing ``fd``)."""
    if start_off >= end_off:
        return
    cap = _STREAM_BUF_CAP
    buf = lltype.malloc(rffi.CCHARP.TO, cap, flavor='raw')
    off = start_off
    rem = 0
    try:
        while True:
            want = end_off - off
            if want > cap - rem:
                want = cap - rem
            if want > 0:
                got = rposix.raw_pread(fd, rffi.ptradd(buf, rem), want, off)
                off += got
            else:
                got = 0
            if got == 0:
                if rem > 0:
                    end = rem
                    if _load_u8(buf, end - 1) == 13:
                        end -= 1
                    res = _prescan_chunk_fast_raw(buf, 0, end, target)
                    if res < 0:
                        tail = _slice_buf(buf, 0, end)
                        cursor.reset(tail, 0, end)
                        _prescan_line_general(cursor, target)
                return
            clen = rem + got
            last_nl = _rfind_nl(buf, rem, clen)
            if last_nl < 0:
                if clen == cap:
                    if cap >= _MAX_CAP:
                        raise MalformedLine("line buffer overflow")
                    buf = _grow_raw_buf(buf, clen, cap * 2)
                    cap *= 2
                rem = clen
                continue
            limit = last_nl + 1
            pos = 0
            while pos <= last_nl:
                res = _prescan_chunk_fast_raw(buf, pos, limit, target)
                if res >= 0:
                    pos = res
                else:
                    pos = ~res
                    assert pos >= 0
                    nl_next = _find_nl(buf, pos, limit)
                    nl = nl_next - 1
                    end = nl
                    if end > pos and _load_u8(buf, end - 1) == 13:
                        end -= 1
                    line = _slice_buf(buf, pos, end)
                    cursor.reset(line, 0, len(line))
                    _prescan_line_general(cursor, target)
                    pos = nl_next
            rem = clen - pos
            if rem > 0:
                _move_raw_buf(buf, 0, pos, rem)
    finally:
        lltype.free(buf, flavor='raw')


def _find_line_splits(fd, body_start, total_end, nchunks):
    """Partition ``[body_start, total_end)`` into up to ``nchunks``
    newline-aligned byte slices ``(starts, ends)``."""
    if body_start >= total_end or nchunks <= 1:
        return [body_start], [total_end]
    span = total_end - body_start
    probe_cap = 65536
    probe = lltype.malloc(rffi.CCHARP.TO, probe_cap, flavor='raw')
    starts = []
    ends = []
    prev = body_start
    try:
        k = 1
        while k < nchunks:
            guess = body_start + (span * k) // nchunks
            k += 1
            if guess <= prev:
                continue
            p = guess
            split = total_end
            while p < total_end:
                want = total_end - p
                if want > probe_cap:
                    want = probe_cap
                got = rposix.raw_pread(fd, probe, want, p)
                if got <= 0:
                    break
                nxt = _find_nl(probe, 0, got)
                if nxt < got or _load_u8(probe, got - 1) == 10:
                    split = p + nxt
                    break
                p += got
            if split > prev:
                starts.append(prev)
                ends.append(split)
                prev = split
            if prev >= total_end:
                break
        if prev < total_end:
            starts.append(prev)
            ends.append(total_end)
    finally:
        lltype.free(probe, flavor='raw')
    return starts, ends


def _prescan_parallel(fd, body_start, total_end, size_hint, jobs):
    """Parallel refcount prescan over seekable ``fd`` using ``pread`` and
    per-worker ``MAP_SHARED`` byte tables merged via saturating byte add.

    Partitions the file into ``nworkers`` contiguous newline-aligned slices.
    Children scan the earlier slices (touching only the low prefix of the
    expression index range) while the parent scans the final slice directly
    into its own ``RefCountTable``, minimizing shared-buffer page faults and
    merge work.

    Returns a ``RefCountTable`` on success, raises ``MalformedLine`` if any
    slice encounters an ``ExportError``, or returns ``None`` if parallel setup
    fails / overflows ``size_hint`` (caller falls back to serial prescan).
    """
    nworkers = jobs if jobs < _MAX_PRESCAN_WORKERS else _MAX_PRESCAN_WORKERS
    if nworkers <= 1 or body_start >= total_end:
        return None
    starts, ends = _find_line_splits(fd, body_start, total_end, nworkers)
    nslices = len(starts)
    if nslices <= 1:
        return None
    nchildren = nslices - 1
    cap = size_hint if size_hint >= 64 else 64

    child_bufs = []
    pids = []
    res_rfds = []
    counts = None
    try:
        for _ in range(nchildren):
            raw_ptr = rposix.mmap_shared_anon(cap)
            if not raw_ptr:
                return None
            child_bufs.append(rffi.cast(_RC_U8_PTR, raw_ptr))

        forked = 0
        for w in range(nchildren):
            try:
                res_r, res_w = os.pipe()
            except OSError:
                break
            try:
                pid = os.fork()
            except OSError:
                rposix.close_quiet(res_r)
                rposix.close_quiet(res_w)
                break
            if pid == 0:
                status = _PRESCAN_STATUS_FALLBACK
                rc_len = 0
                try:
                    rposix.close_quiet(res_r)
                    for rfd in res_rfds:
                        rposix.close_quiet(rfd)
                    local_rc = RefCountTable.from_fixed_buffer(
                        child_bufs[w], cap,
                    )
                    cursor = Cursor("")
                    _prescan_fd_range(
                        fd, starts[w], ends[w], local_rc, cursor,
                    )
                    rc_len = local_rc.length
                    status = _PRESCAN_STATUS_OK
                except ExportError:
                    status = _PRESCAN_STATUS_EXPORT_ERR
                except _PrescanOverflow:
                    status = _PRESCAN_STATUS_FALLBACK
                except Exception:
                    status = _PRESCAN_STATUS_FALLBACK
                finally:
                    try:
                        rposix.write_all(
                            res_w, _pack_u32(status) + _pack_u64(rc_len),
                        )
                    except OSError:
                        pass
                    rposix.close_quiet(res_w)
                    os._exit(0)
            else:
                rposix.close_quiet(res_w)
                pids.append(pid)
                res_rfds.append(res_r)
                forked += 1

        counts = RefCountTable(cap)
        parent_status = _PRESCAN_STATUS_OK
        cursor = Cursor("")
        try:
            # Parent scans the final slice (and any slices whose fork failed).
            sidx = forked
            while sidx < nslices:
                _prescan_fd_range(
                    fd, starts[sidx], ends[sidx], counts, cursor,
                )
                sidx += 1
        except ExportError:
            parent_status = _PRESCAN_STATUS_EXPORT_ERR
        except OSError:
            parent_status = _PRESCAN_STATUS_FALLBACK

        child_lens = []
        any_export_err = parent_status == _PRESCAN_STATUS_EXPORT_ERR
        any_fallback = parent_status == _PRESCAN_STATUS_FALLBACK
        for i in range(len(pids)):
            rfd = res_rfds[i]
            res_rfds[i] = -1
            data = None
            try:
                data = rposix.read_exact(rfd, 12)
            except OSError:
                any_fallback = True
            finally:
                rposix.close_quiet(rfd)
            _, wstatus = rposix.waitpid(pids[i])
            pids[i] = -1
            if not (os.WIFEXITED(wstatus) and os.WEXITSTATUS(wstatus) == 0):
                any_fallback = True
                child_lens.append(0)
                continue
            if data is None:
                any_fallback = True
                child_lens.append(0)
                continue
            st = _unpack_u32(data, 0)
            clen = _unpack_u64(data, 4)
            if st == _PRESCAN_STATUS_EXPORT_ERR:
                any_export_err = True
                child_lens.append(0)
            elif st != _PRESCAN_STATUS_OK or clen < 0 or clen > cap:
                any_fallback = True
                child_lens.append(0)
            else:
                child_lens.append(clen)

        if any_export_err:
            counts.free()
            counts = None
            raise MalformedLine("prescan error")
        if any_fallback:
            counts.free()
            counts = None
            return None

        max_len = counts.length
        for clen in child_lens:
            if clen > max_len:
                max_len = clen
        if max_len > counts.cap:
            counts._grow(max_len)
        counts.length = max_len
        dst = counts.data
        for i in range(len(child_lens)):
            clen = child_lens[i]
            if clen > 0:
                _sat_add_u8(dst, child_bufs[i], clen)
        result = counts
        counts = None
        return result
    finally:
        for i in range(len(res_rfds)):
            if res_rfds[i] >= 0:
                rposix.close_quiet(res_rfds[i])
        for i in range(len(pids)):
            if pids[i] > 0:
                try:
                    rposix.waitpid(pids[i])
                except OSError:
                    pass
        for ptr in child_bufs:
            rposix.munmap_raw(rffi.cast(rffi.VOIDP, ptr), cap)
        if counts is not None:
            counts.free()


def prescan_refcounts(stream, size_hint=65536):
    """Scan an export stream (positioned after its metadata line) at raw-byte
    level and return a ``RefCountTable`` of parse-time expression reference
    counts."""
    counts = RefCountTable(size_hint)
    try:
        _prescan_stream(stream, counts)
        return counts
    except:
        counts.free()
        raise


def try_prescan_refcounts(
    stream, jobs=1, min_parallel_bytes=_MIN_PARALLEL_PRESCAN_BYTES,
):
    """
    Scan seekable ``stream`` once at raw-byte level to tally, per expression
    index, how many times the real parse will reference it, then rewind
    ``stream`` back to its starting offset.

    When ``jobs > 1`` on a POSIX ``DiskFile`` at least ``min_parallel_bytes``
    long, partitions the file at newline boundaries and scans slices in
    parallel via ``pread`` and ``MAP_SHARED`` tables before merging with
    saturating byte addition.

    Returns the ``RefCountTable``, or ``None`` if the stream is not seekable
    (e.g. a pipe, FIFO, or ``/dev/fd/N``) or if the metadata line or any
    record is malformed (the real pass will report the error).
    """
    try:
        start_pos = stream.tell()
        stream.seek(0, 2)
        total_end = stream.tell()
        file_size = total_end - start_pos
        stream.seek(start_pos, 0)
    except OSError:
        return None
    est = intmask(file_size // 50) + 1024
    size_hint = est if est > 4096 else 4096
    counts = None
    try:
        validate_export_metadata(stream)
        body_start = stream.tell()
        if (jobs > 1
                and _HAVE_FORK
                and rposix.HAVE_MMAP_SHARED
                and file_size >= min_parallel_bytes
                and isinstance(stream, streamio.DiskFile)
                and stream.signal_checker is None):
            counts = _prescan_parallel(
                stream.fd, body_start, total_end, size_hint, jobs,
            )
            if counts is None:
                stream.seek(body_start, 0)
        if counts is None:
            counts = prescan_refcounts(stream, size_hint)
    except ExportError:
        if counts is not None:
            counts.free()
        # Any malformed line makes the scan's counts unusable; fall
        # back to the unpruned path and let the real parse surface the
        # error (it is the authority on both checking and reporting).
        counts = None
    try:
        stream.seek(start_pos, 0)
    except:
        if counts is not None:
            counts.free()
        raise
    return counts


_U32_PTR = lltype.Ptr(_U32_ARRAY)


class ParallelDagPreparse(object):
    """Result of parallel `.ndjson` pre-parsing into a `MAP_SHARED`
    `FlatDAG.nodes` array plus per-slice remainder byte buffers."""

    _attrs_ = [
        'refcount', 'nodes_ptr', 'nodes_cap', 'nodes_mmap_bytes',
        'rem_bufs', 'rem_lens', 'rem_caps',
        'name_nodes_ptr', 'names_cap', 'name_nodes_mmap_bytes',
        'str_bufs', 'str_caps',
    ]

    def __init__(
        self, refcount, nodes_ptr, nodes_cap, nodes_mmap_bytes,
        rem_bufs, rem_lens, rem_caps,
        name_nodes_ptr, names_cap, name_nodes_mmap_bytes,
        str_bufs, str_caps,
    ):
        self.refcount = refcount
        self.nodes_ptr = nodes_ptr
        self.nodes_cap = nodes_cap
        self.nodes_mmap_bytes = nodes_mmap_bytes
        self.rem_bufs = rem_bufs
        self.rem_lens = rem_lens
        self.rem_caps = rem_caps
        self.name_nodes_ptr = name_nodes_ptr
        self.names_cap = names_cap
        self.name_nodes_mmap_bytes = name_nodes_mmap_bytes
        self.str_bufs = str_bufs
        self.str_caps = str_caps

    def take_dag(self, names, levels):
        dag = objects.FlatDAG.from_mmap_nodes(
            self.nodes_ptr, self.nodes_cap, self.nodes_mmap_bytes,
            names, levels,
        )
        self.nodes_ptr = lltype.nullptr(_U32_ARRAY)
        self.nodes_mmap_bytes = 0
        return dag

    def take_flat_names(self):
        fn = objects.FlatNames.from_mmap(
            self.name_nodes_ptr, self.names_cap, self.name_nodes_mmap_bytes,
            self.str_bufs, self.str_caps,
        )
        self.name_nodes_ptr = lltype.nullptr(_U32_ARRAY)
        self.name_nodes_mmap_bytes = 0
        self.str_bufs = []
        self.str_caps = []
        return fn

    def release_rem(self, idx):
        ptr = self.rem_bufs[idx]
        cap = self.rem_caps[idx]
        if ptr:
            rposix.munmap_raw(rffi.cast(rffi.VOIDP, ptr), cap)
            self.rem_bufs[idx] = lltype.nullptr(rffi.CCHARP.TO)
            self.rem_caps[idx] = 0
            self.rem_lens[idx] = 0

    def free(self):
        for i in range(len(self.rem_bufs)):
            self.release_rem(i)
        if self.nodes_ptr and self.nodes_mmap_bytes > 0:
            rposix.munmap_raw(
                rffi.cast(rffi.VOIDP, self.nodes_ptr), self.nodes_mmap_bytes,
            )
            self.nodes_ptr = lltype.nullptr(_U32_ARRAY)
            self.nodes_mmap_bytes = 0
        if self.name_nodes_ptr and self.name_nodes_mmap_bytes > 0:
            rposix.munmap_raw(
                rffi.cast(rffi.VOIDP, self.name_nodes_ptr),
                self.name_nodes_mmap_bytes,
            )
            self.name_nodes_ptr = lltype.nullptr(_U32_ARRAY)
            self.name_nodes_mmap_bytes = 0
        for i in range(len(self.str_bufs)):
            ptr = self.str_bufs[i]
            if ptr:
                rposix.munmap_raw(rffi.cast(rffi.VOIDP, ptr), self.str_caps[i])
        self.str_bufs = []
        self.str_caps = []
        if self.refcount is not None:
            self.refcount.free()
            self.refcount = None


def _prescan_dag_fd_range(fd, start_off, end_off, target, cursor):
    """Parallel worker scan of `[start_off, end_off)` in ``fd``: writes
    `App`/`lam`/`forallE`/`bvar`/`sort`/`const0`/`const1` directly into
    `target.nodes`, tallies refcounts into `target`, and copies all other
    lines verbatim into `target.rem_buf`."""
    if start_off >= end_off:
        return
    cap = _STREAM_BUF_CAP
    buf = lltype.malloc(rffi.CCHARP.TO, cap, flavor='raw')
    off = start_off
    rem = 0
    try:
        while True:
            want = end_off - off
            if want > cap - rem:
                want = cap - rem
            if want > 0:
                got = rposix.raw_pread(fd, rffi.ptradd(buf, rem), want, off)
                off += got
            else:
                got = 0
            if got == 0:
                if rem > 0:
                    end = rem
                    if _load_u8(buf, end - 1) == 13:
                        end -= 1
                    res = _prescan_dag_chunk_fast_raw(buf, 0, end, target)
                    if res < 0:
                        tail = _slice_buf(buf, 0, end)
                        cursor.reset(tail, 0, end)
                        _prescan_line_general(cursor, target)
                        target.append_rem_nl_raw(buf, 0, end)
                return
            clen = rem + got
            last_nl = _rfind_nl(buf, rem, clen)
            if last_nl < 0:
                if clen == cap:
                    if cap >= _MAX_CAP:
                        raise MalformedLine("line buffer overflow")
                    buf = _grow_raw_buf(buf, clen, cap * 2)
                    cap *= 2
                rem = clen
                continue
            limit = last_nl + 1
            pos = 0
            while pos <= last_nl:
                res = _prescan_dag_chunk_fast_raw(buf, pos, limit, target)
                if res >= 0:
                    pos = res
                else:
                    pos = ~res
                    assert pos >= 0
                    nl_next = _find_nl(buf, pos, limit)
                    nl = nl_next - 1
                    end = nl
                    if end > pos and _load_u8(buf, end - 1) == 13:
                        end -= 1
                    line = _slice_buf(buf, pos, end)
                    cursor.reset(line, 0, len(line))
                    _prescan_line_general(cursor, target)
                    target.append_rem_raw(buf, pos, nl_next)
                    pos = nl_next
            rem = clen - pos
            if rem > 0:
                _move_raw_buf(buf, 0, pos, rem)
    finally:
        lltype.free(buf, flavor='raw')


def _prescan_dag_parallel(fd, body_start, total_end, size_hint, dag_cap, jobs):
    """Fused parallel refcount prescan + `MAP_SHARED` `FlatDAG.nodes`
    population over seekable ``fd``. Returns `ParallelDagPreparse` or `None`
    on fallback."""
    nworkers = jobs if jobs < _MAX_PRESCAN_WORKERS else _MAX_PRESCAN_WORKERS
    if nworkers <= 1 or body_start >= total_end:
        return None
    starts, ends = _find_line_splits(fd, body_start, total_end, nworkers)
    nslices = len(starts)
    if nslices <= 1:
        return None
    nchildren = nslices - 1
    cap = size_hint if size_hint >= 64 else 64
    nodes_mmap_bytes = dag_cap * 3 * rffi.sizeof(rffi.UINT)
    nodes_raw = rposix.mmap_shared_anon(nodes_mmap_bytes)
    if not nodes_raw:
        return None
    nodes_ptr = rffi.cast(_U32_PTR, nodes_raw)

    total_bytes = total_end - body_start
    names_cap = (total_bytes // 120) + 4096
    name_nodes_mmap_bytes = names_cap * 3 * rffi.sizeof(rffi.UINT)
    name_nodes_raw = rposix.mmap_shared_anon(name_nodes_mmap_bytes)
    if not name_nodes_raw:
        rposix.munmap_raw(rffi.cast(rffi.VOIDP, nodes_ptr), nodes_mmap_bytes)
        return None
    name_nodes_ptr = rffi.cast(_U32_PTR, name_nodes_raw)

    child_rc_bufs = []
    rem_bufs = []
    rem_caps = []
    rem_lens = [0] * nslices
    str_bufs = []
    str_caps = []
    pids = []
    res_rfds = []
    counts = None
    ok_result = None
    try:
        for _ in range(nchildren):
            raw_ptr = rposix.mmap_shared_anon(cap)
            if not raw_ptr:
                return None
            child_rc_bufs.append(rffi.cast(_RC_U8_PTR, raw_ptr))
        for w in range(nslices):
            slen = ends[w] - starts[w]
            rcap = (slen >> 2) + 65536
            if rcap < 65536:
                rcap = 65536
            rptr = rposix.mmap_shared_anon(rcap)
            if not rptr:
                return None
            rem_bufs.append(rffi.cast(rffi.CCHARP, rptr))
            rem_caps.append(rcap)
            scap = (slen // 10) + 65536
            if scap < 65536:
                scap = 65536
            sptr = rposix.mmap_shared_anon(scap)
            if not sptr:
                return None
            str_bufs.append(rffi.cast(rffi.CCHARP, sptr))
            str_caps.append(scap)

        forked = 0
        for w in range(nchildren):
            try:
                res_r, res_w = os.pipe()
            except OSError:
                break
            try:
                pid = os.fork()
            except OSError:
                rposix.close_quiet(res_r)
                rposix.close_quiet(res_w)
                break
            if pid == 0:
                status = _PRESCAN_STATUS_FALLBACK
                rc_len = 0
                r_len = 0
                try:
                    rposix.close_quiet(res_r)
                    for rfd in res_rfds:
                        rposix.close_quiet(rfd)
                    local_target = ParallelDagTarget.create(
                        child_rc_bufs[w], cap,
                        nodes_ptr, dag_cap,
                        rem_bufs[w], rem_caps[w],
                        name_nodes_ptr, names_cap,
                        str_bufs[w], str_caps[w], w,
                    )
                    cursor = Cursor("")
                    _prescan_dag_fd_range(
                        fd, starts[w], ends[w], local_target, cursor,
                    )
                    rc_len = local_target.length
                    r_len = local_target.rem_len
                    status = _PRESCAN_STATUS_OK
                except ExportError:
                    status = _PRESCAN_STATUS_EXPORT_ERR
                except _PrescanOverflow:
                    status = _PRESCAN_STATUS_FALLBACK
                except Exception:
                    status = _PRESCAN_STATUS_FALLBACK
                finally:
                    try:
                        rposix.write_all(
                            res_w,
                            _pack_u32(status) + _pack_u64(rc_len) + _pack_u64(r_len),
                        )
                    except OSError:
                        pass
                    rposix.close_quiet(res_w)
                    os._exit(0)
            else:
                rposix.close_quiet(res_w)
                pids.append(pid)
                res_rfds.append(res_r)
                forked += 1

        counts = RefCountTable(cap)
        parent_status = _PRESCAN_STATUS_OK
        cursor = Cursor("")
        try:
            sidx = forked
            while sidx < nslices:
                ptarget = ParallelDagTarget.create(
                    counts.data, counts.cap,
                    nodes_ptr, dag_cap,
                    rem_bufs[sidx], rem_caps[sidx],
                    name_nodes_ptr, names_cap,
                    str_bufs[sidx], str_caps[sidx], sidx,
                )
                ptarget.length = counts.length
                ptarget._fixed = False
                _prescan_dag_fd_range(
                    fd, starts[sidx], ends[sidx], ptarget, cursor,
                )
                counts.data = ptarget.data
                counts.length = ptarget.length
                counts.cap = ptarget.cap
                rem_lens[sidx] = ptarget.rem_len
                sidx += 1
        except ExportError:
            parent_status = _PRESCAN_STATUS_EXPORT_ERR
        except _PrescanOverflow:
            parent_status = _PRESCAN_STATUS_FALLBACK
        except OSError:
            parent_status = _PRESCAN_STATUS_FALLBACK

        child_lens = []
        any_export_err = parent_status == _PRESCAN_STATUS_EXPORT_ERR
        any_fallback = parent_status == _PRESCAN_STATUS_FALLBACK
        for i in range(len(pids)):
            rfd = res_rfds[i]
            res_rfds[i] = -1
            data = None
            try:
                data = rposix.read_exact(rfd, 20)
            except OSError:
                any_fallback = True
            finally:
                rposix.close_quiet(rfd)
            _, wstatus = rposix.waitpid(pids[i])
            pids[i] = -1
            if not (os.WIFEXITED(wstatus) and os.WEXITSTATUS(wstatus) == 0):
                any_fallback = True
                child_lens.append(0)
                continue
            if data is None:
                any_fallback = True
                child_lens.append(0)
                continue
            st = _unpack_u32(data, 0)
            clen = _unpack_u64(data, 4)
            rlen = _unpack_u64(data, 12)
            if st == _PRESCAN_STATUS_EXPORT_ERR:
                any_export_err = True
                child_lens.append(0)
            elif (st != _PRESCAN_STATUS_OK or clen < 0 or clen > cap
                  or rlen < 0 or rlen > rem_caps[i]):
                any_fallback = True
                child_lens.append(0)
            else:
                child_lens.append(clen)
                rem_lens[i] = rlen

        if any_export_err:
            raise MalformedLine("prescan error")
        if any_fallback:
            return None

        max_len = counts.length
        for clen in child_lens:
            if clen > max_len:
                max_len = clen
        if max_len > counts.cap:
            counts._grow(max_len)
        counts.length = max_len
        dst = counts.data
        for i in range(len(child_lens)):
            clen = child_lens[i]
            if clen > 0:
                _sat_add_u8(dst, child_rc_bufs[i], clen)

        ok_result = ParallelDagPreparse(
            counts, nodes_ptr, dag_cap, nodes_mmap_bytes,
            rem_bufs, rem_lens, rem_caps,
            name_nodes_ptr, names_cap, name_nodes_mmap_bytes,
            str_bufs, str_caps,
        )
        counts = None
        nodes_ptr = lltype.nullptr(_U32_ARRAY)
        nodes_mmap_bytes = 0
        rem_bufs = []
        rem_caps = []
        name_nodes_ptr = lltype.nullptr(_U32_ARRAY)
        name_nodes_mmap_bytes = 0
        str_bufs = []
        str_caps = []
        return ok_result
    finally:
        for i in range(len(res_rfds)):
            if res_rfds[i] >= 0:
                rposix.close_quiet(res_rfds[i])
        for i in range(len(pids)):
            if pids[i] > 0:
                try:
                    rposix.waitpid(pids[i])
                except OSError:
                    pass
        for ptr in child_rc_bufs:
            rposix.munmap_raw(rffi.cast(rffi.VOIDP, ptr), cap)
        for i in range(len(rem_bufs)):
            if rem_bufs[i]:
                rposix.munmap_raw(rffi.cast(rffi.VOIDP, rem_bufs[i]), rem_caps[i])
        for i in range(len(str_bufs)):
            if str_bufs[i]:
                rposix.munmap_raw(rffi.cast(rffi.VOIDP, str_bufs[i]), str_caps[i])
        if nodes_ptr and nodes_mmap_bytes > 0:
            rposix.munmap_raw(rffi.cast(rffi.VOIDP, nodes_ptr), nodes_mmap_bytes)
        if name_nodes_ptr and name_nodes_mmap_bytes > 0:
            rposix.munmap_raw(
                rffi.cast(rffi.VOIDP, name_nodes_ptr), name_nodes_mmap_bytes,
            )
        if counts is not None:
            counts.free()


def try_prescan_dag(
    stream, jobs=1, min_parallel_bytes=_MIN_PARALLEL_PRESCAN_BYTES,
):
    """Fused parallel refcount prescan + `MAP_SHARED` `FlatDAG.nodes` parse
    when ``jobs > 1`` on a seekable POSIX `DiskFile`. Returns a
    `ParallelDagPreparse` (with ``stream`` rewound) or `None` to fall back."""
    if (jobs <= 1
            or not _HAVE_FORK
            or not rposix.HAVE_MMAP_SHARED
            or not isinstance(stream, streamio.DiskFile)
            or stream.signal_checker is not None):
        return None
    try:
        start_pos = stream.tell()
        stream.seek(0, 2)
        total_end = stream.tell()
        file_size = total_end - start_pos
        stream.seek(start_pos, 0)
    except OSError:
        return None
    if file_size < min_parallel_bytes:
        return None
    est = intmask(file_size // 50) + 1024
    size_hint = est if est > 4096 else 4096
    dag_cap = intmask(file_size // 28) + 4096
    if dag_cap < size_hint:
        dag_cap = size_hint
    preparse = None
    try:
        validate_export_metadata(stream)
        body_start = stream.tell()
        preparse = _prescan_dag_parallel(
            stream.fd, body_start, total_end, size_hint, dag_cap, jobs,
        )
    except ExportError:
        if preparse is not None:
            preparse.free()
        preparse = None
    try:
        stream.seek(start_pos, 0)
    except:
        if preparse is not None:
            preparse.free()
        raise
    return preparse
