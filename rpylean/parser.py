"""
Public lean4export NDJSON parser facade (`EnvironmentBuilder`, `DeclarationHook`,
and entry points).

See https://ammkrn.github.io/type_checking_in_lean4/export_format.html

Implementation is split across `rpylean._parser`:
  - `_parser._general`:  ``rjson.Cursor`` NDJSON record decoder
  - `_parser._swar`:     SWAR fast-path scanner & compact parsers
  - `_parser._stream`:   256 KB raw-buffer chunk-streaming drivers
  - `_parser._prescan`:  refcount prescanner
  - `_parser._refcount`: unmanaged refcount & parallel DAG target tables
  - `_parser._parallel`: parallel ``fork()``/``MAP_SHARED`` prescan & DAG preparse
"""

from __future__ import print_function

from StringIO import StringIO
from textwrap import dedent

from rpython.rlib.objectmodel import newlist_hint, not_rpython
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects import _dag, _exprs
from rpylean import objects
from rpylean._parser._general import (  # noqa: F401
    EXPORT_VERSION,
    _parse_metadata_version,
    parse_cursor,
    parse_cursor_general,
    validate_export_metadata,
)
from rpylean._parser._parallel import (  # noqa: F401
    ParallelDagPreparse,
    prescan_refcounts,
    try_prescan_dag,
    try_prescan_refcounts,
)
from rpylean._parser._refcount import (
    RefCountTable,
    _SCAN_SCAFFOLD,
    _bad_index,
    _get_level,
    _get_name,
    _register_at,
)
from rpylean._parser._stream import _consume_stream, _drain_hook
from rpylean._parser._swar import (  # noqa: F401
    _find_nl,
    _parse_chunk_fast,
    _parse_chunk_fast_dag_raw,
    _prescan_chunk_fast,
    _read_uint,
    _skip_uint,
)
from rpylean._rlib.rjson import Cursor
from rpylean._rlib.rraw import load_u8 as _load_u8, slice_buf as _slice_buf
from rpylean.environment import NO_GROUP, DeclarationHook, Environment
from rpylean.exceptions import ExportVersionError, UnknownQuotient


# ---- EnvironmentBuilder & public entry points ----------------------------
# `DeclarationHook` is defined in `rpylean.environment` and re-exported here.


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
            except _dag.OutOfOrderDAG:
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
        if self.dag is not None:
            self.dag.finish_compacting()
        self._refcount = None
        self.exprs = []
        self.names = []
        self.levels = []
        self.declarations = []
        self.dag = None
        self.flat_names = None

    def set_refcount(
        self, counts, use_dag=False, compact_proofs=False,
        scratch_threshold=_dag.DAG_SCRATCH_RESET_THRESHOLD,
        parallel_compact=False,
    ):
        """Attach pre-scanned reference counts and pre-size the expr/name pools.

        When ``use_dag`` is True, expressions are stored directly in a compact
        unmanaged `FlatDAG` (12 bytes/node, zero GC `Expr` allocations during
        parsing) instead of `self.exprs`. When ``compact_proofs`` is also True,
        `FlatDAG` uses a two-slab layout that promotes persistent declaration
        subgraphs into a permanent live slab and reclaims checked proof terms.
        """
        self._refcount = counts
        n = counts.length
        if len(self.names) == 1 and n > 16384:
            nhint = n >> 4
            names = newlist_hint(nhint if nhint >= 1024 else 1024)
            names.append(objects.Name.ANONYMOUS)
            self.names = names
        if use_dag and len(self.exprs) == 0:
            if compact_proofs and (
                n >= _dag.DAG_COMPACT_MIN_NODES
                or scratch_threshold < _dag.DAG_SCRATCH_RESET_THRESHOLD
            ):
                eff_threshold = scratch_threshold
                if (parallel_compact
                        and eff_threshold == _dag.DAG_SCRATCH_RESET_THRESHOLD):
                    eff_threshold = _dag.DAG_PARALLEL_SCRATCH_RESET_THRESHOLD
                dag = _dag.FlatDAG.new_compacting(
                    n, self.names, self.levels,
                    scratch_threshold=eff_threshold,
                )
            else:
                dag = _dag.FlatDAG(n if n > 0 else 16, self.names, self.levels)
            fn = _dag.FlatNames(n >> 4 if n > 512 else 64)
            dag.flat_names = fn
            self.flat_names = fn
            self.dag = dag
            self.env.set_dag(dag)
            return
        cur_len = len(self.exprs)
        if cur_len == 0 and n > 0:
            self.exprs = [None] * n
        elif cur_len < n:
            self.exprs.extend([None] * (n - cur_len))
        elif cur_len > n:
            counts.ensure(cur_len - 1)

    def ref_dag_id(self, eidx):
        """Validate ``eidx`` in `self.dag`, decrement its parse-time refcount
        when compacting, and return its current `FlatDAG` node ID."""
        dag = self.dag
        assert dag is not None
        if dag.preparsed and eidx >= dag.prop_hi:
            counts = self._refcount
            assert counts is not None
            try:
                dag.propagate_up_to(eidx, counts.data, counts.length)
            except _dag.OutOfOrderDAG:
                raise _bad_index("expr", eidx)
        nid = dag.resolve_nid(eidx)
        if not dag.has_node(nid):
            raise _bad_index("expr", eidx)
        if dag.compacting and eidx >= dag.scratch_ie_base:
            counts = self._refcount
            if counts is not None and r_uint(eidx) < r_uint(counts.length):
                c = rffi.cast(lltype.Signed, counts.data[eidx])
                if 0 < c < 255:
                    counts.data[eidx] = rffi.cast(rffi.UCHAR, c - 1)
        return nid

    def ref_live_dag_id(self, eidx):
        """Validate ``eidx`` in `self.dag` and promote its reachable subgraph
        into the permanent live slab (no-op when not compacting)."""
        nid = self.ref_dag_id(eidx)
        dag = self.dag
        assert dag is not None
        return dag.promote(nid)

    def maybe_reset_dag_scratch(self, release_all=False):
        """Reclaim checked proof-only scratch nodes when the scratch window
        exceeds its reset threshold."""
        dag = self.dag
        if dag is not None and dag.compacting:
            if dag.scratch_hi - dag.scratch_ie_base >= dag.scratch_threshold:
                counts = self._refcount
                assert counts is not None
                dag.reset_scratch(counts.data, counts.length, release_all=release_all)

    def _dag_sbit(self, eidx):
        counts = self._refcount
        if counts is not None and eidx < counts.length:
            c = rffi.cast(lltype.Signed, counts.data[eidx])
            if c == 0:
                return -1
            return 0 if c == 1 else _dag.DAG_SHARED_BIT
        if counts is not None:
            return -1
        return _dag.DAG_SHARED_BIT

    def _expr_sbit(self, eidx):
        counts = self._refcount
        if counts is None or self._scanning:
            return _exprs._SHARED_BIT
        if r_uint(eidx) < r_uint(counts.length):
            c = rffi.cast(lltype.Signed, counts.data[eidx])
            if c == 0:
                return -1
            return 0 if c == 1 else _exprs._SHARED_BIT
        return -1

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
            return dag.materialize(self.ref_dag_id(eidx))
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
        self.env.set_dag(dag)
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
        counts = self._refcount
        if counts is not None:
            if eidx >= counts.length:
                return
            if rffi.cast(lltype.Signed, counts.data[eidx]) == 0:
                return
        exprs = self.exprs
        if eidx < len(exprs):
            exprs[eidx] = expr
        elif eidx == len(exprs):
            exprs.append(expr)
        else:
            _register_at(exprs, eidx, expr, None)

    def register_level(self, uidx, level):
        _register_at(self.levels, uidx, level, objects.LEVEL_ZERO)

    def register_quotient(self, name, type, levels, kind, type_id=-1):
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
            name.quotient(type=type, kind=kind, levels=levels, type_id=type_id),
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
