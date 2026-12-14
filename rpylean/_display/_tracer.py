"""
Reduction and def_eq tracing hooks for `Environment`.
"""

from rpylean._display._pretty import (
    _EMPTY_CONSTANTS,
    _NO_MARK,
    _ExprFormatter,
    _tokens_from_format,
    expr_tokens,
)
from rpylean._display._tokens import TRACE
from rpylean.objects import name_dict

KLIKE_FIRED = 0
KLIKE_BAIL_HEAD = 1
KLIKE_BAIL_MUTUAL = 2
KLIKE_BAIL_CTORS = 3
KLIKE_BAIL_DEFEQ = 4


class Tracer(object):
    """
    No-op tracer.

    Override any hook to observe the reduction loop. Hot call sites gate
    on `self.recording` (and `self.writes` when term export is needed) so
    the default `Tracer` incurs only a predicted-not-taken flag check.
    """

    KLIKE_FIRED = KLIKE_FIRED
    KLIKE_BAIL_HEAD = KLIKE_BAIL_HEAD
    KLIKE_BAIL_MUTUAL = KLIKE_BAIL_MUTUAL
    KLIKE_BAIL_CTORS = KLIKE_BAIL_CTORS
    KLIKE_BAIL_DEFEQ = KLIKE_BAIL_DEFEQ

    _attrs_ = ['_writer', '_depth', 'recording', 'writes', 'writes_dag']

    def __init__(self, writer=None):
        self._writer = writer
        self._depth = 0
        # Whether this tracer renders terms (a stream is attached).
        # A counting-only tracer must not be handed rendered terms: the
        # kernel would have to export both sides of every comparison
        # just to be counted.
        self.writes = False
        # Whether this tracer accepts direct `FlatDAG` nodes (`enter_dag` /
        # `whnf_step_dag`) instead of materialized `Expr` ASTs.
        self.writes_dag = False
        # Whether this tracer records anything. The hottest call sites
        # (arena probes, whnf steps, the def_eq prologue) fire billions
        # of times per heavy declaration; a virtual call into an empty
        # method is not free at that volume, so they gate on this flag
        # instead of relying on the empty bodies being inlined away.
        self.recording = False

    def reset_decl(self):
        """Called at the end of each declaration check to unwind any open
        trace depth or argument-check frames left by an exception."""

    def census(self, nrecs, nleaves, inst, shift, bind, eqv, neq, failed):
        """Called as a `KernelChecker` session ends, with the sizes its tables
        reached for that declaration."""

    def phase(self, phase):
        """Called by the `KernelChecker` as a phase of a declaration's check
        ends; a counting tracer attributes the def_eq calls since the
        previous phase to it."""

    def begin_argcheck(self):
        """Called before an argument check, to bracket its def_eq calls."""

    def end_argcheck(self, head, index):
        """Called after the check of argument ``index`` of an application
        of ``head``, closing the bracket `begin_argcheck` opened."""

    def counted_enter(self):
        """`enter` without the terms, for a tracer that only counts."""

    def counted_result(self, result):
        """`result` without rendering, for a tracer that only counts."""
        return result

    def counted_whnf_step(self):
        """`whnf_step` without exporting the term, for a counting-only tracer."""

    def enter(self, expr1, expr2, declarations):
        """Called when entering a def_eq comparison."""

    def enter_dag(self, dag, nid1, nid2, declarations):
        """Called when entering a def_eq comparison (direct `FlatDAG` form)."""

    def result(self, value):
        """Called when leaving a def_eq comparison. Returns the value."""
        return value

    def whnf_step(self, expr, declarations):
        """Called for each form encountered during WHNF reduction.

        Invoked once per iteration of the reduction loop, including for the
        initial expression and the final form returned as the WHNF.
        """

    def whnf_step_dag(self, dag, nid, declarations):
        """Called for each form encountered during WHNF reduction
        (direct `FlatDAG` form)."""

    def iota(self, recursor_name):
        """Called when a recursor's iota rule fires on a constructor.

        ``recursor_name`` is the recursor's ``Name`` (e.g. `Nat.rec`).
        """

    def beta(self):
        """Called when a beta-redex `(fun ... ↦ ...) arg` is reduced."""

    def delta(self, const_name):
        """Called when a constant `c` is delta-unfolded to its definition."""

    def nat_reduce(self, op_name):
        """Called when the native nat reducer fires on a binary op.

        ``op_name`` is the kernel-op ``Name`` (e.g. `Nat.add`).
        """

    def eqv_hit(self):
        """Called when def_eq resolves via the equivalence union-find."""

    def pi_hit(self):
        """Called when def_eq resolves via proof irrelevance."""

    def identity_hit(self):
        """Called when def_eq resolves via `expr1 is expr2` at entry."""

    def klike(self, kind):
        """Called on K-like reduction fire or bail (see `KLIKE_*`)."""

    def print_summary(self, writer):
        """Called by the progress signal handler (and end-of-run with
        ``--stats``) to dump whatever rolling counters the tracer holds.
        No-op by default; `StreamTracer` overrides to dump def_eq, whnf,
        beta, iota, delta, and table-census counts.
        """


class StreamTracer(Tracer):
    """
    Tracer that counts everything and (when ``writer`` is non-None) writes
    indented def_eq comparisons to that stream.

    Pass ``writer=None`` to suppress stream output and just collect stats.
    The counters are always live so callers can read them out via
    `print_summary` at the end of a run.
    """

    _attrs_ = [
        '_pending_newline',
        'def_eq_count', 'whnf_step_count', 'beta_count',
        'iota_by_name', 'delta_by_name', 'nat_reduce_by_name',
        'eqv_hit_count', 'pi_hit_count', 'false_count',
        'identity_hit_count', 'klike_counts',
        'table_max', 'phases', '_phase_mark',
        'argchecks', '_arg_marks',
    ]

    def __init__(self, writer=None):
        Tracer.__init__(self, writer)
        self.recording = True
        self.writes = writer is not None
        self.writes_dag = writer is not None
        self._pending_newline = False
        # Largest per-declaration table sizes seen: records, leaves,
        # instantiate / shift / bind memos, eqv, neq, failed.
        self.table_max = [0] * 8
        self.phases = {}
        self._phase_mark = 0
        self.argchecks = {}
        self._arg_marks = []
        self.def_eq_count = 0
        self.whnf_step_count = 0
        self.beta_count = 0
        self.iota_by_name = name_dict()
        self.delta_by_name = name_dict()
        self.nat_reduce_by_name = name_dict()
        self.eqv_hit_count = 0
        self.pi_hit_count = 0
        self.false_count = 0
        self.identity_hit_count = 0
        self.klike_counts = [0] * 5

    def reset_decl(self):
        if self._writer is not None:
            self._flush_pending()
        self._depth = 0
        if self._arg_marks:
            del self._arg_marks[:]

    def _flush_pending(self):
        if self._pending_newline:
            self._writer.write_plain("\n")
            self._pending_newline = False

    def _write_def_eq_tokens(self, tokens1, tokens2):
        self._flush_pending()
        indent = "  " * self._depth
        self._writer.write_plain(indent)
        self._writer.write([TRACE.emit("def_eq")])
        self._writer.write_plain(" ")
        self._writer.write(tokens1)
        self._writer.write_plain(" ≟ ")
        self._writer.write(tokens2)
        self._pending_newline = True
        self._depth += 1

    def _write_whnf_tokens(self, tokens):
        self._flush_pending()
        indent = "  " * self._depth
        self._writer.write_plain(indent)
        self._writer.write([TRACE.emit("whnf")])
        self._writer.write_plain(" ")
        self._writer.write(tokens)
        self._writer.write_plain("\n")

    def enter(self, expr1, expr2, declarations):
        self.def_eq_count += 1
        if self._writer is None:
            return
        self._write_def_eq_tokens(
            expr_tokens(expr1, declarations),
            expr_tokens(expr2, declarations),
        )

    def enter_dag(self, dag, nid1, nid2, declarations):
        self.def_eq_count += 1
        if self._writer is None:
            return
        self._write_def_eq_tokens(
            _dag_expr_tokens(dag, nid1, declarations),
            _dag_expr_tokens(dag, nid2, declarations),
        )

    def counted_enter(self):
        self.def_eq_count += 1

    def counted_result(self, value):
        if not value:
            self.false_count += 1
        return value

    def counted_whnf_step(self):
        self.whnf_step_count += 1

    def result(self, value):
        if not value:
            self.false_count += 1
        if self._writer is None:
            return value
        if self._depth > 0:
            self._depth -= 1
        mark = " ✓" if value else " ✗"
        if self._pending_newline:
            self._writer.write_plain(mark + "\n")
            self._pending_newline = False
        else:
            indent = "  " * self._depth
            self._writer.write_plain("%s%s\n" % (indent, mark.lstrip()))
        return value

    def whnf_step(self, expr, declarations):
        self.whnf_step_count += 1
        if self._writer is None:
            return
        self._write_whnf_tokens(expr_tokens(expr, declarations))

    def whnf_step_dag(self, dag, nid, declarations):
        self.whnf_step_count += 1
        if self._writer is None:
            return
        self._write_whnf_tokens(_dag_expr_tokens(dag, nid, declarations))

    def _inc_name(self, counts, name):
        counts[name] = counts.get(name, 0) + 1

    def iota(self, recursor_name):
        self._inc_name(self.iota_by_name, recursor_name)

    def beta(self):
        self.beta_count += 1

    def delta(self, const_name):
        self._inc_name(self.delta_by_name, const_name)

    def nat_reduce(self, op_name):
        self._inc_name(self.nat_reduce_by_name, op_name)

    def eqv_hit(self):
        self.eqv_hit_count += 1

    def pi_hit(self):
        self.pi_hit_count += 1

    def identity_hit(self):
        self.identity_hit_count += 1

    def klike(self, kind):
        self.klike_counts[kind] += 1

    def census(self, nrecs, nleaves, inst, shift, bind, eqv, neq, failed):
        tm = self.table_max
        vals = [nrecs, nleaves, inst, shift, bind, eqv, neq, failed]
        for i in range(8):
            if vals[i] > tm[i]:
                tm[i] = vals[i]

    def begin_argcheck(self):
        self._arg_marks.append(self.def_eq_count)

    def end_argcheck(self, head, index):
        mark = self._arg_marks.pop() if self._arg_marks else self.def_eq_count
        key = "%s #%d" % (head, index)
        self.argchecks[key] = (
            self.argchecks.get(key, 0) + self.def_eq_count - mark
        )

    def phase(self, phase):
        calls = self.def_eq_count - self._phase_mark
        self._phase_mark = self.def_eq_count
        self.phases[phase] = self.phases.get(phase, 0) + calls

    def print_summary(self, writer):
        """Write a human-readable summary of collected counts to ``writer``.

        ``writer`` is a `TokenWriter` (uses `write_plain`).
        """
        writer.write_plain("\n--- tracer stats ---\n")
        writer.write_plain("def_eq calls:   %d\n" % self.def_eq_count)
        writer.write_plain("def_eq false:   %d\n" % self.false_count)
        writer.write_plain("def_eq eqv hits: %d\n" % self.eqv_hit_count)
        writer.write_plain("def_eq proof-irrelevance hits: %d\n"
                           % self.pi_hit_count)
        writer.write_plain("def_eq identity hits: %d\n"
                           % self.identity_hit_count)
        m = self.table_max
        writer.write_plain(
            "max per decl: records %d, leaves %d, inst memo %d, "
            "shift memo %d, bind memo %d, eqv %d, neq %d, failed %d\n"
            % (m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7]),
        )
        for phase, count in self.phases.iteritems():
            writer.write_plain("def_eq calls in %s: %d\n" % (phase, count))
        writer.write_plain("def_eq calls by argument check:\n")
        for key, count in self.argchecks.iteritems():
            if count > 0:
                writer.write_plain("  %d\t%s\n" % (count, key))
        kc = self.klike_counts
        writer.write_plain(
            "k-like fired/bail head/mutual/ctors/defeq: %d/%d/%d/%d/%d\n" % (
                kc[0], kc[1], kc[2], kc[3], kc[4],
            ),
        )
        writer.write_plain("whnf steps:     %d\n" % self.whnf_step_count)
        writer.write_plain("beta reductions: %d\n" % self.beta_count)
        _write_by_name(writer, "iota fires", self.iota_by_name)
        _write_by_name(writer, "delta unfolds", self.delta_by_name)
        _write_by_name(writer, "native nat reductions", self.nat_reduce_by_name)


def _dag_expr_tokens(dag, nid, declarations):
    """Render ``nid`` from ``dag`` to display tokens.

    When ``dag._intern_mode`` is True (e.g., a temporary per-trace `FlatDAG`),
    ``owns_dag=True`` ensures declaration types are interned into ``dag``
    rather than indexing ``dag`` with another `FlatDAG`'s `decl.type_id`.
    """
    constants = _EMPTY_CONSTANTS if declarations is None else declarations
    fmt = _ExprFormatter(dag, dag._intern_mode, constants, _NO_MARK, None)
    return _tokens_from_format(fmt.sub_expr(nid), None)


def _write_by_name(writer, label, counts):
    # Dump unsorted (matching `--slower-than`'s output style) so callers
    # can pipe through `sort -k1 -rn` if they want a ranked summary —
    # avoids needing an RPython-friendly sort key here.
    if not counts:
        writer.write_plain("%s: 0\n" % label)
        return
    total = 0
    for count in counts.itervalues():
        total += count
    writer.write_plain("%s: %d total\n" % (label, total))
    for name, count in counts.iteritems():
        writer.write_plain("  %d\t%s\n" % (count, name.str()))
