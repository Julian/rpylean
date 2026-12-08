"""
Streaming and parallel declaration runners plus CLI check-run configuration.
"""

from __future__ import print_function

import os

from rpython.rlib import debug, rgc
from rpython.rlib.objectmodel import we_are_translated
from rpython.rlib.rarithmetic import ovfcheck

from rpylean._display._pretty import name_tokens
from rpylean._display._printers import Printer
from rpylean._display._tokens import BufferTokenWriter
from rpylean._display._tracer import StreamTracer
from rpylean._rlib import rgcstats, rsignal
from rpylean._rlib.rcli import UsageError
from rpylean._runner import _parallel
from rpylean.environment import Environment
from rpylean.kernel import reset_spare
from rpylean.objects import Name, name_dict
from rpylean.parser import DeclarationHook


#: Ramp-up batch sizes: start small so workers launch immediately during
#: pipelined parsing, then grow to amortize fork and COW overhead.
INITIAL_BATCH_SIZE = 8192
DEFAULT_BATCH_SIZE = 98304
#: Larger ramp-up batch sizes when ``ParallelDagPreparse`` already parsed the
#: file in parallel: ``consume_preparsed_dag`` is ~5x faster than streaming
#: parsing and proof terms live in ``FlatDAG``, so fewer, larger waves cut
#: fork/reclaim overhead while still overlapping ``consume`` with checking.
PREPARSE_INITIAL_BATCH_SIZE = 65536
PREPARSE_MAX_BATCH_SIZE = 393216
#: Minimum declarations in a batch before auto-parallel mode forks workers
#: (avoids paying ``fork()`` startup overhead on tiny export files).
MIN_FORK_DECLS = 256
#: Minimum declarations in a batch before memory-growth flushing triggers.
MIN_MEM_FLUSH_BATCH = 4096
#: Flush early if live heap grew by at least this many bytes during a batch.
MAX_BATCH_LIVE_GROWTH = 512 * 1024 * 1024
#: Initial live-heap threshold before running a non-COW major GC between waves.
GC_INITIAL_COLLECT_THRESHOLD = 1024 * 1024 * 1024
GC_MIN_HEADROOM = 512 * 1024 * 1024
GC_MAX_HEADROOM = 1536 * 1024 * 1024


def _parse_seconds(s):
    """Parse a wall-clock duration into seconds. Returns 0.0 for ``None``.

    Bare numbers and ``s`` suffix are seconds; ``ms`` is milliseconds; ``m`` is
    minutes.
    """
    if s is None:
        return 0.0
    length = len(s)
    if s.endswith("ms"):
        end = length - 2
        assert end >= 0
        return _pos_int(s, s[:end]) * 0.001
    if s.endswith("s"):
        end = length - 1
        assert end >= 0
        return float(_pos_int(s, s[:end]))
    if s.endswith("m"):
        end = length - 1
        assert end >= 0
        return _pos_int(s, s[:end]) * 60.0
    return float(_pos_int(s, s))


def _parse_bytes(s):
    """Parse a memory size into bytes. Returns 0 for ``None``.

    Bare numbers are bytes; ``K``/``M``/``G`` (or ``KB``/``MB``/``GB``) suffixes
    are binary multiples.
    """
    if s is None:
        return 0
    scaled = s
    if scaled.endswith("B"):
        end = len(scaled) - 1
        assert end >= 0
        scaled = scaled[:end]
    multiplier = 1
    if scaled.endswith("K"):
        multiplier = 1024
    elif scaled.endswith("M"):
        multiplier = 1024 * 1024
    elif scaled.endswith("G"):
        multiplier = 1024 * 1024 * 1024
    if multiplier > 1:
        end = len(scaled) - 1
        assert end >= 0
        scaled = scaled[:end]
    base = _pos_int(s, scaled)
    try:
        return ovfcheck(base * multiplier)
    except OverflowError:
        raise UsageError("Invalid threshold: %s" % (s,))


def _pos_int(orig, n):
    try:
        value = int(n)
    except (ValueError, OverflowError):
        raise UsageError("Invalid threshold: %s" % (orig,))
    if value < 0:
        raise UsageError("Invalid threshold: %s" % (orig,))
    return value


def _write_progress_heap_dump(stderrw, directory="/tmp"):
    """
    Dump the translated RPython heap and typeids table for offline analysis.

    Swallows ``OSError`` (e.g. a read-only ``/tmp`` inside a sandbox) so a
    progress signal never crashes an in-flight type check.
    """
    pid = os.getpid()
    heap_path = "%s/rpylean-heap-%d.dump" % (directory, pid)
    typeids_path = "%s/rpylean-typeids-%d.z" % (directory, pid)
    try:
        rgcstats.dump_heap(heap_path, typeids_path)
    except OSError as err:
        stderrw.write_plain(
            "[progress] skipped heap dump: %s\n" % (os.strerror(err.errno),)
        )


def _write_slow_row(writer, decl, env, result):
    writer.write_plain(
        "%f\t%f\t%d\t%d\t%d\t" % (
            result.elapsed,
            result.gc_elapsed,
            result.bytes_allocated,
            result.live_memory,
            result.peak_growth,
        ),
    )
    writer.writeline(name_tokens(decl.name, env.declarations))


def _check_one_traced(env, decl, printer, measure):
    """Run ``env.type_check_one`` wrapped in translated ``PYPYLOG`` markers."""
    if we_are_translated():
        debug.debug_start("rpylean-decl")
        if debug.have_debug_prints():
            debug.debug_print(decl.name.str())
    result = env.type_check_one(decl, printer=printer, measure=measure)
    if we_are_translated():
        debug.debug_stop("rpylean-decl")
    return result


class BaseRunner(DeclarationHook):
    """Shared progress reporting, filtering, and counters for check hooks."""

    _attrs_ = [
        'env', 'stdoutw', 'stderrw', 'slow_secs',
        'filter_match', 'filter_names', 'abort_at',
        'failures', 'n_seen', 'n_checked',
    ]

    def __init__(
        self, env, stdoutw, stderrw, slow_secs,
        filter_match, filter_names, abort_at,
    ):
        self.env = env
        self.stdoutw = stdoutw
        self.stderrw = stderrw
        self.slow_secs = slow_secs
        self.filter_match = filter_match
        self.filter_names = filter_names
        self.abort_at = abort_at
        self.failures = 0
        self.n_seen = 0
        self.n_checked = 0

    def _poll_progress(self, decl):
        # Drain any pending SIGINFO/SIGUSR1 — see ``rpylean/_rlib/rsignal.py``.
        if rsignal.poll_flag():
            _MB = 1024 * 1024
            self.stderrw.write_plain(
                "[progress] seen=%d checked=%d failures=%d "
                "live=%dMB arena=%dMB rawmalloc=%dMB "
                "cur=%s\n" % (
                    self.n_seen, self.n_checked, self.failures,
                    rgcstats.live_memory() // _MB,
                    rgcstats.arena_memory() // _MB,
                    rgcstats.rawmalloced_memory() // _MB,
                    decl.name.str(),
                ),
            )
            self.env.tracer.print_summary(self.stderrw)
            if we_are_translated():
                _write_progress_heap_dump(self.stderrw)
            self.stderrw.flush()

    def should_skip(self, decl):
        if self.filter_match is not None and self.filter_match not in decl.name.str():
            return True
        if self.filter_names is not None and decl.name not in self.filter_names:
            return True
        return False

    def clear_filters(self):
        """Disable active declaration filters (e.g. for dependency sweeps)."""
        self.filter_names = None
        self.filter_match = None

    def uncount_skipped(self):
        """Undo a prior `n_seen` increment when a skipped decl is re-queued."""
        self.n_seen -= 1

    def set_preparsed_batching(self):
        """Use larger wave sizes when ``ParallelDagPreparse`` is active."""

    def checks_immediately(self):
        """Return True if ``on_declaration`` checks each declaration before
        returning (allowing proof-only `FlatDAG` scratch compaction)."""
        return False


class StreamingRunner(BaseRunner):
    """Per-declaration filter + type-check, accumulating errors and failures."""

    _attrs_ = ['printer', 'break_at']

    def __init__(
        self, env, stdoutw, stderrw, printer, slow_secs,
        filter_match, filter_names, abort_at, break_at,
    ):
        BaseRunner.__init__(
            self, env=env, stdoutw=stdoutw, stderrw=stderrw,
            slow_secs=slow_secs, filter_match=filter_match,
            filter_names=filter_names, abort_at=abort_at,
        )
        self.printer = printer
        self.break_at = break_at

    def checks_immediately(self):
        return True

    def on_declaration(self, decl):
        self.n_seen += 1
        self._poll_progress(decl)
        if self.should_skip(decl):
            return False
        self.n_checked += 1
        if self.break_at is not None and self.break_at in decl.name.str():
            self._break_for(decl)
        measure = self.printer is not None or self.slow_secs >= 0.0
        result = _check_one_traced(self.env, decl, self.printer, measure)
        if self.slow_secs >= 0.0 and result.elapsed > self.slow_secs:
            _write_slow_row(self.stdoutw, decl, self.env, result)
            # Flush per row so a timeout-killed run's tsv reflects what
            # the worker actually saw before SIGTERM dropped the tail.
            self.stdoutw.flush()
        if result.error is not None:
            result.error.write_to(self.stderrw)
            self.failures += 1
            if 0 < self.abort_at <= self.failures:
                return True
        else:
            decl.drop_checked_value()
        return False

    def _break_for(self, decl):
        if not we_are_translated():
            import pdb
            print("[break-at] entering pdb before checking: %s"
                  % (decl.name.str(),))
            pdb.set_trace()


class DeclChunkRunner(_parallel.ChunkRunner):
    """Per-worker declaration checker for ``ParallelRunner``."""

    _attrs_ = [
        'env', 'batch', 'stdout_formatter', 'stderr_formatter',
        'print_mode', 'slow_secs',
    ]

    def __init__(
        self, env, batch, stdout_formatter, stderr_formatter,
        print_mode, slow_secs,
    ):
        self.env = env
        self.batch = batch
        self.stdout_formatter = stdout_formatter
        self.stderr_formatter = stderr_formatter
        self.print_mode = None if print_mode == "none" else print_mode
        self.slow_secs = slow_secs

    def run_chunk(self, start, end, sink):
        env = self.env
        batch = self.batch
        slow_secs = self.slow_secs
        out_buf = None
        w_printer = None
        if self.print_mode is not None or slow_secs >= 0.0:
            out_buf = BufferTokenWriter(self.stdout_formatter)
            if self.print_mode is not None:
                w_printer = Printer.from_str(self.print_mode, out_buf)
        err_buf = None
        measure = w_printer is not None or slow_secs >= 0.0
        i = start
        while i < end:
            decl = batch[i]
            if out_buf is not None:
                out_buf.reset()
            result = _check_one_traced(env, decl, w_printer, measure)
            sink.record_checked()
            if slow_secs >= 0.0 and result.elapsed > slow_secs:
                assert out_buf is not None
                _write_slow_row(out_buf, decl, env, result)
            if out_buf is not None:
                out_text = out_buf.getvalue()
                if out_text:
                    sink.record_output(i, out_text)
            if result.error is not None:
                if err_buf is None:
                    err_buf = BufferTokenWriter(self.stderr_formatter)
                else:
                    err_buf.reset()
                result.error.write_to(err_buf)
                sink.record_error(i, err_buf.getvalue())
            i += 1


class ParallelRunner(BaseRunner):
    """Pipelined batched fork-pool runner preserving deterministic order."""

    _attrs_ = [
        'jobs', 'min_fork_decls', 'print_mode', '_batch', '_batch_size',
        '_max_batch_size', '_batch_start_live', '_inflight', '_inflight_batch',
        '_gc_paused', '_gc_next_collect', '_prev_cow_state',
        '_preparsed_single_wave',
    ]

    def __init__(
        self, env, stdoutw, stderrw, slow_secs, filter_match, filter_names,
        abort_at, jobs, print_mode, batch_size=0, min_fork_decls=0,
    ):
        BaseRunner.__init__(
            self, env=env, stdoutw=stdoutw, stderrw=stderrw,
            slow_secs=slow_secs, filter_match=filter_match,
            filter_names=filter_names, abort_at=abort_at,
        )
        self.jobs = jobs
        self.min_fork_decls = min_fork_decls
        self.print_mode = None if print_mode == "none" else print_mode
        self._batch = []
        if batch_size > 0:
            self._batch_size = batch_size
            self._max_batch_size = batch_size
        else:
            # Ramp batch size 8K -> 16K -> 32K -> 64K -> 96K so worker children
            # start quickly while later batches amortize fork/COW cost.
            self._batch_size = INITIAL_BATCH_SIZE
            self._max_batch_size = DEFAULT_BATCH_SIZE
        self._batch_start_live = rgcstats.live_memory()
        self._inflight = None
        self._inflight_batch = None
        self._gc_paused = False
        self._gc_next_collect = GC_INITIAL_COLLECT_THRESHOLD
        self._prev_cow_state = -1
        self._preparsed_single_wave = False

    def set_preparsed_batching(self):
        # All declarations are already preparsed in FlatDAG; finish registering
        # them and release preparse/builder buffers first, then fork one
        # persistent worker pool across the entire file (no wave barriers,
        # no per-wave ExprArena / _DefCache / JIT amnesia).
        self._preparsed_single_wave = True

    def checks_immediately(self):
        return True

    def on_declaration(self, decl):
        self.n_seen += 1
        self._poll_progress(decl)
        if self.should_skip(decl):
            return False
        batch = self._batch
        batch.append(decl)
        if self._preparsed_single_wave:
            return False
        # Flush only at a clean non-grouped boundary so inductive blocks
        # stay intact within a single batch.
        if decl.group < 0:
            blen = len(batch)
            should_flush = blen >= self._batch_size
            if (not should_flush
                    and we_are_translated()
                    and blen >= MIN_MEM_FLUSH_BATCH
                    and (rgcstats.live_memory() - self._batch_start_live
                         >= MAX_BATCH_LIVE_GROWTH)):
                should_flush = True
            if should_flush:
                return self._dispatch_batch()
        return False

    def _dispatch_batch(self):
        # Harvest any previously launched batch before starting the next wave.
        if self._inflight is not None:
            if self._finish_inflight():
                self._batch = []
                return True
        if not self._batch:
            return False
        self._start_batch()
        # Ramp up batch size after early waves.
        next_size = self._batch_size * 2
        if next_size > self._max_batch_size:
            next_size = self._max_batch_size
        self._batch_size = next_size
        # When --max-fail is active, finish synchronously so we stop parsing
        # as soon as the failure threshold is reached.
        if self.abort_at > 0:
            return self._finish_inflight()
        return False

    def _restore_cow(self):
        if self._prev_cow_state >= 0:
            self.env.restore_cow_mode(self._prev_cow_state)
            self._prev_cow_state = -1

    def finish(self):
        try:
            if self._inflight is not None:
                is_last = len(self._batch) == 0
                if self._finish_inflight(is_final=is_last):
                    self._batch = []
                    return True
            if self._batch:
                self._start_batch()
                return self._finish_inflight(is_final=True)
            return False
        finally:
            self._resume_parent_gc()
            self._restore_cow()

    def _resume_parent_gc(self):
        if self._gc_paused:
            self._gc_paused = False
            rgc.enable()

    def abort(self):
        try:
            if self._inflight is not None:
                _parallel.abort_parallel_batch(self._inflight)
                self._inflight = None
                self._inflight_batch = None
            self._batch = []
        finally:
            self._resume_parent_gc()
            self._restore_cow()

    def _start_batch(self):
        batch = self._batch
        self._batch = []
        self.stdoutw.flush()
        self.stderrw.flush()
        will_fork = (
            _parallel.HAVE_FORK
            and self.jobs > 1
            and len(batch) >= self.min_fork_decls
            and len(batch) > 0
        )
        if will_fork:
            if self._prev_cow_state < 0:
                self._prev_cow_state = self.env.set_cow_mode(True)
            self.env.prewarm_batch(batch)
        # Pause incremental major GC in the parent while forked children share
        # COW pages (minor nursery collections remain active), avoiding
        # parent-side mark/sweep writes across the entire COW heap.
        pause_gc = will_fork and we_are_translated() and self.env.max_memory == 0
        if pause_gc and not self._gc_paused and rgc.isenabled():
            rgc.disable()
            self._gc_paused = True
        runner = DeclChunkRunner(
            env=self.env,
            batch=batch,
            stdout_formatter=self.stdoutw.formatter,
            stderr_formatter=self.stderrw.formatter,
            print_mode=self.print_mode,
            slow_secs=self.slow_secs,
        )
        self._inflight_batch = batch
        inflight = _parallel.start_parallel_batch(
            batch,
            self.jobs,
            runner,
            disable_major_gc_in_child=pause_gc,
            min_fork_decls=self.min_fork_decls,
        )
        self._inflight = inflight
        if inflight.work_r < 0:
            self._resume_parent_gc()
        self._batch_start_live = rgcstats.live_memory()

    def _finish_inflight(self, is_final=False):
        inflight = self._inflight
        batch = self._inflight_batch
        self._inflight = None
        self._inflight_batch = None
        if inflight is None or batch is None:
            self._resume_parent_gc()
            return False
        n = len(batch)
        try:
            res = _parallel.finish_parallel_batch(inflight)
        finally:
            # All children have exited and been reaped; COW sharing is over.
            self._resume_parent_gc()
        errors = res.errors
        outputs = res.outputs
        worker_errors = res.worker_errors
        aborted = False
        had_error = False
        flush_stdout = self.print_mode is not None or self.slow_secs >= 0.0

        if (errors is None and outputs is None
                and worker_errors is None and res.total_checked == n):
            self.n_checked += n
            for decl in batch:
                decl.drop_checked_value()
        else:
            checked_in_batch = 0
            wrote_stdout = False
            for i in range(n):
                checked_in_batch += 1
                if outputs is not None:
                    out_text = outputs[i]
                    if out_text is not None:
                        self.stdoutw.write_plain(out_text)
                        wrote_stdout = True
                if errors is not None:
                    err_text = errors[i]
                    if err_text is not None:
                        had_error = True
                        self.stderrw.write_plain(err_text)
                        self.failures += 1
                        if 0 < self.abort_at <= self.failures:
                            aborted = True
                            break
                    elif worker_errors is None and res.total_checked == n:
                        batch[i].drop_checked_value()
                elif worker_errors is None and res.total_checked == n:
                    batch[i].drop_checked_value()
            if wrote_stdout and flush_stdout:
                self.stdoutw.flush()
            if worker_errors is None and res.total_checked == n:
                self.n_checked += checked_in_batch
            else:
                self.n_checked += res.total_checked

        if worker_errors is not None:
            had_error = True
            for msg in worker_errors:
                if 0 < self.abort_at <= self.failures:
                    aborted = True
                    break
                self.stderrw.write_plain("Error: %s\n" % msg)
                self.failures += 1
        elif res.total_checked != n and not aborted:
            had_error = True
            self.stderrw.write_plain(
                "Error: parallel batch checked %d/%d declarations\n" % (
                    res.total_checked, n,
                ),
            )
            self.failures += 1

        if had_error:
            reset_spare()
            if 0 < self.abort_at <= self.failures:
                aborted = True

        # Reclaim dropped proof terms cleanly between waves while all pages
        # are exclusively owned by the parent (zero COW faults).
        if not is_final and we_are_translated() and self.env.max_memory == 0:
            live = rgcstats.live_memory()
            if live >= self._gc_next_collect:
                reset_spare()
                rgc.collect()
                live = rgcstats.live_memory()
                headroom = (live * 3) >> 2
                if headroom < GC_MIN_HEADROOM:
                    headroom = GC_MIN_HEADROOM
                elif headroom > GC_MAX_HEADROOM:
                    headroom = GC_MAX_HEADROOM
                self._gc_next_collect = live + headroom
        self._batch_start_live = rgcstats.live_memory()
        return aborted


class CheckRun(object):
    """
    The option set shared by ``check`` and ``ffi check``, parsed once, plus
    the builder/runner wiring derived from it.

    ``check`` calls ``start`` once per export file (each file is its own
    environment); ``ffi check`` calls it once per invocation.
    """

    _attrs_ = [
        'stdoutw', 'stderrw',
        'max_fail', 'max_wall_time', 'max_memory',
        'printer', 'print_mode', 'slow_secs',
        'filter_match', 'filter_names', 'break_at', 'trace', 'stats',
        'jobs', 'min_fork_decls',
    ]

    def __init__(self, args, stdoutw, stderrw):
        self.stdoutw = stdoutw
        self.stderrw = stderrw

        raw_max_fail = args.options["max-fail"]
        self.max_fail = (
            _pos_int(raw_max_fail, raw_max_fail)
            if raw_max_fail is not None else 0
        )
        self.max_wall_time = _parse_seconds(
            args.options["max-wall-time-per-decl"],
        )
        self.max_memory = _parse_bytes(args.options["max-memory-per-decl"])
        raw_print = args.options["print"]
        self.printer = Printer.from_str(raw_print, stdoutw)
        self.print_mode = None if self.printer is None else raw_print
        slower_than = args.options["slower-than"]
        self.slow_secs = (
            _parse_seconds(slower_than) if slower_than is not None else -1.0
        )

        self.filter_match = args.options["filter-match"]
        filter_names = None
        if self.filter_match is None and args.options["filter"] is not None:
            filter_names = name_dict()
            for each in args.options["filter"].split(","):
                filter_names[Name.from_str(each)] = True
        self.filter_names = filter_names

        self.break_at = args.options["break-at"]
        if self.break_at is not None and we_are_translated():
            raise UsageError(
                "--break-at requires running rpylean untranslated "
                "(`pypy -m rpylean check ...`); pdb is unavailable in the "
                "translated binary."
            )

        self.trace = args.options["trace"]
        self.stats = args.options["stats"]
        if "jobs" in args.options:
            raw_jobs = args.options["jobs"]
            if self.break_at is not None and raw_jobs is None:
                self.jobs = 1
                self.min_fork_decls = 0
            else:
                self.jobs, is_auto = _parallel.parse_jobs_spec(raw_jobs)
                if self.jobs > 1 and self.break_at is not None:
                    raise UsageError(
                        "--break-at cannot be combined with --jobs > 1"
                    )
                self.min_fork_decls = MIN_FORK_DECLS if is_auto else 0
        else:
            self.jobs = 1
            self.min_fork_decls = 0

    def start(self, abort_at):
        """
        A fresh ``(env, runner, tracer)`` wired with the parsed limits.

        ``abort_at`` is the failure count at which to stop (0 means unlimited).
        """
        env = Environment()
        if self.max_wall_time > 0.0:
            env.max_wall_time = self.max_wall_time
        if self.max_memory > 0:
            env.max_memory = self.max_memory
        # When either --trace or --stats is set, install a StreamTracer and
        # run sequentially so per-step trace/stats counters stay complete.
        tracer = None
        if self.trace or self.stats:
            tracer = StreamTracer(self.stderrw if self.trace else None)
            env.tracer = tracer
        effective_jobs = (
            self.jobs
            if (_parallel.HAVE_FORK and tracer is None)
            else 1
        )
        if effective_jobs > 1:
            runner = ParallelRunner(
                env=env,
                stdoutw=self.stdoutw,
                stderrw=self.stderrw,
                slow_secs=self.slow_secs,
                filter_match=self.filter_match,
                filter_names=self.filter_names,
                abort_at=abort_at,
                jobs=effective_jobs,
                print_mode=self.print_mode,
                min_fork_decls=self.min_fork_decls,
            )
        else:
            runner = StreamingRunner(
                env=env,
                stdoutw=self.stdoutw,
                stderrw=self.stderrw,
                printer=self.printer,
                slow_secs=self.slow_secs,
                filter_match=self.filter_match,
                filter_names=self.filter_names,
                abort_at=abort_at,
                break_at=self.break_at,
            )
        return env, runner, tracer

    def summarize(self, runner, tracer, bytes_at_start):
        if self.stats and tracer is not None:
            tracer.print_summary(self.stderrw)
        if we_are_translated():
            _MB = 1024 * 1024
            self.stderrw.write_plain(
                "summary: %d/%d decls checked, peak %d MB, allocated %d MB\n" % (
                    runner.n_checked,
                    runner.n_seen,
                    rgcstats.peak_memory() // _MB,
                    (rgcstats.bytes_allocated() - bytes_at_start) // _MB,
                )
            )
        else:
            self.stderrw.write_plain(
                "summary: %d/%d decls checked\n" % (
                    runner.n_checked,
                    runner.n_seen,
                )
            )
