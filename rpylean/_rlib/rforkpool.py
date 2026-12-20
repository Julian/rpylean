"""
Multi-process POSIX ``fork()`` work-stealing batch pool for RPython.

The parent fills a POSIX work pipe with 4-byte chunk indices using Guided
Self-Scheduling (large contiguous chunks first for cache locality and minimal
COW overlap, tapering to small tail chunks for load balance), flushes the GC
nursery, optionally pauses parent major GC for the lifetime of the children so
parent mark/sweep does not dirty COW pages, and forks workers. Workers claim
chunks dynamically from the shared pipe and serialize per-item outputs/errors
back over per-child result pipes; the parent merges all records back in exact
index order.
"""

from __future__ import absolute_import

import os

from rpython.rlib import rgc
from rpython.rlib.objectmodel import we_are_translated
from rpython.rlib.rstring import StringBuilder

from rpylean._rlib import rposix
from rpylean._rlib.rraw import (
    pack_u32_le as _pack_u32,
    unpack_u32_le as _unpack_u32,
)

HAVE_FORK = rposix.HAVE_FORK

#: Cap chunk count so the entire work queue (4 bytes/chunk <= 4096 B) fits
#: in a single POSIX pipe buffer write before forking.
MAX_CHUNKS = 1024


def _read_u32_fd(fd):
    buf = rposix.read_exact(fd, 4)
    if buf is None:
        return -1
    return _unpack_u32(buf, 0)


class WorkerSink(object):
    """Collects per-item outputs/errors and completion counts for one worker.

    Children serialize records into an internal ``StringBuilder`` for pipe
    transfer; parent worker 0 writes directly into batch-indexed lists.
    """

    _attrs_ = ['n_done', '_is_child', '_buf', '_batch_len', 'errors', 'outputs']

    def __init__(self, is_child, batch_len):
        self.n_done = 0
        self._is_child = is_child
        self._buf = StringBuilder() if is_child else None
        self._batch_len = batch_len
        self.errors = None
        self.outputs = None

    def record_done(self):
        self.n_done += 1

    def _append_child_record(self, tag, idx, text):
        buf = self._buf
        assert buf is not None
        buf.append(tag)
        buf.append(_pack_u32(idx))
        buf.append(_pack_u32(len(text)))
        buf.append(text)

    def record_error(self, idx, text):
        if self._is_child:
            self._append_child_record("E", idx, text)
        else:
            errors = self.errors
            if errors is None:
                errors = [None] * self._batch_len
                self.errors = errors
            errors[idx] = text

    def record_output(self, idx, text):
        if self._is_child:
            self._append_child_record("O", idx, text)
        else:
            outputs = self.outputs
            if outputs is None:
                outputs = [None] * self._batch_len
                self.outputs = outputs
            outputs[idx] = text

    def write_payload(self, fd):
        buf = self._buf
        assert buf is not None
        rposix.write_all(fd, _pack_u32(self.n_done))
        body = buf.build()
        if body:
            rposix.write_all(fd, body)


class BatchResult(object):
    """Merged outcome of running a parallel batch."""

    _attrs_ = ['total_done', 'errors', 'outputs', 'worker_errors']

    def __init__(self, total_done, errors, outputs, worker_errors):
        self.total_done = total_done
        self.errors = errors
        self.outputs = outputs
        self.worker_errors = worker_errors


class ChunkRunner(object):
    """Abstract per-chunk callback for :func:`start_parallel_batch`."""

    _attrs_ = []

    def run_chunk(self, start, end, sink):
        raise NotImplementedError

    def group_of(self, idx):
        """Return a non-negative group ID for item ``idx`` if adjacent items
        sharing a group must stay in the same chunk, or ``-1`` otherwise."""
        return -1


class InFlightBatch(object):
    """Handle for a batch currently being processed by forked worker processes."""

    _attrs_ = [
        'n', 'chunk_starts', 'chunk_ends', 'runner',
        'work_r', 'pids', 'res_rfds', 'parent_participates',
        '_parent_gc_paused', '_done',
    ]

    def __init__(
        self, n, chunk_starts, chunk_ends, runner, work_r, pids, res_rfds,
        parent_participates=True, parent_gc_paused=False,
    ):
        self.n = n
        self.chunk_starts = chunk_starts
        self.chunk_ends = chunk_ends
        self.runner = runner
        self.work_r = work_r
        self.pids = pids
        self.res_rfds = res_rfds
        self.parent_participates = parent_participates
        self._parent_gc_paused = parent_gc_paused
        self._done = False

    def _resume_parent_gc(self):
        if self._parent_gc_paused:
            self._parent_gc_paused = False
            rgc.enable()


def build_chunks(n, jobs, groups=None, group_source=None):
    """Partition ``0..n`` into contiguous ``[start, end)`` chunks via Guided
    Self-Scheduling (GSS).

    Early chunks are large (``rem // (3 * jobs)``) for cache locality and
    minimal cross-worker COW overlap, tapering smoothly down to ``min_chunk``
    for fine load balance. When ``groups`` (a ``list[int]`` of length ``n``) or
    ``group_source`` (a :class:`ChunkRunner` implementing ``group_of(idx)``) is
    provided, consecutive items sharing a non-negative group ID are never split
    across chunks.
    """
    if n <= 0:
        return [], []
    if jobs < 1:
        jobs = 1
    pipe_floor = (n + MAX_CHUNKS - 1) // MAX_CHUNKS
    tail_floor = n // (jobs * 32)
    if tail_floor > 32:
        tail_floor = 32
    min_chunk = pipe_floor if pipe_floor > tail_floor else tail_floor
    if min_chunk < 1:
        min_chunk = 1
    divisor = jobs * 3
    if divisor < 3:
        divisor = 3

    starts = []
    ends = []
    i = 0
    while i < n:
        rem = n - i
        c = rem // divisor
        if c < min_chunk:
            c = min_chunk
        end = i + c
        if end > n:
            end = n
        if end < n:
            if groups is not None:
                g = groups[end - 1]
                if g >= 0:
                    while end < n and groups[end] == g:
                        end += 1
            elif group_source is not None:
                g = group_source.group_of(end - 1)
                if g >= 0:
                    while end < n and group_source.group_of(end) == g:
                        end += 1
        starts.append(i)
        ends.append(end)
        i = end
    return starts, ends


def _merge_child_payload(data, sink, batch_len):
    """Decode a child's result stream into ``sink``.

    Returns ``(child_done, error_msg)`` where ``error_msg`` is ``None`` on
    success or a diagnostic string if the payload was truncated/corrupted.
    """
    dlen = len(data)
    if dlen < 4:
        return 0, "parallel worker returned truncated result (%d bytes)" % dlen
    child_done = _unpack_u32(data, 0)
    pos = 4
    while pos < dlen:
        if pos + 9 > dlen:
            return child_done, "parallel worker returned truncated record"
        tag = data[pos]
        idx = _unpack_u32(data, pos + 1)
        plen = _unpack_u32(data, pos + 5)
        pos += 9
        if plen < 0 or plen > dlen - pos or idx < 0 or idx >= batch_len:
            return child_done, "parallel worker returned malformed record"
        assert pos >= 0
        text = data[pos:pos + plen]
        pos += plen
        if tag == "E":
            sink.record_error(idx, text)
        elif tag == "O":
            sink.record_output(idx, text)
        else:
            return child_done, "parallel worker returned unknown record tag"
    return child_done, None


def start_parallel_batch(
    n, jobs, runner, groups=None, has_groups=False,
    disable_major_gc_in_child=True, pause_parent_gc=False,
    min_fork_items=0, parent_participates=True,
):
    """Fork worker children for ``n`` indexed items and return an
    :class:`InFlightBatch` handle immediately so the parent may overlap other
    work before calling :func:`finish_parallel_batch`.

    When ``has_groups`` is True (and ``groups`` is ``None``), chunk boundaries
    query ``runner.group_of(idx)`` directly without materializing a group list.
    Raises ``OSError`` if the work pipe cannot be created or populated.
    """
    if n <= 0:
        return InFlightBatch(0, [], [], runner, -1, [], [])
    if not HAVE_FORK or jobs <= 1 or n < min_fork_items:
        return InFlightBatch(n, [0], [n], runner, -1, [], [])
    group_source = runner if (has_groups and groups is None) else None
    chunk_starts, chunk_ends = build_chunks(
        n, jobs, groups=groups, group_source=group_source,
    )
    nchunks = len(chunk_starts)
    nworkers = jobs if jobs < nchunks else nchunks

    if nworkers <= 1:
        return InFlightBatch(n, chunk_starts, chunk_ends, runner, -1, [], [])

    return _start_fork_pool(
        n, nworkers, chunk_starts, chunk_ends, runner,
        disable_major_gc_in_child, pause_parent_gc, parent_participates,
    )


def _start_fork_pool(
    n, nworkers, chunk_starts, chunk_ends, runner, disable_major_gc_in_child,
    pause_parent_gc, parent_participates=True,
):
    nchunks = len(chunk_starts)
    work_r, work_w = os.pipe()
    try:
        qbuf = StringBuilder(nchunks * 4)
        for cid in range(nchunks):
            qbuf.append(_pack_u32(cid))
        rposix.write_all(work_w, qbuf.build())
    except:
        rposix.close_quiet(work_w)
        rposix.close_quiet(work_r)
        raise
    rposix.close_quiet(work_w)

    # Flush the parent's nursery once before forking so child workers do not
    # each independently promote parent nursery objects or dirty parent
    # old-gen card-marks / remembered-set headers on their first minor GC.
    if we_are_translated():
        rgc.collect(-1)

    parent_gc_paused = False
    if pause_parent_gc and we_are_translated() and rgc.isenabled():
        # Pause incremental major GC in the parent while forked children share
        # COW pages (minor nursery collections remain active), avoiding
        # parent-side mark/sweep writes across the inherited COW heap.
        rgc.disable()
        parent_gc_paused = True

    # Flush C stdio so buffered parent output is not duplicated into children.
    rposix.flush_stdio()

    nchildren = nworkers - 1 if parent_participates else nworkers
    pids = []
    res_rfds = []
    try:
        for _ in range(nchildren):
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
                # Child worker: never return into the caller. Default exit_code to
                # 2 so even BaseException (e.g. KeyboardInterrupt) exits non-zero.
                exit_code = 2
                try:
                    rposix.close_quiet(res_r)
                    for fd in res_rfds:
                        rposix.close_quiet(fd)
                    # Keep minor nursery GC active while disabling major GC
                    # steps so short-lived workers do not dirty COW pages
                    # across the inherited parent heap.
                    if disable_major_gc_in_child:
                        if we_are_translated():
                            rgc.disable()
                    elif parent_gc_paused and we_are_translated():
                        rgc.enable()
                    child_sink = WorkerSink(True, n)
                    while True:
                        cid = _read_u32_fd(work_r)
                        if cid < 0:
                            break
                        runner.run_chunk(
                            chunk_starts[cid], chunk_ends[cid], child_sink,
                        )
                    child_sink.write_payload(res_w)
                    exit_code = 0
                except Exception as err:  # noqa: BLE001
                    exit_code = 2
                    try:
                        os.write(
                            2,
                            "parallel worker error: %s\n" % (str(err),),
                        )
                    except OSError:
                        pass
                finally:
                    rposix.close_quiet(work_r)
                    rposix.close_quiet(res_w)
                    os._exit(exit_code)
            else:
                rposix.close_quiet(res_w)
                pids.append(pid)
                res_rfds.append(res_r)
    except:
        abort_parallel_batch(
            InFlightBatch(
                n, chunk_starts, chunk_ends, runner, work_r, pids, res_rfds,
                parent_gc_paused=parent_gc_paused,
            )
        )
        raise

    if len(pids) == 0 and parent_gc_paused:
        rgc.enable()
        parent_gc_paused = False

    return InFlightBatch(
        n, chunk_starts, chunk_ends, runner, work_r, pids, res_rfds,
        parent_participates=(parent_participates or len(pids) == 0),
        parent_gc_paused=parent_gc_paused,
    )


def finish_parallel_batch(inflight):
    """Join ``inflight`` as worker 0, drain remaining chunks, reap all child
    workers, and return the merged :class:`BatchResult`."""
    if inflight._done:
        return BatchResult(0, None, None, None)
    inflight._done = True
    try:
        n = inflight.n
        if n == 0:
            return BatchResult(0, None, None, None)

        work_r = inflight.work_r
        chunk_starts = inflight.chunk_starts
        chunk_ends = inflight.chunk_ends
        runner = inflight.runner

        if work_r < 0:
            sink = WorkerSink(False, n)
            for i in range(len(chunk_starts)):
                runner.run_chunk(chunk_starts[i], chunk_ends[i], sink)
            return BatchResult(sink.n_done, sink.errors, sink.outputs, None)

        return _finish_fork_pool(inflight)
    finally:
        inflight._resume_parent_gc()


def _finish_fork_pool(inflight):
    n = inflight.n
    work_r = inflight.work_r
    chunk_starts = inflight.chunk_starts
    chunk_ends = inflight.chunk_ends
    runner = inflight.runner
    pids = inflight.pids
    res_rfds = inflight.res_rfds
    inflight.work_r = -1

    parent_sink = WorkerSink(False, n)
    if inflight.parent_participates:
        try:
            while True:
                cid = _read_u32_fd(work_r)
                if cid < 0:
                    break
                runner.run_chunk(chunk_starts[cid], chunk_ends[cid], parent_sink)
        except:
            rposix.close_quiet(work_r)
            abort_parallel_batch(inflight)
            raise
    rposix.close_quiet(work_r)

    total_done = parent_sink.n_done
    worker_errors = None
    try:
        for i in range(len(pids)):
            rfd = res_rfds[i]
            pid = pids[i]
            res_rfds[i] = -1
            data = ""
            read_err = None
            try:
                data = rposix.read_all(rfd)
            except OSError as err:
                read_err = "parallel worker pipe read failed: %s" % (
                    os.strerror(err.errno),
                )
            finally:
                rposix.close_quiet(rfd)
            _, status = rposix.waitpid(pid)
            pids[i] = -1
            err_msg = rposix.describe_wait_status(status, label="parallel worker")
            if err_msg is None:
                if read_err is not None:
                    err_msg = read_err
                else:
                    child_done, err_msg = _merge_child_payload(
                        data, parent_sink, n,
                    )
                    total_done += child_done
            if err_msg is not None:
                if worker_errors is None:
                    worker_errors = []
                worker_errors.append(err_msg)
    except:
        abort_parallel_batch(inflight)
        raise

    return BatchResult(
        total_done, parent_sink.errors, parent_sink.outputs, worker_errors,
    )


def abort_parallel_batch(inflight):
    """Best-effort cleanup of an in-flight batch on unexpected exception."""
    inflight._done = True
    try:
        if inflight.work_r >= 0:
            rposix.close_quiet(inflight.work_r)
            inflight.work_r = -1
        if HAVE_FORK:
            rposix.reap_children(
                inflight.pids, inflight.res_rfds, send_sigterm=True,
            )
    finally:
        inflight._resume_parent_gc()
