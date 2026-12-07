"""
Parallel POSIX ``fork()`` + ``pread()`` + ``MAP_SHARED`` prescanning and
`FlatDAG` preparsing for large lean4export NDJSON files.
"""

import os

from rpython.rlib import streamio
from rpython.rlib.objectmodel import we_are_translated
from rpython.rlib.rarithmetic import intmask
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean import objects
from rpylean._parser._general import validate_export_metadata
from rpylean._parser._prescan import _prescan_line_general
from rpylean._parser._refcount import (
    ParallelDagTarget,
    RefCountTable,
    _MAX_CAP,
    _PrescanOverflow,
    _RC_U8_ARRAY,
    _SCAN_SCAFFOLD,
)
from rpylean._parser._stream import _prescan_stream
from rpylean._parser._swar import (
    _STREAM_BUF_CAP,
    _find_nl,
    _prescan_chunk_fast_raw,
    _prescan_dag_chunk_fast_raw,
    _rfind_nl,
)
from rpylean._rlib import rposix
from rpylean._rlib.rjson import Cursor
from rpylean._rlib.rraw import (
    IS_64BIT as _IS_64BIT,
    U32_ARRAY as _U32_ARRAY,
    grow_raw_buf as _grow_raw_buf,
    load_u8 as _load_u8,
    move_raw_buf as _move_raw_buf,
    pack_u32_le as _pack_u32,
    sat_add_u8 as _sat_add_u8,
    slice_buf as _slice_buf,
    unpack_u32_le as _unpack_u32,
)
from rpylean.exceptions import ExportError, MalformedLine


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
