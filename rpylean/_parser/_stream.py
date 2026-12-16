"""
256 KB raw-buffer chunk-streaming drivers for consuming and prescanning
lean4export NDJSON streams without per-chunk GC string allocations.
"""

from rpython.rlib import streamio
from rpython.rlib.objectmodel import we_are_translated
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._parser._general import parse_cursor_general
from rpylean._parser._prescan import _prescan_line_general
from rpylean._parser._refcount import _MAX_CAP
from rpylean._parser._swar import (
    _STREAM_BUF_CAP,
    _find_nl,
    _parse_chunk_fast_raw,
    _prescan_chunk_fast_raw,
    _prescan_dag_chunk_fast_raw,
    _rfind_nl,
)
from rpylean._rlib.rjson import Cursor
from rpylean._rlib.rposix import raw_read as _raw_read_fd
from rpylean._rlib.rraw import (
    copy_str_to_raw_buf as _copy_str_to_raw_buf,
    grow_raw_buf as _grow_raw_buf,
    load_u8 as _load_u8,
    move_raw_buf as _move_raw_buf,
    slice_buf as _slice_buf,
)
from rpylean.exceptions import MalformedLine


def _drain_hook(target, hook, n):
    """Feed any newly-registered declarations to ``hook``, returning ``(n, aborted)``."""
    decls = target.declarations
    total = len(decls)
    while n < total:
        if hook.on_declaration(decls[n]):
            return n, True
        n += 1
    if hook.on_chunk_end():
        return n, True
    if hook.can_reset_dag_scratch():
        target.maybe_reset_dag_scratch(release_all=hook.has_inflight_children())
    return n, False


def _slice_raw_line(buf, pos, limit, cursor):
    """Slice one line starting at ``pos`` in raw ``buf[:limit]``, strip
    trailing ``\\n``/``\\r``, load it into ``cursor``, and return ``nl_next``."""
    nl_next = _find_nl(buf, pos, limit)
    end = (
        nl_next - 1
        if nl_next > pos and _load_u8(buf, nl_next - 1) == 10
        else nl_next
    )
    if end > pos and _load_u8(buf, end - 1) == 13:
        end -= 1
    line = _slice_buf(buf, pos, end)
    cursor.reset(line, 0, len(line))
    return nl_next


def _grow_if_full(buf, clen, cap):
    if clen == cap:
        if cap >= _MAX_CAP:
            raise MalformedLine("line buffer overflow")
        buf = _grow_raw_buf(buf, clen, cap * 2)
        cap *= 2
    return buf, cap


def _make_raw_chunk_ops(prescan, is_dag):
    """Generate monomorphic ``(run_eof, run_lines)`` helpers for raw-buffer
    chunk loops shared by `_stream.py` and `_parallel.py`."""
    if is_dag:
        chunk_fn = _prescan_dag_chunk_fast_raw
    elif prescan:
        chunk_fn = _prescan_chunk_fast_raw
    else:
        chunk_fn = _parse_chunk_fast_raw

    def _run_eof(buf, rem, target, cursor, hook, n):
        end = rem
        if _load_u8(buf, end - 1) == 13:
            end -= 1
        if prescan:
            res = chunk_fn(buf, 0, end, target)
        else:
            res = chunk_fn(buf, 0, end, target, False)
        if res < 0:
            tail = _slice_buf(buf, 0, end)
            cursor.reset(tail, 0, end)
            if prescan:
                _prescan_line_general(cursor, target)
                if is_dag:
                    target.append_rem_nl_raw(buf, 0, end)
            else:
                parse_cursor_general(cursor, target)
        if not prescan and hook is not None:
            _drain_hook(target, hook, n)

    def _run_lines(buf, last_nl, target, cursor, hook, n):
        stop_on_decl = (not prescan) and (hook is not None)
        limit = last_nl + 1
        pos = 0
        while pos <= last_nl:
            if prescan:
                res = chunk_fn(buf, pos, limit, target)
            else:
                res = chunk_fn(buf, pos, limit, target, stop_on_decl)
            if res >= 0:
                pos = res
            else:
                pos = ~res
                assert pos >= 0
                nl_next = _slice_raw_line(buf, pos, limit, cursor)
                if prescan:
                    _prescan_line_general(cursor, target)
                    if is_dag:
                        target.append_rem_raw(buf, pos, nl_next)
                else:
                    parse_cursor_general(cursor, target)
                pos = nl_next
            if not prescan and hook is not None:
                n, aborted = _drain_hook(target, hook, n)
                if aborted:
                    return -1, n
        return pos, n

    suffix = "prescan_dag" if is_dag else ("prescan" if prescan else "consume")
    _run_eof.__name__ = "_run_raw_eof_%s" % suffix
    _run_lines.__name__ = "_run_raw_lines_%s" % suffix
    return _run_eof, _run_lines


def _make_stream_driver(prescan):
    """Import-time factory generating both 256KB raw-buffer chunk-streaming loops
    (``_consume_stream`` for `EnvironmentBuilder.consume`, ``_prescan_stream``
    for `prescan_refcounts`) with zero per-chunk GC string allocations."""
    _run_eof, _run_lines = _make_raw_chunk_ops(prescan, False)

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
                        if prescan:
                            res = _prescan_chunk_fast_raw(tail, 0, end, target)
                            if res < 0:
                                cursor.reset(tail, 0, end)
                                _prescan_line_general(cursor, target)
                        else:
                            res = _parse_chunk_fast_raw(
                                tail, 0, end, target, False,
                            )
                            if res < 0:
                                cursor.reset(tail, 0, end)
                                parse_cursor_general(cursor, target)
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
                        _run_eof(buf, rem, target, cursor, hook, n)
                    return
                clen = rem + got
                last_nl = _rfind_nl(buf, rem, clen)
                if last_nl < 0:
                    buf, cap = _grow_if_full(buf, clen, cap)
                    rem = clen
                    continue
                pos, n = _run_lines(buf, last_nl, target, cursor, hook, n)
                if pos < 0:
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
