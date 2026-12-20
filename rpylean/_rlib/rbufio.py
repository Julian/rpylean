"""
Raw-buffer POSIX file-descriptor readers, newline-aligned file partitioning,
and sliding-window chunked line-streaming helpers for RPython.
"""

from __future__ import absolute_import

import os
import stat
import sys

from rpython.rlib import streamio
from rpython.rlib.objectmodel import always_inline, try_inline
from rpython.rlib.rstring import StringBuilder
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._rlib import rposix, rraw, rswar

_SB_HINT_MAX = 65536
DEFAULT_STREAM_BUF_CAP = 262144
MAX_RAW_BUF_CAP = sys.maxint >> 1


class StreamError(Exception):
    """Raised by :class:`BufferedFdReader` on unexpected EOF or invalid counts."""

    _attrs_ = ['msg']

    def __init__(self, msg):
        self.msg = msg

    def __str__(self):
        return self.msg


class BufferedFdReader(object):
    """Raw-buffer binary POSIX fd reader with ``fstat``/``lseek``-accelerated skipping."""

    _attrs_ = ['fd', 'buf', 'cap', 'pos', 'end', '_file_size', '_freed']

    def __init__(self, fd, cap=65536):
        self._freed = True
        self.fd = fd
        self.cap = cap if cap >= 64 else 64
        self.buf = lltype.nullptr(rffi.CCHARP.TO)
        self.pos = 0
        self.end = 0
        self._file_size = -1
        try:
            st = os.fstat(fd)
            if stat.S_ISREG(st.st_mode):
                self._file_size = st.st_size
        except OSError:
            pass
        self.buf = rraw.alloc_raw_buf(self.cap)
        self._freed = False

    def free(self):
        if self._freed:
            return
        self._freed = True
        self.pos = 0
        self.end = 0
        if self.buf:
            rraw.free_raw_buf(self.buf)
            self.buf = lltype.nullptr(rffi.CCHARP.TO)

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.free()

    def __del__(self):
        self.free()

    def _refill(self):
        self.pos = 0
        self.end = 0
        got = rposix.raw_read(self.fd, self.buf, self.cap)
        self.end = got
        return got

    @always_inline
    def read_u8_or_eof(self):
        if self.pos >= self.end and self._refill() == 0:
            return -1
        b = ord(self.buf[self.pos])
        self.pos += 1
        return b

    def read_u8(self):
        b = self.read_u8_or_eof()
        if b < 0:
            raise StreamError("unexpected EOF")
        return b

    def read_bytes(self, n):
        if n < 0:
            raise StreamError("negative byte count %d" % n)
        if n == 0:
            return ""
        avail = self.end - self.pos
        if avail >= n:
            s = rraw.slice_buf(self.buf, self.pos, self.pos + n)
            self.pos += n
            return s
        hint = n if n < _SB_HINT_MAX else _SB_HINT_MAX
        sb = StringBuilder(hint)
        rem = n
        while rem > 0:
            if self.pos >= self.end and self._refill() == 0:
                raise StreamError("unexpected EOF")
            avail = self.end - self.pos
            take = rem if rem < avail else avail
            sb.append(rraw.slice_buf(self.buf, self.pos, self.pos + take))
            self.pos += take
            rem -= take
        return sb.build()

    def read_u16_le(self):
        s = self.read_bytes(2)
        return ord(s[0]) | (ord(s[1]) << 8)

    def read_u32_le(self):
        s = self.read_bytes(4)
        return rraw.unpack_u32_le_uint(s, 0)

    def read_u64_le(self):
        s = self.read_bytes(8)
        return rraw.unpack_u64_le_u64(s, 0)

    def read_cstr_or_eof(self):
        """Return a NUL-terminated string, or ``None`` on clean EOF before byte 0."""
        b = self.read_u8_or_eof()
        if b < 0:
            return None
        sb = StringBuilder()
        while b != 0:
            sb.append(chr(b))
            b = self.read_u8_or_eof()
            if b < 0:
                raise StreamError("unexpected EOF reading NUL-terminated string")
        return sb.build()

    def skip(self, n):
        if n < 0:
            raise StreamError("negative skip count %d" % n)
        rem = n
        avail = self.end - self.pos
        if avail >= rem:
            self.pos += rem
            return
        rem -= avail
        self.pos = 0
        self.end = 0
        if rem > 0 and self._file_size >= 0:
            try:
                cur = os.lseek(self.fd, 0, os.SEEK_CUR)
                if rem > self._file_size - cur:
                    raise StreamError("unexpected EOF skipping stream")
                os.lseek(self.fd, cur + rem, os.SEEK_SET)
                return
            except OSError:
                pass
        while rem > 0:
            if self._refill() == 0:
                raise StreamError("unexpected EOF skipping stream")
            take = rem if rem < self.end else self.end
            self.pos = take
            rem -= take

    def peek_buffered(self, max_bytes):
        """Inspect up to ``max_bytes`` already-buffered bytes without advancing
        ``self.pos``, returning ``(buf, start_pos, count)``."""
        if max_bytes <= 0:
            return self.buf, self.pos, 0
        avail = self.end - self.pos
        take = avail if avail < max_bytes else max_bytes
        return self.buf, self.pos, take

    def consume_buffered(self, count):
        """Advance ``self.pos`` by ``count`` bytes previously returned by
        :meth:`peek_buffered`."""
        if count > 0:
            self.pos += count

    def take_buffered(self, max_bytes):
        """Consume up to ``max_bytes`` already-buffered bytes without copying,
        returning ``(buf, start_pos, count)``."""
        buf, start, take = self.peek_buffered(max_bytes)
        self.pos = start + take
        return buf, start, take


def disk_file_fd(stream):
    """Return ``stream.fd`` if ``stream`` is an unguarded ``streamio.DiskFile``,
    or ``-1`` otherwise."""
    if isinstance(stream, streamio.DiskFile) and stream.signal_checker is None:
        return stream.fd
    return -1


@try_inline
def grow_raw_buf_if_full(buf, clen, cap, max_cap=MAX_RAW_BUF_CAP):
    """Double raw ``CCHARP`` ``buf`` if ``clen == cap``, raising ``OverflowError``
    if ``cap >= max_cap``."""
    if clen == cap:
        if cap >= max_cap:
            raise OverflowError("raw line buffer overflow")
        if cap <= 0:
            new_cap = 64 if max_cap >= 64 else max_cap
        elif cap > (max_cap >> 1):
            new_cap = max_cap
        else:
            new_cap = cap * 2
        buf = rraw.grow_raw_buf(buf, clen, new_cap)
        cap = new_cap
    return buf, cap


@always_inline
def slice_raw_line(buf, pos, limit):
    """Slice one line from raw ``buf[pos:limit]``, stripping trailing ``\\n`` and
    ``\\r\\n``, and return ``(line, nl_next)``."""
    nl_next = rswar.find_nl(buf, pos, limit)
    end = (
        nl_next - 1
        if nl_next > pos and rraw.load_u8(buf, nl_next - 1) == 10
        else nl_next
    )
    if end > pos and rraw.load_u8(buf, end - 1) == 13:
        end -= 1
    return rraw.slice_buf(buf, pos, end), nl_next


def find_line_splits(fd, body_start, total_end, nchunks):
    """Partition seekable fd range ``[body_start, total_end)`` into up to
    ``nchunks`` newline-aligned byte slices ``(starts, ends)``."""
    if body_start >= total_end or nchunks <= 1:
        return [body_start], [total_end]
    span = total_end - body_start
    span_q = span // nchunks
    span_r = span % nchunks
    probe_cap = 65536
    probe = rraw.alloc_raw_buf(probe_cap)
    starts = []
    ends = []
    prev = body_start
    try:
        k = 1
        while k < nchunks:
            guess = body_start + span_q * k + (span_r * k) // nchunks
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
                nxt = rswar.find_nl(probe, 0, got)
                if nxt < got or rraw.load_u8(probe, got - 1) == 10:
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
        rraw.free_raw_buf(probe)
    return starts, ends


def make_raw_fd_range_reader(
    on_lines, on_eof, buf_cap=DEFAULT_STREAM_BUF_CAP, max_cap=MAX_RAW_BUF_CAP,
):
    """Import-time factory creating a monomorphic sliding-window ``pread()``
    line-chunk reader over ``[start_off, end_off)``.

    ``on_lines(buf, last_nl, state) -> next_pos`` processes complete lines up to
    and including ``last_nl`` (returning ``< 0`` to stop early).
    ``on_eof(buf, rem, state)`` handles any trailing unterminated bytes at EOF.
    Raises ``OverflowError`` if a single line exceeds ``max_cap``.
    """
    init_cap = buf_cap if buf_cap >= 64 else 64

    def _read_range(fd, start_off, end_off, state):
        if start_off >= end_off:
            return
        cap = init_cap
        buf = rraw.alloc_raw_buf(cap)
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
                        on_eof(buf, rem, state)
                    return
                clen = rem + got
                last_nl = rswar.rfind_nl(buf, rem, clen)
                if last_nl < 0:
                    if off >= end_off:
                        on_eof(buf, clen, state)
                        return
                    if clen == cap:
                        buf, cap = grow_raw_buf_if_full(buf, clen, cap, max_cap)
                    rem = clen
                    continue
                pos = on_lines(buf, last_nl, state)
                if pos < 0:
                    return
                rem = clen - pos
                if rem > 0:
                    rraw.move_raw_buf(buf, 0, pos, rem)
        finally:
            rraw.free_raw_buf(buf)

    return _read_range
