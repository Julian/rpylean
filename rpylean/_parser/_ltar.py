"""
Streaming container reader for Lean `.ltar` archives (`LTAR`/`LTR2`/`LTR3`/`LTR4`).

Orchestrates `.ltar` framing (`_FdReader`), Zstandard dictionary discovery
(`rpylean._parser._ltar_dict`), and embedded `LGZ` `.olean` decoding
(`rpylean._parser._lgz`) directly into `FlatDAG` expression nodes and
`Declaration` objects.
"""

from __future__ import absolute_import

import os
import stat
import sys

from rpython.rlib import rstackovf
from rpython.rlib.objectmodel import we_are_translated
from rpython.rlib.rarithmetic import intmask, r_uint, r_ulonglong
from rpython.rlib.rstring import StringBuilder
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects._dag import FlatDAG
from rpylean._objects._levels import LEVEL_ZERO
from rpylean._objects._names import Name, name_dict
from rpylean._parser._lgz import (
    _SPECULATIVE_FALLBACK_MAX,
    _unpack_u32_le_uint,
    decode_lgz_stream,
    read_lgz_header,
)
from rpylean._parser._ltar_dict import (  # noqa: F401
    LEANGZ_DICT_ID,
    LEANGZ_DICT_SIZE,
    load_zstd_dict,
)
from rpylean._rlib import rposix, rraw, rzstd
from rpylean.exceptions import LtarError


_O_BINARY = getattr(os, "O_BINARY", 0)
_MAX_SIGNED = r_ulonglong(sys.maxint)
_SB_HINT_MAX = 65536


def is_ltar_magic(head):
    """Return True if ``head`` starts with a recognized `.ltar` magic header."""
    if len(head) < 4:
        return False
    m = head[:4]
    return m == "LTAR" or m == "LTR2" or m == "LTR3" or m == "LTR4"


def is_ltar_file(path):
    """Return True if ``path`` is a regular file starting with `.ltar` magic."""
    try:
        st = os.stat(path)
    except OSError:
        return False
    if not stat.S_ISREG(st.st_mode):
        return False
    try:
        fd = os.open(path, os.O_RDONLY | _O_BINARY, 0o644)
    except OSError:
        return False
    try:
        head = rposix.read_exact(fd, 4)
    except OSError:
        return False
    finally:
        rposix.close_quiet(fd)
    return head is not None and is_ltar_magic(head)


# ---- Container reader (`LTAR`/`LTR2`/`LTR3`/`LTR4`) -----------------------

class _FdReader(object):
    """Buffered raw-fd reader for `.ltar` framing headers."""

    _attrs_ = ['fd', 'buf', 'cap', 'pos', 'end', '_file_size', '_freed']

    def __init__(self, fd, cap=65536):
        self._freed = True
        self.fd = fd
        self.cap = cap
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
        self.buf = lltype.malloc(rffi.CCHARP.TO, cap, flavor='raw')
        self._freed = False

    def free(self):
        if self._freed:
            return
        self._freed = True
        if self.buf:
            lltype.free(self.buf, flavor='raw')
            self.buf = lltype.nullptr(rffi.CCHARP.TO)

    def _refill(self):
        self.pos = 0
        self.end = 0
        got = rposix.raw_read(self.fd, self.buf, self.cap)
        self.end = got
        return got

    def read_u8_or_eof(self):
        if self.pos >= self.end and self._refill() == 0:
            return -1
        b = ord(self.buf[self.pos])
        self.pos += 1
        return b

    def read_u8(self):
        b = self.read_u8_or_eof()
        if b < 0:
            raise LtarError("unexpected EOF in .ltar header")
        return b

    def read_bytes(self, n):
        if n < 0:
            raise LtarError("negative byte count %d in .ltar header" % n)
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
                raise LtarError("unexpected EOF in .ltar header")
            avail = self.end - self.pos
            take = rem if rem < avail else avail
            sb.append(rraw.slice_buf(self.buf, self.pos, self.pos + take))
            self.pos += take
            rem -= take
        return sb.build()

    def read_u64_le(self):
        s = self.read_bytes(8)
        lo = r_ulonglong(_unpack_u32_le_uint(s, 0))
        hi = r_ulonglong(_unpack_u32_le_uint(s, 4))
        return lo | (hi << 32)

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
                raise LtarError("unexpected EOF reading .ltar entry name")
        return sb.build()

    def skip(self, n):
        if n < 0:
            raise LtarError("negative skip count %d in .ltar" % n)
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
                    raise LtarError("unexpected EOF skipping .ltar entry")
                os.lseek(self.fd, cur + rem, os.SEEK_SET)
                return
            except OSError:
                pass
        while rem > 0:
            if self._refill() == 0:
                raise LtarError("unexpected EOF skipping .ltar entry")
            take = rem if rem < self.end else self.end
            self.pos = take
            rem -= take

    def open_zstd_stream(self, comp_size):
        """Open a bounded `ZstdStreamReader` for the next ``comp_size`` bytes,
        handing off any already-buffered bytes without seeking."""
        avail = self.end - self.pos
        take = avail if avail < comp_size else comp_size
        zr = rzstd.ZstdStreamReader(
            self.fd, comp_size=comp_size - take, env_var="RPYLEAN_LIBZSTD",
        )
        if take > 0:
            zr.prefill_raw(self.buf, self.pos, take)
            self.pos += take
        return zr


def _read_entry_name(fr, version, is_trace):
    """Read an `.ltar` entry name (with optional `v >= 2` ``base_idx`` byte).

    Returns ``(is_eof, name)``. Empty ``name`` with ``is_eof=False`` indicates
    a comment marker (followed by a NUL-terminated comment string).
    """
    has_base_idx = version >= 2 and not is_trace
    if has_base_idx:
        b = fr.read_u8_or_eof()
        if b < 0:
            return True, ""
    name = fr.read_cstr_or_eof()
    if name is None:
        if has_base_idx:
            raise LtarError("unexpected EOF reading .ltar entry name")
        return True, ""
    return False, name


def _skip_tlv_entry(fr, fixed_bytes):
    fr.skip(fixed_bytes)
    while True:
        tag = fr.read_u8()
        if tag == 0:
            return
        if 1 <= tag <= 5:
            fr.skip(8)
        elif tag == 6 or tag == 7:
            pass
        else:
            raise LtarError("unexpected .ltar TLV tag %d" % tag)


# ---- Public entry points --------------------------------------------------

class LtarResult(object):
    """Decoded contents of an `.ltar` archive."""

    _attrs_ = ['dag', 'declarations', 'num_nodes']

    def __init__(self, dag, declarations, num_nodes):
        self.dag = dag
        self.declarations = declarations
        self.num_nodes = num_nodes


def _size_initial_dag(uncomp_size, keep_binder_names):
    if (
        rposix.HAVE_MMAP_SHARED
        and not keep_binder_names
        and uncomp_size > (1 << 20)
    ):
        est = uncomp_size >> 4
        if est < 65536:
            est = 65536
        elif est > (1 << 30):
            est = 1 << 30
        try:
            return FlatDAG(
                est, [Name.ANONYMOUS], [LEVEL_ZERO],
                max_fallback_bytes=_SPECULATIVE_FALLBACK_MAX,
            )
        except MemoryError:
            pass
    dag = FlatDAG(65536, [Name.ANONYMOUS], [LEVEL_ZERO])
    if keep_binder_names:
        dag.enable_binder_names()
    return dag


def load_ltar_fd(fd, keep_binder_names=False):
    """Stream-decode all `.olean` entries from an open `.ltar` file descriptor.

    Returns an `LtarResult(dag, declarations, num_nodes)`. The caller owns
    ``result.dag`` and is responsible for calling ``result.dag.free()`` (or
    transferring it to an `Environment`).
    """
    fr = _FdReader(fd)
    ddicts = {}
    dag = None
    decls = []
    decl_by_name = name_dict()
    next_nid = 1
    found_olean = False

    try:
        try:
            magic = fr.read_bytes(4)
            if magic == "LTAR":
                version = 0
            elif magic == "LTR2":
                version = 1
            elif magic == "LTR3":
                version = 2
            elif magic == "LTR4":
                version = 3
            else:
                raise LtarError("unrecognized .ltar magic '%s'" % magic)

            if version <= 2:
                fr.read_u64_le()  # depHash
            else:
                has_hash = fr.read_u8()
                if has_hash == 1:
                    fr.read_u64_le()
                elif has_hash != 0:
                    raise LtarError("invalid LTR4 has_hash byte %d" % has_hash)

            entry_idx = 0
            while True:
                is_trace = entry_idx == 0
                eof, name = _read_entry_name(fr, version, is_trace)
                if eof:
                    break
                if name == "":
                    comment = fr.read_cstr_or_eof()
                    if comment is None:
                        raise LtarError("unexpected EOF reading .ltar comment")
                    continue
                entry_idx += 1

                kind = fr.read_u8()
                part_count = 1
                if kind == 5:
                    for _ in range(2):
                        peof, pname = _read_entry_name(fr, version, False)
                        if peof or pname == "":
                            raise LtarError(
                                "unexpected EOF or empty path in multi-part .olean"
                            )
                    part_count = 3

                if kind == 0 or kind == 1 or kind == 5:
                    comp_u64 = fr.read_u64_le()
                    if comp_u64 > _MAX_SIGNED:
                        raise LtarError("compressed entry size out of range")
                    comp_size = intmask(comp_u64)
                    if kind == 0:
                        fr.skip(comp_size)
                        continue
                    found_olean = True
                    zr = None
                    try:
                        zr = fr.open_zstd_stream(comp_size)
                        dict_id = zr.peek_dict_id()
                        if dict_id != r_uint(0):
                            dd = ddicts.get(dict_id, None)
                            if dd is None:
                                dd = load_zstd_dict(dict_id)
                                ddicts[dict_id] = dd
                            zr.set_ddict(dd)
                        uncomp_size = read_lgz_header(zr)
                        if dag is None:
                            dag = _size_initial_dag(uncomp_size, keep_binder_names)
                        next_nid = decode_lgz_stream(
                            zr, dag, next_nid, keep_binder_names,
                            decls, decl_by_name, uncomp_size, part_count,
                        )
                        if zr.comp_rem > 0:
                            fr.skip(zr.comp_rem)
                    except rzstd.ZstdError as e:
                        raise LtarError(e.msg)
                    finally:
                        if zr is not None:
                            zr.close()
                elif kind == 2 or kind == 3:
                    fr.skip(8)
                elif kind == 4:
                    _skip_tlv_entry(fr, 32)
                elif kind == 6:
                    _skip_tlv_entry(fr, 24)
                else:
                    raise LtarError("unsupported .ltar entry kind %d" % kind)

            if not found_olean or dag is None:
                dag = FlatDAG(16, [Name.ANONYMOUS], [LEVEL_ZERO])
                if keep_binder_names:
                    dag.enable_binder_names()
            else:
                dag.clear_intern_maps()
                dag.trim_mmap_tail(next_nid)
            result = LtarResult(dag, decls, next_nid)
            dag = None  # ownership transferred to caller
            return result
        except rstackovf.StackOverflow:
            rstackovf.check_stack_overflow()
            raise LtarError("LGZ nesting depth exceeded")
        except RuntimeError:
            if not we_are_translated():
                raise LtarError("LGZ nesting depth exceeded")
            raise
    finally:
        if dag is not None:
            dag.free()
        for dd in ddicts.itervalues():
            dd.free()
        fr.free()


def load_ltar_path(path, keep_binder_names=False):
    """Stream-decode an `.ltar` file at ``path`` into an `LtarResult`."""
    fd = os.open(path, os.O_RDONLY | _O_BINARY, 0o644)
    try:
        return load_ltar_fd(fd, keep_binder_names=keep_binder_names)
    finally:
        rposix.close_quiet(fd)
