"""
Streaming Zstandard decompression via dynamic ``dlopen``/``dlsym`` of
``libzstd`` (no build-time ``-lzstd`` dependency).

Designed for tight byte-oriented binary stream decoding:
`ZstdStreamReader` maintains a raw C output buffer so hot single-byte and
little-endian integer reads stay completely inline without allocating Python
strings per read.
"""

from __future__ import absolute_import

import os
import sys

from rpython.rlib.objectmodel import always_inline, dont_inline, not_rpython
from rpython.rlib.rarithmetic import intmask, r_uint, r_ulonglong
from rpython.rlib.rdynload import RTLD_LAZY, DLOpenError, dlclose, dlopen
from rpython.rlib.rstring import StringBuilder
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._rlib import rposix, rraw
from rpylean._rlib.rdynload import dlsym_as, shared_library_name

DEFAULT_IN_BUF_SIZE = 128 * 1024
DEFAULT_OUT_BUF_SIZE = 256 * 1024
_MIN_FRAME_HEADER_BYTES = 18  # ZSTD_FRAMEHEADERSIZE_MAX
_READ_BYTES_SB_HINT_MAX = 65536

#: Standard Zstandard dictionary magic (``0xEC30A437`` little-endian).
ZSTD_DICT_MAGIC = "\x37\xa4\x30\xec"


class ZstdError(Exception):
    """Raised when ``libzstd`` cannot be loaded or reports a stream error."""

    _attrs_ = ['msg']

    def __init__(self, msg):
        self.msg = msg

    def __str__(self):
        return self.msg


# Match `ZSTD_inBuffer` / `ZSTD_outBuffer` ABI directly as non-external
# `lltype.Struct`s so RPython emits their definitions without needing `<zstd.h>`.
_ZSTD_IN_BUFFER = lltype.Struct(
    "zstd_in_buffer",
    ("c_src", rffi.VOIDP),
    ("c_size", rffi.SIZE_T),
    ("c_pos", rffi.SIZE_T),
)
_ZSTD_OUT_BUFFER = lltype.Struct(
    "zstd_out_buffer",
    ("c_dst", rffi.VOIDP),
    ("c_size", rffi.SIZE_T),
    ("c_pos", rffi.SIZE_T),
)

_CREATE_DSTREAM = lltype.Ptr(lltype.FuncType([], rffi.VOIDP))
_FREE_DSTREAM = lltype.Ptr(lltype.FuncType([rffi.VOIDP], rffi.SIZE_T))
_INIT_DSTREAM = lltype.Ptr(lltype.FuncType([rffi.VOIDP], rffi.SIZE_T))
_DECOMPRESS_STREAM = lltype.Ptr(
    lltype.FuncType([rffi.VOIDP, rffi.VOIDP, rffi.VOIDP], rffi.SIZE_T)
)
_CREATE_DDICT = lltype.Ptr(
    lltype.FuncType([rffi.VOIDP, rffi.SIZE_T], rffi.VOIDP)
)
_FREE_DDICT = lltype.Ptr(lltype.FuncType([rffi.VOIDP], rffi.SIZE_T))
_REF_DDICT = lltype.Ptr(
    lltype.FuncType([rffi.VOIDP, rffi.VOIDP], rffi.SIZE_T)
)
_IS_ERROR = lltype.Ptr(lltype.FuncType([rffi.SIZE_T], rffi.UINT))
_GET_ERROR_NAME = lltype.Ptr(lltype.FuncType([rffi.SIZE_T], rffi.CCHARP))
_GET_DICT_ID_FROM_FRAME = lltype.Ptr(
    lltype.FuncType([rffi.VOIDP, rffi.SIZE_T], rffi.UINT)
)
_GET_DICT_ID_FROM_DICT = lltype.Ptr(
    lltype.FuncType([rffi.VOIDP, rffi.SIZE_T], rffi.UINT)
)

_IS_DARWIN = sys.platform == "darwin"
_IS_WIN32 = sys.platform == "win32"


def _candidate_library_paths(env_var=None):
    paths = []
    if env_var is not None and env_var:
        override = os.environ.get(env_var)
        if override:
            paths.append(override)
    paths.append(shared_library_name("zstd"))
    if _IS_DARWIN:
        paths.append("/opt/homebrew/lib/libzstd.dylib")
        paths.append("/usr/local/lib/libzstd.dylib")
        paths.append("/opt/local/lib/libzstd.dylib")
    elif not _IS_WIN32:
        paths.append("libzstd.so.1")
        paths.append("/usr/lib/libzstd.so.1")
        paths.append("/usr/lib64/libzstd.so.1")
        paths.append("/usr/local/lib/libzstd.so.1")
    return paths


class ZstdLib(object):
    """Resolved ``libzstd`` decompression function pointers cached per process."""

    _attrs_ = [
        'handle',
        'create_dstream', 'free_dstream', 'init_dstream', 'decompress_stream',
        'create_ddict', 'free_ddict', 'ref_ddict',
        'is_error', 'get_error_name',
        'get_dict_id_from_frame', 'get_dict_id_from_dict',
    ]

    def __init__(self, handle):
        self.handle = handle
        self.create_dstream = dlsym_as(
            handle, _CREATE_DSTREAM, "ZSTD_createDStream",
        )
        self.free_dstream = dlsym_as(
            handle, _FREE_DSTREAM, "ZSTD_freeDStream",
        )
        self.init_dstream = dlsym_as(
            handle, _INIT_DSTREAM, "ZSTD_initDStream",
        )
        self.decompress_stream = dlsym_as(
            handle, _DECOMPRESS_STREAM, "ZSTD_decompressStream",
        )
        self.create_ddict = dlsym_as(
            handle, _CREATE_DDICT, "ZSTD_createDDict",
        )
        self.free_ddict = dlsym_as(
            handle, _FREE_DDICT, "ZSTD_freeDDict",
        )
        self.ref_ddict = dlsym_as(
            handle, _REF_DDICT, "ZSTD_DCtx_refDDict",
        )
        self.is_error = dlsym_as(
            handle, _IS_ERROR, "ZSTD_isError",
        )
        self.get_error_name = dlsym_as(
            handle, _GET_ERROR_NAME, "ZSTD_getErrorName",
        )
        self.get_dict_id_from_frame = dlsym_as(
            handle, _GET_DICT_ID_FROM_FRAME, "ZSTD_getDictID_fromFrame",
        )
        self.get_dict_id_from_dict = dlsym_as(
            handle, _GET_DICT_ID_FROM_DICT, "ZSTD_getDictID_fromDict",
        )

    def check(self, code):
        if rffi.cast(lltype.Signed, self.is_error(code)) != 0:
            name_p = self.get_error_name(code)
            msg = rffi.charp2str(name_p) if name_p else "unknown zstd error"
            raise ZstdError("zstd error: " + msg)
        return code


class _LibState(object):
    _attrs_ = ['lib']

    def __init__(self):
        self.lib = None


_STATE = _LibState()


def get_lib(env_var=None):
    """Return the process-cached `ZstdLib`, dynamically loading ``libzstd``."""
    lib = _STATE.lib
    if lib is not None:
        return lib
    last_err = ""
    for path in _candidate_library_paths(env_var):
        try:
            handle = dlopen(path, RTLD_LAZY)
        except DLOpenError as e:
            last_err = str(e.msg)
            continue
        try:
            lib = ZstdLib(handle)
        except KeyError as e:
            dlclose(handle)
            last_err = "missing symbol %s in %s" % (str(e), path)
            continue
        _STATE.lib = lib
        return lib
    if env_var is not None and env_var:
        hint = " (set %s to override)" % env_var
    else:
        hint = ""
    raise ZstdError(
        "could not load libzstd%s; last error: %s" % (hint, last_err)
    )


class ZstdDDict(object):
    """Digested Zstandard decompression dictionary (``ZSTD_DDict *``)."""

    _attrs_ = ['_lib', 'ptr', 'dict_id', '_freed']

    def __init__(self, lib, ptr, dict_id):
        self._freed = True
        self._lib = lib
        self.ptr = ptr
        self.dict_id = dict_id
        self._freed = False

    @staticmethod
    def from_bytes(data, env_var=None):
        lib = get_lib(env_var)
        n = len(data)
        raw = rraw.alloc_raw_buf(n if n > 0 else 1)
        try:
            if n > 0:
                rraw.copy_str_to_raw_buf(raw, 0, data)
            vptr = rffi.cast(rffi.VOIDP, raw)
            sz = rffi.cast(rffi.SIZE_T, n)
            ptr = lib.create_ddict(vptr, sz)
            if not ptr:
                raise ZstdError("ZSTD_createDDict failed")
            did = rffi.cast(lltype.Unsigned, lib.get_dict_id_from_dict(vptr, sz))
            return ZstdDDict(lib, ptr, did)
        finally:
            rraw.free_raw_buf(raw)

    def free(self):
        if self._freed:
            return
        self._freed = True
        if self.ptr:
            self._lib.free_ddict(self.ptr)
            self.ptr = lltype.nullptr(rffi.VOIDP.TO)

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.free()

    def __del__(self):
        self.free()


class ZstdStreamReader(object):
    """Streaming Zstandard decompressor backed by raw C I/O buffers.

    Reads compressed bytes from a POSIX file descriptor ``fd`` (bounded to
    ``comp_size`` bytes when ``comp_size >= 0``, or until EOF when ``< 0``).
    Exposes ``out_buf``, ``out_pos``, and ``out_len`` directly for tight
    byte-oriented decoding.
    """

    _attrs_ = [
        '_lib', 'fd', 'comp_rem', '_bounded',
        'dstream', '_ddict_ref',
        'in_buf', 'in_cap', '_zin',
        'out_buf', 'out_cap', 'out_pos', 'out_len', '_zout',
        'eof', '_last_ret', '_freed',
    ]

    def __init__(
        self,
        fd,
        comp_size=-1,
        ddict=None,
        in_cap=DEFAULT_IN_BUF_SIZE,
        out_cap=DEFAULT_OUT_BUF_SIZE,
        env_var=None,
    ):
        self._freed = True
        self._lib = None
        self.fd = fd
        self._bounded = comp_size >= 0
        self.comp_rem = comp_size if comp_size >= 0 else 0
        self.dstream = lltype.nullptr(rffi.VOIDP.TO)
        self._ddict_ref = None
        self.in_buf = lltype.nullptr(rffi.CCHARP.TO)
        self.out_buf = lltype.nullptr(rffi.CCHARP.TO)
        self._zin = lltype.nullptr(_ZSTD_IN_BUFFER)
        self._zout = lltype.nullptr(_ZSTD_OUT_BUFFER)
        self.in_cap = 0
        self.out_cap = 0
        self.out_pos = 0
        self.out_len = 0
        self.eof = False
        self._last_ret = r_uint(0)

        lib = get_lib(env_var)
        self._lib = lib
        dstream = lib.create_dstream()
        if not dstream:
            raise ZstdError("ZSTD_createDStream failed")
        self.dstream = dstream
        self._freed = False
        try:
            lib.check(lib.init_dstream(dstream))
            if ddict is not None:
                self.set_ddict(ddict)
            if in_cap < 64:
                in_cap = 64
            if out_cap < 64:
                out_cap = 64
            self.in_cap = in_cap
            self.out_cap = out_cap
            self.in_buf = rraw.alloc_raw_buf(in_cap)
            self.out_buf = rraw.alloc_raw_buf(out_cap)
            self._zin = lltype.malloc(_ZSTD_IN_BUFFER, flavor='raw')
            self._zout = lltype.malloc(_ZSTD_OUT_BUFFER, flavor='raw')
            self._zin.c_src = rffi.cast(rffi.VOIDP, self.in_buf)
            self._zin.c_size = rffi.cast(rffi.SIZE_T, 0)
            self._zin.c_pos = rffi.cast(rffi.SIZE_T, 0)
            self._zout.c_dst = rffi.cast(rffi.VOIDP, self.out_buf)
            self._zout.c_size = rffi.cast(rffi.SIZE_T, out_cap)
            self._zout.c_pos = rffi.cast(rffi.SIZE_T, 0)
        except BaseException:
            self.close()
            raise

    @staticmethod
    def from_fd_reader(reader, comp_size, ddict=None, env_var=None):
        """Open a bounded ``ZstdStreamReader`` for the next ``comp_size`` bytes
        from a buffered fd reader (e.g. :class:`rbufio.BufferedFdReader`),
        handing off any already-buffered bytes without seeking."""
        if comp_size < 0:
            raise ZstdError("negative compressed size %d" % comp_size)
        buf, pos, take = reader.peek_buffered(comp_size)
        in_cap = take if take > DEFAULT_IN_BUF_SIZE else DEFAULT_IN_BUF_SIZE
        zr = ZstdStreamReader(
            reader.fd, comp_size=comp_size - take, ddict=ddict,
            in_cap=in_cap, env_var=env_var,
        )
        try:
            if take > 0:
                zr.prefill_raw(buf, pos, take)
        except BaseException:
            zr.close()
            raise
        reader.consume_buffered(take)
        return zr

    @staticmethod
    @not_rpython
    def from_bytes(data, ddict=None, out_cap=DEFAULT_OUT_BUF_SIZE, env_var=None):
        n = len(data)
        reader = ZstdStreamReader(
            -1, comp_size=0, ddict=ddict,
            in_cap=n if n > 64 else 64, out_cap=out_cap, env_var=env_var,
        )
        if n > 0:
            rraw.copy_str_to_raw_buf(reader.in_buf, 0, data)
            reader._zin.c_size = rffi.cast(rffi.SIZE_T, n)
            reader._zin.c_pos = rffi.cast(rffi.SIZE_T, 0)
        return reader

    def close(self):
        if self._freed:
            return
        self._freed = True
        self.out_pos = 0
        self.out_len = 0
        self.eof = True
        if self.dstream and self._lib is not None:
            self._lib.free_dstream(self.dstream)
            self.dstream = lltype.nullptr(rffi.VOIDP.TO)
        self._ddict_ref = None
        if self.in_buf:
            rraw.free_raw_buf(self.in_buf)
            self.in_buf = lltype.nullptr(rffi.CCHARP.TO)
        if self.out_buf:
            rraw.free_raw_buf(self.out_buf)
            self.out_buf = lltype.nullptr(rffi.CCHARP.TO)
        if self._zin:
            lltype.free(self._zin, flavor='raw')
            self._zin = lltype.nullptr(_ZSTD_IN_BUFFER)
        if self._zout:
            lltype.free(self._zout, flavor='raw')
            self._zout = lltype.nullptr(_ZSTD_OUT_BUFFER)

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.close()

    def __del__(self):
        self.close()

    def prefill_raw(self, src, src_off, n):
        """Seed ``in_buf`` with ``n`` compressed bytes already read from ``fd``.

        Must be called before any decompression or `peek_dict_id` call, with
        ``n <= self.in_cap``.
        """
        if n <= 0:
            return
        if n > self.in_cap:
            raise ZstdError("prefill exceeds zstd input buffer capacity")
        rraw.copy_slice_to_raw_buf(self.in_buf, 0, src, src_off, n)
        self._zin.c_src = rffi.cast(rffi.VOIDP, self.in_buf)
        self._zin.c_size = rffi.cast(rffi.SIZE_T, n)
        self._zin.c_pos = rffi.cast(rffi.SIZE_T, 0)

    def _read_in_chunk(self, offset):
        space = self.in_cap - offset
        if self._bounded:
            if self.comp_rem <= 0:
                return 0
            want = space if space < self.comp_rem else self.comp_rem
        else:
            want = space
        if want <= 0:
            return 0
        dst = rffi.ptradd(self.in_buf, offset) if offset > 0 else self.in_buf
        got = rposix.raw_read(self.fd, dst, want)
        if got == 0:
            if self._bounded and self.comp_rem > 0:
                raise ZstdError("unexpected EOF in compressed zstd stream")
            return 0
        if self._bounded:
            self.comp_rem -= got
        return got

    def _fill_input(self):
        if self.fd < 0:
            return 0
        got = self._read_in_chunk(0)
        if got == 0:
            return 0
        self._zin.c_src = rffi.cast(rffi.VOIDP, self.in_buf)
        self._zin.c_size = rffi.cast(rffi.SIZE_T, got)
        self._zin.c_pos = rffi.cast(rffi.SIZE_T, 0)
        return got

    def peek_dict_id(self):
        """Return the zstd dictionary ID required by the upcoming frame (or 0).

        Ensures at least ``ZSTD_FRAMEHEADERSIZE_MAX`` (18) compressed bytes are
        buffered (when available) before querying ``ZSTD_getDictID_fromFrame``
        so short prefills or pipe reads never misreport ``0``.
        """
        zin = self._zin
        in_pos = rffi.cast(lltype.Signed, zin.c_pos)
        in_size = rffi.cast(lltype.Signed, zin.c_size)
        avail = in_size - in_pos
        if avail < _MIN_FRAME_HEADER_BYTES and self.fd >= 0:
            if avail > 0 and in_pos > 0:
                rraw.move_raw_buf(self.in_buf, 0, in_pos, avail)
            elif avail < 0:
                avail = 0
            while avail < _MIN_FRAME_HEADER_BYTES:
                got = self._read_in_chunk(avail)
                if got == 0:
                    break
                avail += got
            zin.c_src = rffi.cast(rffi.VOIDP, self.in_buf)
            zin.c_size = rffi.cast(rffi.SIZE_T, avail)
            zin.c_pos = rffi.cast(rffi.SIZE_T, 0)
            in_pos = 0
        if avail <= 0:
            return r_uint(0)
        src_p = rffi.cast(rffi.VOIDP, rffi.ptradd(self.in_buf, in_pos))
        return rffi.cast(
            lltype.Unsigned,
            self._lib.get_dict_id_from_frame(src_p, rffi.cast(rffi.SIZE_T, avail)),
        )

    def set_ddict(self, ddict):
        """Bind a `ZstdDDict` to this stream before decoding starts."""
        ptr = ddict.ptr if ddict is not None else lltype.nullptr(rffi.VOIDP.TO)
        self._lib.check(self._lib.ref_ddict(self.dstream, ptr))
        self._ddict_ref = ddict

    @dont_inline
    def refill(self):
        """Decompress more data into ``out_buf``; sets ``eof`` if none left."""
        self.out_pos = 0
        self.out_len = 0
        if self.eof:
            return
        zin = self._zin
        zout = self._zout
        lib = self._lib
        dstream = self.dstream
        zout_vp = rffi.cast(rffi.VOIDP, zout)
        zin_vp = rffi.cast(rffi.VOIDP, zin)
        while self.out_len == 0:
            in_pos = rffi.cast(lltype.Signed, zin.c_pos)
            in_size = rffi.cast(lltype.Signed, zin.c_size)
            no_more_in = False
            if in_pos >= in_size:
                got = self._fill_input()
                if got == 0:
                    if self._last_ret == r_uint(0):
                        self.eof = True
                        return
                    no_more_in = True
            zout.c_dst = rffi.cast(rffi.VOIDP, self.out_buf)
            zout.c_size = rffi.cast(rffi.SIZE_T, self.out_cap)
            zout.c_pos = rffi.cast(rffi.SIZE_T, 0)
            ret_sz = lib.decompress_stream(dstream, zout_vp, zin_vp)
            lib.check(ret_sz)
            ret_u = rffi.cast(lltype.Unsigned, ret_sz)
            self._last_ret = ret_u
            produced = rffi.cast(lltype.Signed, zout.c_pos)
            self.out_len = produced
            if produced > 0:
                return
            if no_more_in:
                if ret_u == r_uint(0):
                    self.eof = True
                    return
                raise ZstdError("truncated zstd frame")

    @dont_inline
    def _ensure_data(self):
        self.refill()
        if self.out_pos >= self.out_len:
            raise ZstdError("unexpected EOF in decompressed stream")

    @always_inline
    def read_u8(self):
        pos = self.out_pos
        if pos < self.out_len:
            b = ord(self.out_buf[pos])
            self.out_pos = pos + 1
            return b
        return self._read_u8_slow()

    @dont_inline
    def _read_u8_slow(self):
        self._ensure_data()
        pos = self.out_pos
        b = ord(self.out_buf[pos])
        self.out_pos = pos + 1
        return b

    def read_bytes(self, n):
        """Read exactly ``n`` decompressed bytes and return them as a ``str``."""
        if n < 0:
            raise ZstdError("negative byte count %d" % n)
        if n == 0:
            return ""
        avail = self.out_len - self.out_pos
        if avail >= n:
            s = rraw.slice_buf(self.out_buf, self.out_pos, self.out_pos + n)
            self.out_pos += n
            return s
        hint = n if n < _READ_BYTES_SB_HINT_MAX else _READ_BYTES_SB_HINT_MAX
        sb = StringBuilder(hint)
        rem = n
        while rem > 0:
            if self.out_pos >= self.out_len:
                self._ensure_data()
            avail = self.out_len - self.out_pos
            take = rem if rem < avail else avail
            sb.append(
                rraw.slice_buf(self.out_buf, self.out_pos, self.out_pos + take)
            )
            self.out_pos += take
            rem -= take
        return sb.build()

    def skip(self, n):
        """Discard exactly ``n`` decompressed bytes."""
        if n < 0:
            raise ZstdError("negative skip count %d" % n)
        rem = n
        while rem > 0:
            if self.out_pos >= self.out_len:
                self._ensure_data()
            avail = self.out_len - self.out_pos
            take = rem if rem < avail else avail
            self.out_pos += take
            rem -= take

    def read_cstr(self):
        """Read a NUL-terminated byte string (consuming the trailing NUL)."""
        sb = StringBuilder()
        while True:
            if self.out_pos >= self.out_len:
                self._ensure_data()
            buf = self.out_buf
            start = self.out_pos
            end = self.out_len
            i = start
            while i < end and buf[i] != '\x00':
                i += 1
            if i > start:
                sb.append(rraw.slice_buf(buf, start, i))
            if i < end:
                self.out_pos = i + 1
                return sb.build()
            self.out_pos = end

    def skip_cstr(self):
        """Discard a NUL-terminated byte string (consuming the trailing NUL)."""
        while True:
            if self.out_pos >= self.out_len:
                self._ensure_data()
            buf = self.out_buf
            end = self.out_len
            i = self.out_pos
            while i < end and buf[i] != '\x00':
                i += 1
            if i < end:
                self.out_pos = i + 1
                return
            self.out_pos = end

    @always_inline
    def read_u16_le(self):
        pos = self.out_pos
        if rraw.IS_LITTLE_ENDIAN and pos + 2 <= self.out_len:
            val = intmask(rraw.load_u16(self.out_buf, pos))
            self.out_pos = pos + 2
            return val
        return self._read_u16_le_slow()

    @dont_inline
    def _read_u16_le_slow(self):
        b0 = self.read_u8()
        b1 = self.read_u8()
        return b0 | (b1 << 8)

    @always_inline
    def read_u32_le(self):
        pos = self.out_pos
        if rraw.IS_LITTLE_ENDIAN and pos + 4 <= self.out_len:
            val = rraw.load_u32(self.out_buf, pos)
            self.out_pos = pos + 4
            return val
        return self._read_u32_le_slow()

    @dont_inline
    def _read_u32_le_slow(self):
        b0 = r_uint(self.read_u8())
        b1 = r_uint(self.read_u8())
        b2 = r_uint(self.read_u8())
        b3 = r_uint(self.read_u8())
        return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)

    @always_inline
    def read_u64_le(self):
        pos = self.out_pos
        if rraw.IS_64BIT and rraw.IS_LITTLE_ENDIAN and pos + 8 <= self.out_len:
            val = r_ulonglong(rraw.load_u64(self.out_buf, pos))
            self.out_pos = pos + 8
            return val
        return self._read_u64_le_slow()

    @dont_inline
    def _read_u64_le_slow(self):
        lo = r_ulonglong(self.read_u32_le())
        hi = r_ulonglong(self.read_u32_le())
        return lo | (hi << 32)

    @always_inline
    def read_i8(self):
        return rffi.cast(lltype.Signed, rffi.cast(rffi.SIGNEDCHAR, self.read_u8()))

    @always_inline
    def read_i16_le(self):
        return rffi.cast(lltype.Signed, rffi.cast(rffi.SHORT, self.read_u16_le()))

    @always_inline
    def read_i32_le(self):
        return rffi.cast(lltype.Signed, rffi.cast(rffi.INT, self.read_u32_le()))

    @always_inline
    def read_i64_le(self):
        return intmask(self.read_u64_le())

    @not_rpython
    def read_all(self):
        """Decompress and return all remaining bytes as a ``str``."""
        sb = StringBuilder()
        while True:
            if self.out_pos >= self.out_len:
                self.refill()
                if self.out_pos >= self.out_len:
                    return sb.build()
            sb.append(rraw.slice_buf(self.out_buf, self.out_pos, self.out_len))
            self.out_pos = self.out_len


# ---- Test/utility helpers (not translated into production binary) ---------

@not_rpython
def compress_bytes(data, level=3, dict_bytes=None, env_var=None):
    """Compress ``data`` into a Zstandard frame (optionally with ``dict_bytes``)."""
    lib = get_lib(env_var)
    h = lib.handle
    c_bound = dlsym_as(
        h, lltype.Ptr(lltype.FuncType([rffi.SIZE_T], rffi.SIZE_T)),
        "ZSTD_compressBound",
    )
    c_create = dlsym_as(
        h, lltype.Ptr(lltype.FuncType([], rffi.VOIDP)),
        "ZSTD_createCCtx",
    )
    c_free = dlsym_as(
        h, lltype.Ptr(lltype.FuncType([rffi.VOIDP], rffi.SIZE_T)),
        "ZSTD_freeCCtx",
    )
    c_dict = dlsym_as(
        h,
        lltype.Ptr(lltype.FuncType(
            [
                rffi.VOIDP, rffi.VOIDP, rffi.SIZE_T,
                rffi.VOIDP, rffi.SIZE_T, rffi.VOIDP, rffi.SIZE_T, rffi.INT,
            ],
            rffi.SIZE_T,
        )),
        "ZSTD_compress_usingDict",
    )
    n = len(data)
    bound_sz = c_bound(rffi.cast(rffi.SIZE_T, n))
    lib.check(bound_sz)
    bound = rffi.cast(lltype.Signed, bound_sz)
    if bound < 64:
        bound = 64
    src = lltype.nullptr(rffi.CCHARP.TO)
    dst = lltype.nullptr(rffi.CCHARP.TO)
    dbuf = lltype.nullptr(rffi.CCHARP.TO)
    cctx = lltype.nullptr(rffi.VOIDP.TO)
    try:
        src = rraw.alloc_raw_buf(n if n > 0 else 1)
        dst = rraw.alloc_raw_buf(bound)
        if n > 0:
            rraw.copy_str_to_raw_buf(src, 0, data)
        if dict_bytes is not None and len(dict_bytes) > 0:
            dn = len(dict_bytes)
            dbuf = rraw.alloc_raw_buf(dn)
            rraw.copy_str_to_raw_buf(dbuf, 0, dict_bytes)
            dptr = rffi.cast(rffi.VOIDP, dbuf)
        else:
            dn = 0
            dptr = lltype.nullptr(rffi.VOIDP.TO)
        cctx = c_create()
        if not cctx:
            raise ZstdError("ZSTD_createCCtx failed")
        res = c_dict(
            cctx,
            rffi.cast(rffi.VOIDP, dst), rffi.cast(rffi.SIZE_T, bound),
            rffi.cast(rffi.VOIDP, src), rffi.cast(rffi.SIZE_T, n),
            dptr, rffi.cast(rffi.SIZE_T, dn),
            rffi.cast(rffi.INT, level),
        )
        lib.check(res)
        return rraw.slice_buf(dst, 0, rffi.cast(lltype.Signed, res))
    finally:
        if cctx:
            c_free(cctx)
        if dbuf:
            rraw.free_raw_buf(dbuf)
        if src:
            rraw.free_raw_buf(src)
        if dst:
            rraw.free_raw_buf(dst)


@not_rpython
def decompress_bytes(data, ddict=None, env_var=None):
    """Decompress a complete Zstandard byte string."""
    with ZstdStreamReader.from_bytes(data, ddict=ddict, env_var=env_var) as zr:
        return zr.read_all()
