"""
Streaming reader for Lean `.ltar` archives (`LTAR`/`LTR2`/`LTR3`/`LTR4`) and
embedded `LGZ` (`LGZ!`/`LGZ1`/`LGZ2`/`LGZ3`) compressed `.olean` payloads.

Decodes zstd-compressed `LGZ` bytecode directly into `FlatDAG` expression nodes
and `Declaration` objects without reconstructing a monolithic `.olean` image on
disk or in memory.
"""

from __future__ import absolute_import

import os
import stat
import sys

from rpython.rlib import rstackovf
from rpython.rlib.listsort import TimSort
from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    newlist_hint,
    specialize,
    we_are_translated,
)
from rpython.rlib.rarithmetic import intmask, ovfcheck, r_uint, r_ulonglong
from rpython.rlib.rbigint import rbigint
from rpython.rlib.rfile import create_popen_file
from rpython.rlib.rstring import StringBuilder
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects._dag import (
    DAG_FORALL,
    DAG_LAM,
    DAG_SHARED_BIT,
    FlatDAG,
)
from rpylean._objects._decls import RecRule, _freeze_level_names
from rpylean._objects._exprs import (
    _BINDER_DEFAULT,
    _BINDER_IMPLICIT,
    _BINDER_INSTANCE,
    _BINDER_STRICT_IMPLICIT,
    _LOOSE_MASK,
    _mk_litnat,
    _mk_litstr,
)
from rpylean._objects._flat_names import FlatNames
from rpylean._objects._levels import LEVEL_ZERO, level_imax, level_max
from rpylean._objects._names import Name, name_dict
from rpylean._rlib import rposix, rraw, rzstd
from rpylean._rlib.rraw import (
    U32_ARRAY as _U32_ARRAY,
    U8_ARRAY as _U8_ARRAY,
    alloc_u32_mmap as _alloc_u32_mmap,
    alloc_u8_mmap as _alloc_u8_mmap,
    free_u32_mmap as _free_u32_mmap,
    free_u8_mmap as _free_u8_mmap,
    grow_u32_mmap as _grow_u32_mmap,
    grow_u8_mmap as _grow_u8_mmap,
    s32 as _s32,
    u32 as _u32,
)
from rpylean.exceptions import LtarError
from rpylean.objects import (
    HINT_ABBREV,
    HINT_OPAQUE,
    SAFETY_PARTIAL,
    SAFETY_SAFE,
    SAFETY_UNSAFE,
)


_IS_WIN32 = sys.platform == "win32"
_O_BINARY = getattr(os, "O_BINARY", 0)
_MAX_SIGNED = r_ulonglong(sys.maxint)
_MAX_LGZ_DEPTH = 32768
_MAX_MPZ_LIMBS = 4096
_MAX_PROJ_IDX = (1 << 31) - 1
_MAX_NAME_STR_LEN = (1 << 28) - 1
_MAX_NAME_STR_TOTAL = (1 << 30) - 1
_SB_HINT_MAX = 65536
_SPECULATIVE_FALLBACK_MAX = 16 * 1024 * 1024

#: Known Lean `leangz` Zstandard dictionary ID and exact byte length.
LEANGZ_DICT_ID = r_uint(0x5F4737D2)
LEANGZ_DICT_SIZE = 486250

#: Backref value tags stored in `_BackrefTable.kinds`.
_BK_NONE = 0
_BK_EXPR = 1
_BK_NAME = 2
_BK_LEVEL = 3
_BK_STR = 4
_BK_SCALAR = 5
_BK_MPZ = 6
_BK_OBJ = 7
_BK_DECL = 8
_BK_CVAL = 9
_BK_CONSTANTS_ARR = 10

_BINDER_STYLES = [
    _BINDER_DEFAULT,
    _BINDER_IMPLICIT,
    _BINDER_STRICT_IMPLICIT,
    _BINDER_INSTANCE,
]

_SAFETY_FROM_LEAN = [
    SAFETY_UNSAFE,
    SAFETY_SAFE,
    SAFETY_PARTIAL,
]

# Expected object-field counts for ConstantInfo tags 0..7:
# AxiomVal, DefinitionVal, TheoremVal, OpaqueVal, QuotVal,
# InductiveVal, ConstructorVal, RecursorVal.
_CI_EXPECTED_NOBJS = [1, 4, 3, 3, 1, 6, 5, 7]

_SCALAR_NAT_MASK = (
    r_uint(0x7FFFFFFFFFFFFFFF) if rraw.IS_64BIT else r_uint(0x7FFFFFFF)
)


@always_inline
def _unbox_scalar_nat(val):
    """Recover the unsigned 63-bit Lean scalar `Nat` from `leangz`'s
    signed-shifted ``i64`` encoding (``lean_unbox(((val << 1) | 1))``)."""
    return intmask(r_uint(val) & _SCALAR_NAT_MASK)


@always_inline
def _unpack_u32_le_uint(s, pos):
    """Unpack a little-endian unsigned 32-bit word as `r_uint` (32-bit safe)."""
    return (
        r_uint(ord(s[pos]))
        | (r_uint(ord(s[pos + 1])) << 8)
        | (r_uint(ord(s[pos + 2])) << 16)
        | (r_uint(ord(s[pos + 3])) << 24)
    )


@always_inline
def _sc_byte(sc0, shift):
    return intmask((sc0 >> shift) & r_ulonglong(0xFF))


def _limbs_to_bigint(lo_limbs, hi_limbs, start, end):
    """Convert little-endian 64-bit limbs ``[start, end)`` to `rbigint` in
    ``O(N log N)`` time via divide-and-conquer (32-bit safe)."""
    count = end - start
    if count <= 1:
        hi = hi_limbs[start]
        lo = lo_limbs[start]
        r = rbigint.fromint(intmask(hi >> 16))
        r = r.lshift(16).add(rbigint.fromint(intmask(hi & r_uint(0xFFFF))))
        r = r.lshift(16).add(rbigint.fromint(intmask(lo >> 16)))
        return r.lshift(16).add(rbigint.fromint(intmask(lo & r_uint(0xFFFF))))
    mid = start + (count >> 1)
    low = _limbs_to_bigint(lo_limbs, hi_limbs, start, mid)
    high = _limbs_to_bigint(lo_limbs, hi_limbs, mid, end)
    return high.lshift((mid - start) << 6).add(low)


@always_inline
@specialize.argtype(0, 1)
def _append_idx(lst, item):
    idx = len(lst)
    lst.append(item)
    return idx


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


# ---- Dictionary discovery -------------------------------------------------

def _read_file_bytes(path):
    try:
        st = os.stat(path)
    except OSError:
        return None
    if not stat.S_ISREG(st.st_mode):
        return None
    try:
        fd = os.open(path, os.O_RDONLY | _O_BINARY, 0o644)
    except OSError:
        return None
    try:
        return rposix.read_all(fd)
    except OSError:
        return None
    finally:
        rposix.close_quiet(fd)


def _write_file_bytes_quiet(path, data):
    tmp = "%s.tmp.%d" % (path, os.getpid())
    created = False
    try:
        fd = os.open(
            tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | _O_BINARY, 0o644,
        )
        created = True
        try:
            rposix.write_all(fd, data)
        finally:
            rposix.close_quiet(fd)
        os.rename(tmp, path)
    except OSError:
        if created:
            try:
                os.unlink(tmp)
            except OSError:
                pass


def _extract_dict_from_binary(bin_path, dict_id, expected_size):
    data = _read_file_bytes(bin_path)
    if data is None or len(data) < expected_size:
        return None
    needle = rzstd.ZSTD_DICT_MAGIC + rraw.pack_u32_le(intmask(dict_id))
    off = data.find(needle)
    if off < 0 or off + expected_size > len(data):
        return None
    return data[off : off + expected_size]


def _add_candidate_path(out, seen, p):
    if p and p not in seen:
        seen[p] = None
        out.append(p)


def _bin_leantar(prefix):
    return os.path.join(prefix, "bin" + os.sep + "leantar")


def _passive_leantar_paths():
    """Collect candidate ``leantar`` paths using only passive filesystem/env
    lookups (never spawning subprocesses)."""
    out = []
    seen = {}
    prefix = os.environ.get("LEAN_PREFIX")
    if prefix:
        _add_candidate_path(out, seen, _bin_leantar(prefix))

    path_env = os.environ.get("PATH")
    if path_env:
        for d in path_env.split(os.pathsep):
            if d:
                _add_candidate_path(out, seen, os.path.join(d, "leantar"))

    elan_dirs = []
    elan_home = os.environ.get("ELAN_HOME")
    if elan_home:
        elan_dirs.append(os.path.join(elan_home, "toolchains"))
    xdg_data = os.environ.get("XDG_DATA_HOME")
    if xdg_data:
        elan_dirs.append(os.path.join(xdg_data, "elan" + os.sep + "toolchains"))
    home = os.environ.get("HOME")
    if home:
        elan_dirs.append(os.path.join(home, ".elan" + os.sep + "toolchains"))
        elan_dirs.append(
            os.path.join(
                home,
                ".local" + os.sep + "share" + os.sep + "elan" + os.sep + "toolchains",
            ),
        )
    for tc_root in elan_dirs:
        try:
            entries = os.listdir(tc_root)
        except OSError:
            continue
        TimSort(entries).sort()
        i = len(entries) - 1
        while i >= 0:
            _add_candidate_path(
                out, seen, _bin_leantar(os.path.join(tc_root, entries[i])),
            )
            i -= 1
    return out


def _popen_lean_leantar_path():
    cmd = "lean --print-prefix 2>NUL" if _IS_WIN32 else "lean --print-prefix 2>/dev/null"
    try:
        pipe = create_popen_file(cmd, "r")
    except OSError:
        return ""
    line = ""
    try:
        try:
            line = pipe.readline().strip()
        except OSError:
            line = ""
    finally:
        try:
            pipe.close()
        except OSError:
            pass
    return _bin_leantar(line) if line else ""


_HEX_DIGITS = "0123456789abcdef"


def _hex8(val):
    """Format an unsigned 32-bit integer as 8 lowercase hex digits."""
    v = r_uint(val)
    chars = ['0'] * 8
    i = 7
    while i >= 0:
        chars[i] = _HEX_DIGITS[intmask(v & r_uint(0xF))]
        v >>= 4
        i -= 1
    return "".join(chars)


def _dict_cache_path(dict_id, create=False):
    cdir = rposix.user_cache_dir("rpylean", create=create)
    if not cdir:
        return ""
    return os.path.join(cdir, "zstd_dict_%s.bin" % _hex8(dict_id))


def _try_ddict_from_bytes(data, dict_id):
    if data is None or len(data) < 8:
        return None
    try:
        dd = rzstd.ZstdDDict.from_bytes(data, env_var="RPYLEAN_LIBZSTD")
    except rzstd.ZstdError:
        return None
    if dd.dict_id == dict_id:
        return dd
    dd.free()
    return None


def _try_extract_and_cache(cand, dict_id):
    data = _extract_dict_from_binary(cand, dict_id, LEANGZ_DICT_SIZE)
    if data is None:
        return None
    dd = _try_ddict_from_bytes(data, dict_id)
    if dd is not None:
        save_path = _dict_cache_path(dict_id, create=True)
        if save_path:
            _write_file_bytes_quiet(save_path, data)
    return dd


def load_zstd_dict(dict_id, dict_path=None):
    """Locate and digest the Zstandard dictionary matching ``dict_id``."""
    explicit = dict_path if dict_path else os.environ.get("RPYLEAN_ZSTD_DICT")
    if explicit:
        data = _read_file_bytes(explicit)
        if data is None:
            raise LtarError("could not read zstd dictionary at %s" % explicit)
        dd = rzstd.ZstdDDict.from_bytes(data, env_var="RPYLEAN_LIBZSTD")
        if dd.dict_id != r_uint(0) and dd.dict_id != dict_id:
            got = dd.dict_id
            dd.free()
            raise LtarError(
                "zstd dictionary at %s has id 0x%s, expected 0x%s"
                % (explicit, _hex8(got), _hex8(dict_id))
            )
        return dd

    cpath = _dict_cache_path(dict_id, create=False)
    if cpath:
        dd = _try_ddict_from_bytes(_read_file_bytes(cpath), dict_id)
        if dd is not None:
            return dd

    if dict_id == LEANGZ_DICT_ID:
        for cand in _passive_leantar_paths():
            dd = _try_extract_and_cache(cand, dict_id)
            if dd is not None:
                return dd
        # Fallback: ask `lean --print-prefix` only if passive lookup missed.
        popen_cand = _popen_lean_leantar_path()
        if popen_cand:
            dd = _try_extract_and_cache(popen_cand, dict_id)
            if dd is not None:
                return dd

    raise LtarError(
        "zstd dictionary 0x%s not found (install Lean/leantar or set "
        "RPYLEAN_ZSTD_DICT)" % _hex8(dict_id)
    )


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


def _read_lgz_header(zr):
    """Read and validate the `LGZ!`..`LGZ3` header, returning ``uncomp_size``."""
    magic = zr.read_bytes(4)
    if magic != "LGZ!" and magic != "LGZ1" and magic != "LGZ2" and magic != "LGZ3":
        raise LtarError("unexpected LGZ magic '%s'" % magic)
    zr.read_u32_le()  # lean_base_off
    uncomp_u64 = zr.read_u64_le()
    if uncomp_u64 > _MAX_SIGNED:
        raise LtarError("LGZ uncompressed size out of range")
    uncomp_size = intmask(uncomp_u64)
    if magic != "LGZ!":
        zr.skip(40)  # git hash (LGZ1/LGZ2/LGZ3)
    if magic == "LGZ2" or magic == "LGZ3":
        zr.read_u8()  # flags
        zr.skip(33 if zr.read_u8() == 0 else 3)
    return uncomp_size


# ---- Unmanaged 5 B/entry backref table (`0xff` objects) -------------------

class _BackrefTable(object):
    """Flat unmanaged table of `0xff`-shared LGZ objects (5 bytes/entry)."""

    _attrs_ = ['kinds', 'vals', 'length', 'cap', '_k_mmap', '_v_mmap', '_freed']

    def __init__(self, initial_cap, max_fallback_bytes=0):
        self._freed = True
        self.kinds = lltype.nullptr(_U8_ARRAY)
        self.vals = lltype.nullptr(_U32_ARRAY)
        self.length = 0
        self.cap = 0
        self._k_mmap = 0
        self._v_mmap = 0
        cap = initial_cap if initial_cap >= 1024 else 1024
        try:
            self.kinds, self._k_mmap = _alloc_u8_mmap(
                cap, max_fallback_bytes=max_fallback_bytes,
            )
            self.vals, self._v_mmap = _alloc_u32_mmap(
                cap, max_fallback_bytes=max_fallback_bytes,
            )
            self.cap = cap
            self._freed = False
        except BaseException:
            self._freed = False
            self.free()
            raise

    def free(self):
        if self._freed:
            return
        self._freed = True
        if self.kinds:
            _free_u8_mmap(self.kinds, self._k_mmap)
            self.kinds = lltype.nullptr(_U8_ARRAY)
            self._k_mmap = 0
        if self.vals:
            _free_u32_mmap(self.vals, self._v_mmap)
            self.vals = lltype.nullptr(_U32_ARRAY)
            self._v_mmap = 0
        self.cap = 0
        self.length = 0

    @dont_inline
    def _grow(self):
        old_cap = self.cap
        if old_cap >= (1 << 30):
            raise LtarError("LGZ backref table overflow")
        new_cap = old_cap << 1
        self.kinds, self._k_mmap = _grow_u8_mmap(
            self.kinds, old_cap, self._k_mmap, new_cap,
        )
        self.vals, self._v_mmap = _grow_u32_mmap(
            self.vals, old_cap, self._v_mmap, new_cap,
        )
        self.cap = new_cap

    @always_inline
    def push(self, kind, val):
        idx = self.length
        if idx >= self.cap:
            self._grow()
        self.kinds[idx] = rffi.cast(rffi.UCHAR, kind)
        self.vals[idx] = _u32(val)
        self.length = idx + 1

    @always_inline
    def get_kind(self, idx):
        if r_uint(idx) >= r_uint(self.length):
            raise LtarError(
                "LGZ backref index %d out of range (%d)" % (idx, self.length)
            )
        return rffi.cast(lltype.Signed, self.kinds[idx])

    @always_inline
    def get_val(self, idx):
        return _s32(self.vals[idx])


# ---- Lazy LGZ name pool backed by FlatNames -------------------------------

class _NamePool(object):
    """Stores LGZ `Name` nodes in `FlatNames`, materializing into `dag.names`
    only on demand so unshared binder names never allocate GC `Name` objects."""

    _attrs_ = [
        'dag', 'flat', 'next_id', 'to_dag', 'to_dag_cap', '_to_dag_mmap',
        'name_to_dag', 'big_names', '_freed',
    ]

    def __init__(self, dag, initial_cap=4096):
        self._freed = True
        self.dag = dag
        self.flat = None
        self.to_dag = lltype.nullptr(_U32_ARRAY)
        self.to_dag_cap = 0
        self._to_dag_mmap = 0
        self.next_id = 1  # 0 = Name.ANONYMOUS
        self.name_to_dag = name_dict()
        self.big_names = {}
        try:
            self.flat = FlatNames(initial_cap, initial_str_cap=65536)
            cap = initial_cap if initial_cap >= 64 else 64
            self.to_dag, self._to_dag_mmap = _alloc_u32_mmap(cap)
            self.to_dag_cap = cap
            names = dag.names
            for i in range(len(names)):
                self.name_to_dag[names[i]] = i
            self._freed = False
        except BaseException:
            self._freed = False
            self.free()
            raise

    def free(self):
        if self._freed:
            return
        self._freed = True
        if self.flat is not None:
            self.flat.free()
            self.flat = None
        if self.to_dag:
            _free_u32_mmap(self.to_dag, self._to_dag_mmap)
            self.to_dag = lltype.nullptr(_U32_ARRAY)
            self._to_dag_mmap = 0
        self.to_dag_cap = 0
        self.big_names = None

    @dont_inline
    def _grow_to_dag(self, needed):
        old_cap = self.to_dag_cap
        new_cap = old_cap << 1
        while new_cap <= needed:
            if new_cap >= (1 << 30):
                raise LtarError("name pool overflow")
            new_cap <<= 1
        self.to_dag, self._to_dag_mmap = _grow_u32_mmap(
            self.to_dag, old_cap, self._to_dag_mmap, new_cap,
        )
        self.to_dag_cap = new_cap

    def _alloc_tid(self):
        tid = self.next_id
        if tid >= (1 << 30):
            raise LtarError("name pool overflow")
        self.next_id = tid + 1
        return tid

    def add_str(self, parent_tid, s):
        slen = len(s)
        if slen > _MAX_NAME_STR_LEN or slen > _MAX_NAME_STR_TOTAL - self.flat.str_len:
            raise LtarError("Name string length exceeds FlatNames limit")
        tid = self._alloc_tid()
        self.flat.set_str(tid, parent_tid, s, 0, slen)
        return tid

    def add_num_int(self, parent_tid, val):
        tid = self._alloc_tid()
        self.flat.set_num(tid, parent_tid, val)
        return tid

    def add_num_big(self, parent_tid, big):
        if big.get_sign() < 0:
            raise LtarError("negative MPZ Nat in Name.num")
        try:
            val = big.toint()
        except OverflowError:
            tid = self._alloc_tid()
            parent = self.materialize_obj(parent_tid)
            self.big_names[tid] = parent.num_child(big)
            return tid
        return self.add_num_int(parent_tid, val)

    @always_inline
    def to_dag_idx(self, tid):
        if tid == 0:
            return 0
        if tid < self.to_dag_cap:
            cached = _s32(self.to_dag[tid])
            if cached != 0:
                return cached - 1
        return self._to_dag_idx_slow(tid)

    def _intern_dag_name(self, nm):
        idx = self.name_to_dag.get(nm, -1)
        if idx >= 0:
            return idx
        idx = len(self.dag.names)
        self.dag.names.append(nm)
        self.name_to_dag[nm] = idx
        return idx

    @dont_inline
    def _to_dag_idx_slow(self, tid):
        nm = self.materialize_obj(tid)
        dnidx = self._intern_dag_name(nm)
        if tid >= self.to_dag_cap:
            self._grow_to_dag(tid)
        self.to_dag[tid] = _u32(dnidx + 1)
        return dnidx

    def materialize_obj(self, tid):
        """Return the globally hash-consed `Name` for temp slot ``tid``."""
        if tid == 0:
            return Name.ANONYMOUS
        if tid < self.to_dag_cap:
            cached = _s32(self.to_dag[tid])
            if cached != 0:
                return self.dag.names[cached - 1]
        big = self.big_names.get(tid, None)
        if big is not None:
            return big
        flat = self.flat
        chain = []
        cur = tid
        base_nm = Name.ANONYMOUS
        while cur != 0:
            if cur < self.to_dag_cap:
                cached = _s32(self.to_dag[cur])
                if cached != 0:
                    base_nm = self.dag.names[cached - 1]
                    break
            big_cur = self.big_names.get(cur, None)
            if big_cur is not None:
                base_nm = big_cur
                break
            chain.append(cur)
            parent_id = flat.parent_of(cur)
            if parent_id < 0:
                raise LtarError("uninitialized Name backref %d" % cur)
            cur = parent_id
        nm = base_nm
        i = len(chain) - 1
        while i >= 0:
            cid = chain[i]
            nm = flat.build_from_parent(cid, nm)
            dnidx = self._intern_dag_name(nm)
            if cid >= self.to_dag_cap:
                self._grow_to_dag(cid)
            self.to_dag[cid] = _u32(dnidx + 1)
            i -= 1
        return nm


class _LgzObj(object):
    """Generic representation for `0xff`-shared Ctors/Arrays and transient
    plain-Ctor fallbacks. ``tag == -1`` denotes an Array; ``0..255`` a Ctor."""

    _attrs_ = [
        'tag', 'field_kinds', 'field_vals', 'scalars',
        'cached_lidxs', 'cached_has_lp',
        'cached_nid', 'cached_lidx', 'cached_tid',
    ]

    def __init__(self, tag, field_kinds, field_vals, scalars):
        self.tag = tag
        self.field_kinds = field_kinds
        self.field_vals = field_vals
        self.scalars = scalars
        self.cached_lidxs = None
        self.cached_has_lp = False
        # -2 = uncached, -1 = non-kernel invalid, >= 0 = cached index/nid.
        self.cached_nid = -2
        self.cached_lidx = -2
        self.cached_tid = -1


class _LgzCVal(object):
    """Cached `0xff`-shared `ConstantVal` (reused across LGZ3 parts)."""

    _attrs_ = ['name', 'levels', 'type_id']

    def __init__(self, name, levels, type_id):
        self.name = name
        self.levels = levels
        self.type_id = type_id


# ---- Streaming LGZ bytecode decoder ---------------------------------------

class _LgzDecoder(object):
    """Decodes an `LGZ!`..`LGZ3` stream directly into `FlatDAG` + `Declaration`s."""

    _attrs_ = [
        'zr', 'dag', 'next_nid', 'keep_binder_names',
        'brefs', 'name_pool',
        'level_to_idx',
        'scalars', 'strings', 'bigints', 'shared_objs', 'shared_cvals',
        'decls', 'decl_by_name', 'decl_part', 'entry_decl_start', 'cur_part',
        'in_nonkernel', 'depth',
    ]

    def __init__(
        self, zr, dag, next_nid, keep_binder_names, decls, decl_by_name,
        uncomp_size,
    ):
        self.zr = zr
        self.dag = dag
        self.next_nid = next_nid
        self.keep_binder_names = keep_binder_names
        self.brefs = None
        self.name_pool = None
        self.level_to_idx = {}
        levels = dag.levels
        for i in range(len(levels)):
            self.level_to_idx[levels[i]] = i
        self.scalars = []
        self.strings = []
        self.bigints = []
        self.shared_objs = []
        self.shared_cvals = []
        self.decls = decls
        self.decl_by_name = decl_by_name
        self.decl_part = []
        self.entry_decl_start = len(decls)
        self.cur_part = 0
        self.in_nonkernel = False
        self.depth = 0
        # Demand-paged backref reservation on mmap platforms; fall back to a
        # small initial table if speculative reservation fails (e.g. RLIMIT_AS).
        if rposix.HAVE_MMAP_SHARED:
            bref_cap = uncomp_size >> 6
            if bref_cap < 4096:
                bref_cap = 4096
            elif bref_cap > (1 << 28):
                bref_cap = 1 << 28
        else:
            bref_cap = 4096
        name_cap = uncomp_size >> 10
        if name_cap < 4096:
            name_cap = 4096
        elif name_cap > 65536:
            name_cap = 65536
        try:
            try:
                self.brefs = _BackrefTable(
                    bref_cap, max_fallback_bytes=_SPECULATIVE_FALLBACK_MAX,
                )
            except MemoryError:
                self.brefs = _BackrefTable(4096)
            self.name_pool = _NamePool(dag, initial_cap=name_cap)
        except BaseException:
            self.free()
            raise

    def free(self):
        if self.brefs is not None:
            self.brefs.free()
            self.brefs = None
        if self.name_pool is not None:
            self.name_pool.free()
            self.name_pool = None

    # ---- Hot leaf helpers -------------------------------------------------

    @always_inline
    def _enter_depth(self):
        d = self.depth + 1
        if d > _MAX_LGZ_DEPTH:
            raise LtarError("LGZ nesting depth exceeded")
        self.depth = d

    @always_inline
    def _leave_depth(self):
        self.depth -= 1

    @always_inline
    def _alloc_nid(self):
        nid = self.next_nid
        self.next_nid = nid + 1
        return nid

    @always_inline
    def _mark_dag_shared(self, nid):
        nodes = self.dag.nodes
        base = nid * 3
        nodes[base] = _u32(_s32(nodes[base]) | DAG_SHARED_BIT)

    @always_inline
    def _push_bref(self, k, v):
        if k == _BK_EXPR:
            if v < 0:
                self.brefs.push(_BK_NONE, 0)
                return
            self._mark_dag_shared(v)
        elif k == _BK_LEVEL and v < 0:
            self.brefs.push(_BK_NONE, 0)
            return
        self.brefs.push(k, v)

    @always_inline
    def _intern_level(self, lvl):
        idx = self.level_to_idx.get(lvl, -1)
        if idx >= 0:
            return idx
        idx = len(self.dag.levels)
        self.dag.levels.append(lvl)
        self.level_to_idx[lvl] = idx
        return idx

    @always_inline
    def _is_backref_op(self, op):
        return (op & 0xF8) == 0xF0 or (0xFC <= op <= 0xFE)

    @always_inline
    def _is_scalar_op(self, op):
        return (0xD0 <= op <= 0xEF) or (0xF8 <= op <= 0xFB)

    @always_inline
    def _read_i64(self, op):
        if 0xD0 <= op <= 0xEF:
            return op - 0xD0
        zr = self.zr
        if op == 0xF8:
            return zr.read_i8()
        if op == 0xF9:
            return zr.read_i16_le()
        if op == 0xFA:
            return zr.read_i32_le()
        if op == 0xFB:
            return zr.read_i64_le()
        raise LtarError("unexpected LGZ integer opcode 0x%x" % op)

    def _read_nonneg_i64(self, op, what):
        n = self._read_i64(op)
        if n < 0:
            raise LtarError("negative %s count %d" % (what, n))
        return n

    @always_inline
    def _read_bref_idx(self, op):
        if (op & 0xF8) == 0xF0:
            return op & 7
        zr = self.zr
        if op == 0xFC:
            return zr.read_u8()
        if op == 0xFD:
            return zr.read_u16_le()
        if op == 0xFE:
            return intmask(zr.read_u32_le())
        raise LtarError("unexpected LGZ backref opcode 0x%x" % op)

    def _read_bref_kv(self, op):
        idx = self._read_bref_idx(op)
        return self.brefs.get_kind(idx), self.brefs.get_val(idx)

    def _dec_bref_or_shared_kv(self, op):
        """Decode ``0xFF`` (storing its backref) or a backref opcode -> ``(k, v)``."""
        if op == 0xFF:
            k, v = self._dec_any_obj()
            self._push_bref(k, v)
            return k, v
        return self._read_bref_kv(op)

    def _expect_zero_scalar(self, op, what):
        sc = self._read_i64(op)
        if sc != 0:
            raise LtarError("unexpected scalar %d for %s" % (sc, what))

    def _parse_ctor_header(self, op):
        """Parse an LGZ Ctor header byte into ``(tag, num_objs, sc_words)``."""
        if op == 0x10:
            zr = self.zr
            tag = zr.read_u8()
            num_objs = zr.read_u8()
            sc_words = zr.read_u16_le()
            return tag, num_objs, sc_words
        if op <= 0xCF and (op & 0x0F) != 0:
            return op >> 4, (op >> 1) & 7, op & 1
        raise LtarError("expected LGZ Ctor opcode, got 0x%x" % op)

    def _read_ctor_obj(self, op):
        """Decode a plain Ctor header + fields + scalar bytes into a transient
        `_LgzObj` (NOT stored in `self.shared_objs`)."""
        tag, num_objs, sc_words = self._parse_ctor_header(op)
        fks = newlist_hint(num_objs)
        fvs = newlist_hint(num_objs)
        i = 0
        while i < num_objs:
            fk, fv = self._dec_any_obj()
            fks.append(fk)
            fvs.append(fv)
            i += 1
        sc = self.zr.read_bytes(sc_words << 3) if sc_words > 0 else ""
        return _LgzObj(tag, fks, fvs, sc)

    def _read_scalar_u64(self, sc_words):
        """Read the first scalar 64-bit word from a Ctor and skip the rest."""
        if sc_words <= 0:
            return r_ulonglong(0)
        zr = self.zr
        w = zr.read_u64_le()
        if sc_words > 1:
            zr.skip((sc_words - 1) << 3)
        return w

    def _expect_cons_header(self, op, what):
        tag, num_objs, sc_words = self._parse_ctor_header(op)
        if tag != 1 or num_objs != 2:
            raise LtarError("unexpected %s List.cons header" % what)
        return sc_words

    def _unpack_list_obj(self, obj, what):
        out_k = []
        out_v = []
        cur = obj
        while True:
            if cur.tag != 1 or len(cur.field_kinds) != 2:
                raise LtarError("unexpected %s List.cons Ctor" % what)
            out_k.append(cur.field_kinds[0])
            out_v.append(cur.field_vals[0])
            tk = cur.field_kinds[1]
            tv = cur.field_vals[1]
            if tk == _BK_SCALAR and self.scalars[tv] == 0:
                return out_k, out_v
            if tk != _BK_OBJ:
                raise LtarError("unexpected %s list tail kind %d" % (what, tk))
            cur = self.shared_objs[tv]

    def _unpack_list_kv(self, k, v, what):
        """Walk a `List` encoded in ``(k, v)`` into parallel ``(kinds, vals)``."""
        if k == _BK_SCALAR and self.scalars[v] == 0:
            return [], []
        if k != _BK_OBJ:
            raise LtarError("unexpected %s list kind %d" % (what, k))
        return self._unpack_list_obj(self.shared_objs[v], what)

    def _require_valid_nid(self, nid, what):
        if nid <= 0 or nid >= self.next_nid:
            raise LtarError("invalid %s expression node %d" % (what, nid))
        return nid

    def _read_mpz_body(self):
        zr = self.zr
        sz = self._read_i64(zr.read_u8())
        n_limbs = sz & 0x7FFFFFFF
        if n_limbs > _MAX_MPZ_LIMBS:
            raise LtarError("MPZ limb count %d exceeds limit" % n_limbs)
        if n_limbs == 0:
            return rbigint.fromint(0)
        # Append incrementally so truncated streams raise EOF without huge OOM;
        # read 32-bit halves to stay 100% 32-bit safe (no 64-bit shifts).
        lo_limbs = []
        hi_limbs = []
        i = 0
        while i < n_limbs:
            lo_limbs.append(zr.read_u32_le())
            hi_limbs.append(zr.read_u32_le())
            i += 1
        result = _limbs_to_bigint(lo_limbs, hi_limbs, 0, n_limbs)
        if (sz & 0x80000000) != 0:
            result = result.neg()
        return result

    def _read_str_body(self, op):
        zr = self.zr
        if op == 0x30:
            return zr.read_cstr()
        if op == 0xB0:
            slen = self._read_nonneg_i64(zr.read_u8(), "String")
            return zr.read_bytes(slen)
        raise LtarError("unexpected LGZ string opcode 0x%x" % op)

    # ---- Generic / skip decoding (always preserves 0xff backrefs!) --------

    def _skip_obj(self):
        prev = self.in_nonkernel
        self.in_nonkernel = True
        try:
            self._skip_obj_inner()
        finally:
            self.in_nonkernel = prev

    def _skip_scalar_array(self):
        zr = self.zr
        esz = zr.read_u8()
        n = self._read_nonneg_i64(zr.read_u8(), "ScalarArray")
        try:
            total = ovfcheck(n * esz)
        except OverflowError:
            raise LtarError("ScalarArray byte size overflow")
        zr.skip(total)

    def _skip_obj_inner(self):
        zr = self.zr
        while True:
            op = zr.read_u8()
            if op == 0xFF:
                self._enter_depth()
                k, v = self._dec_any_obj()
                self._leave_depth()
                self._push_bref(k, v)
                return
            if self._is_backref_op(op):
                self._read_bref_idx(op)
                return
            if self._is_scalar_op(op):
                self._read_i64(op)
                return
            if op == 0x30:  # NUL-terminated String
                while zr.read_u8() != 0:
                    pass
                return
            if op == 0x20 or op == 0xB0:  # ByteArray / Explicit-length String
                zr.skip(self._read_nonneg_i64(zr.read_u8(), "ByteArray/String"))
                return
            if op == 0xA0:  # ScalarArray
                self._skip_scalar_array()
                return
            if op == 0x40:  # MPZ
                sz = self._read_i64(zr.read_u8())
                n_limbs = sz & 0x7FFFFFFF
                if n_limbs > _MAX_MPZ_LIMBS:
                    raise LtarError("MPZ limb count %d exceeds limit" % n_limbs)
                zr.skip(n_limbs << 3)
                return
            if op == 0x50 or op == 0x60 or op == 0x70 or op == 0x90:
                continue
            self._enter_depth()
            if op == 0x80:
                self._skip_exprish_inner()
            elif op == 0x00:  # Array
                n = self._read_nonneg_i64(zr.read_u8(), "Array")
                i = 0
                while i < n:
                    self._skip_obj_inner()
                    i += 1
            else:
                _tag, num_objs, sc_words = self._parse_ctor_header(op)
                if num_objs > 0 and sc_words == 0:
                    i = 0
                    while i < num_objs - 1:
                        self._skip_obj_inner()
                        i += 1
                    self._leave_depth()
                    continue  # tail-iterate last field (O(1) stack for Lists)
                i = 0
                while i < num_objs:
                    self._skip_obj_inner()
                    i += 1
                if sc_words > 0:
                    zr.skip(sc_words << 3)
            self._leave_depth()
            return

    def _skip_exprish_inner(self):
        zr = self.zr
        op = zr.read_u8()
        if op == 0x00 or op == 0x01:  # Name.str / Name.num (hot for binder names)
            self._enter_depth()
            self._skip_exprish_inner()
            self._skip_obj_inner()
            self._leave_depth()
            return
        if op == 0xFF:
            self._enter_depth()
            k, v = self._dec_any_exprish()
            self._leave_depth()
            self._push_bref(k, v)
            return
        if self._is_backref_op(op):
            self._read_bref_idx(op)
            return
        if self._is_scalar_op(op):
            self._read_i64(op)
            return
        self._enter_depth()
        if op == 0x0C:  # Expr.mdata
            self._skip_obj_inner()
            self._skip_exprish_inner()
        elif (
            op == 0x02 or op == 0x05 or op == 0x06
            or op == 0x08 or op == 0x09 or op == 0x0A
        ):
            # Level.succ/param/mvar, Expr.fvar/mvar/sort
            self._skip_exprish_inner()
        elif op == 0x03 or op == 0x04:  # Level.max / Level.imax
            self._skip_exprish_inner()
            self._skip_exprish_inner()
        elif op == 0x07 or op == 0x0B or op == 0x20:  # bvar / lit / obj escape
            self._skip_obj_inner()
        elif op == 0x0D:  # Expr.proj
            self._skip_exprish_inner()
            self._skip_obj_inner()
            self._skip_exprish_inner()
        elif op == 0x0E or op == 0x0F:  # Expr.letE
            self._skip_exprish_inner()
            self._skip_exprish_inner()
            self._skip_exprish_inner()
            self._skip_exprish_inner()
        elif (op & 0xF8) == 0x18:  # lam / forallE
            self._skip_exprish_inner()
            self._skip_exprish_inner()
            self._skip_exprish_inner()
        elif 0x21 <= op <= 0x5F:  # N-ary app (0x21..0x3F) & fused const+app (0x40..0x5F)
            self._skip_exprish_inner()
            if op >= 0x40:
                self._skip_obj_inner()
            n = op & 0x1F
            i = 0
            while i < n:
                self._skip_exprish_inner()
                i += 1
        else:
            raise LtarError("unexpected LGZ exprish opcode 0x%x" % op)
        self._leave_depth()

    def _dec_any_obj(self):
        """Decode an arbitrary LGZ object (used for `0xff` shared payloads) and
        return ``(bk_kind, bk_val)``."""
        zr = self.zr
        op = zr.read_u8()
        if op == 0xFF:
            self._enter_depth()
            k, v = self._dec_any_obj()
            self._leave_depth()
            self._push_bref(k, v)
            return k, v
        if self._is_backref_op(op):
            return self._read_bref_kv(op)
        if self._is_scalar_op(op):
            return _BK_SCALAR, _append_idx(self.scalars, self._read_i64(op))
        if op == 0x30 or op == 0xB0:
            return _BK_STR, _append_idx(self.strings, self._read_str_body(op))
        if op == 0x40:
            return _BK_MPZ, _append_idx(self.bigints, self._read_mpz_body())
        if op == 0x20:  # ByteArray
            zr.skip(self._read_nonneg_i64(zr.read_u8(), "ByteArray"))
            return _BK_NONE, 0
        if op == 0xA0:  # ScalarArray
            self._skip_scalar_array()
            return _BK_NONE, 0
        self._enter_depth()
        if op == 0x80:
            k, v = self._dec_any_exprish()
        elif op == 0x00:  # Array
            n = self._read_nonneg_i64(zr.read_u8(), "Array")
            hint = n if n < 4096 else 4096
            fks = newlist_hint(hint)
            fvs = newlist_hint(hint)
            i = 0
            while i < n:
                fk, fv = self._dec_any_obj()
                fks.append(fk)
                fvs.append(fv)
                i += 1
            k, v = _BK_OBJ, _append_idx(
                self.shared_objs, _LgzObj(-1, fks, fvs, ""),
            )
        elif op == 0x50 or op == 0x60 or op == 0x70 or op == 0x90:
            self._skip_obj()
            k, v = _BK_NONE, 0
        else:
            obj = self._read_ctor_obj(op)
            k, v = _BK_OBJ, _append_idx(self.shared_objs, obj)
        self._leave_depth()
        return k, v

    def _dec_any_exprish(self):
        """Decode an arbitrary exprish payload (Name, Level, or Expr) and
        return ``(bk_kind, bk_val)``."""
        op = self.zr.read_u8()
        if op == 0xFF:
            self._enter_depth()
            k, v = self._dec_any_exprish()
            self._leave_depth()
            self._push_bref(k, v)
            return k, v
        if self._is_backref_op(op):
            return self._read_bref_kv(op)
        if self._is_scalar_op(op):
            return _BK_SCALAR, _append_idx(self.scalars, self._read_i64(op))
        if op == 0x20:
            self._enter_depth()
            k, v = self._dec_any_obj()
            self._leave_depth()
            return k, v
        self._enter_depth()
        if op == 0x00 or op == 0x01:
            k, v = _BK_NAME, self._dec_temp_name_exprish_op(op)
        elif 0x02 <= op <= 0x06:
            lidx = self._dec_level_exprish_op(op)
            k, v = (_BK_NONE, 0) if lidx < 0 else (_BK_LEVEL, lidx)
        else:
            nid = self._dec_exprish_op(op)
            k, v = (_BK_NONE, 0) if nid < 0 else (_BK_EXPR, nid)
        self._leave_depth()
        return k, v

    # ---- Typed decoders: String, Nat, Name --------------------------------

    def _dec_str_obj(self):
        op = self.zr.read_u8()
        if op == 0xFF:
            self._enter_depth()
            s = self._dec_str_obj()
            self._leave_depth()
            self.brefs.push(_BK_STR, _append_idx(self.strings, s))
            return s
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if k != _BK_STR:
                raise LtarError("expected String backref, got kind %d" % k)
            return self.strings[v]
        return self._read_str_body(op)

    def _nat_bigint_from_kv(self, k, v):
        if k == _BK_SCALAR:
            return rbigint.fromint(_unbox_scalar_nat(self.scalars[v]))
        if k == _BK_MPZ:
            big = self.bigints[v]
            if big.get_sign() < 0:
                raise LtarError("negative MPZ Nat")
            return big
        raise LtarError("expected Nat backref, got kind %d" % k)

    def _nat_int_from_kv(self, k, v):
        if k == _BK_SCALAR:
            return _unbox_scalar_nat(self.scalars[v])
        if k == _BK_MPZ:
            return self._bigint_to_nonneg_int(self.bigints[v])
        raise LtarError("expected Nat backref, got kind %d" % k)

    def _bigint_to_nonneg_int(self, big):
        if big.get_sign() < 0:
            raise LtarError("negative MPZ Nat")
        try:
            return big.toint()
        except OverflowError:
            raise LtarError("Nat overflows machine int")

    def _dec_nat_bigint_op(self, op):
        if self._is_scalar_op(op):
            return rbigint.fromint(_unbox_scalar_nat(self._read_i64(op)))
        if op == 0xFF or self._is_backref_op(op):
            k, v = self._dec_bref_or_shared_kv(op)
            return self._nat_bigint_from_kv(k, v)
        if op == 0x40:
            big = self._read_mpz_body()
            if big.get_sign() < 0:
                raise LtarError("negative MPZ Nat")
            return big
        raise LtarError("unexpected LGZ Nat opcode 0x%x" % op)

    def _dec_nat_bigint_obj(self):
        return self._dec_nat_bigint_op(self.zr.read_u8())

    @always_inline
    def _dec_nat_int_obj(self):
        """Decode a small `Lean.Nat` into a machine int (inline fast path for `bvar`)."""
        op = self.zr.read_u8()
        if self._is_scalar_op(op):
            return _unbox_scalar_nat(self._read_i64(op))
        return self._dec_nat_int_slow(op)

    @dont_inline
    def _dec_nat_int_slow(self, op):
        return self._bigint_to_nonneg_int(self._dec_nat_bigint_op(op))

    def _temp_name_from_ctor(self, obj):
        if obj.cached_tid >= 0:
            return obj.cached_tid
        self._enter_depth()
        fks = obj.field_kinds
        fvs = obj.field_vals
        if obj.tag == 1 and len(fks) == 2:
            ptid = self._temp_name_from_kv(fks[0], fvs[0])
            if fks[1] != _BK_STR:
                raise LtarError("expected String in Name.str")
            tid = self.name_pool.add_str(ptid, self.strings[fvs[1]])
        elif obj.tag == 2 and len(fks) == 2:
            ptid = self._temp_name_from_kv(fks[0], fvs[0])
            nk = fks[1]
            nv = fvs[1]
            if nk == _BK_SCALAR:
                tid = self.name_pool.add_num_int(
                    ptid, _unbox_scalar_nat(self.scalars[nv]),
                )
            elif nk == _BK_MPZ:
                tid = self.name_pool.add_num_big(ptid, self.bigints[nv])
            else:
                raise LtarError("expected Nat in Name.num")
        else:
            raise LtarError("unexpected Ctor tag %d for Name" % obj.tag)
        obj.cached_tid = tid
        self._leave_depth()
        return tid

    def _temp_name_from_kv(self, k, v):
        if k == _BK_NAME:
            return v
        if k == _BK_SCALAR:
            if self.scalars[v] == 0:
                return 0
            raise LtarError("unexpected scalar %d for Name" % self.scalars[v])
        if k == _BK_OBJ:
            return self._temp_name_from_ctor(self.shared_objs[v])
        raise LtarError("expected Name backref, got kind %d" % k)

    def _dec_temp_name_exprish(self):
        op = self.zr.read_u8()
        if op == 0xFF:
            self._enter_depth()
            tid = self._dec_temp_name_exprish()
            self._leave_depth()
            self.brefs.push(_BK_NAME, tid)
            return tid
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            return self._temp_name_from_kv(k, v)
        if self._is_scalar_op(op):
            self._expect_zero_scalar(op, "Name")
            return 0
        if op == 0x20:
            self._enter_depth()
            tid = self._dec_temp_name_obj()
            self._leave_depth()
            return tid
        return self._dec_temp_name_exprish_op(op)

    def _dec_temp_name_exprish_op(self, op):
        self._enter_depth()
        if op == 0x00:  # Name.str
            ptid = self._dec_temp_name_exprish()
            res = self.name_pool.add_str(ptid, self._dec_str_obj())
        elif op == 0x01:  # Name.num
            ptid = self._dec_temp_name_exprish()
            nop = self.zr.read_u8()
            if self._is_scalar_op(nop):
                res = self.name_pool.add_num_int(
                    ptid, _unbox_scalar_nat(self._read_i64(nop)),
                )
            else:
                res = self.name_pool.add_num_big(
                    ptid, self._dec_nat_bigint_op(nop),
                )
        else:
            raise LtarError("unexpected Name exprish opcode 0x%x" % op)
        self._leave_depth()
        return res

    def _dec_temp_name_obj(self):
        op = self.zr.read_u8()
        if op == 0x80:
            self._enter_depth()
            tid = self._dec_temp_name_exprish()
            self._leave_depth()
            return tid
        if op == 0xFF:
            self._enter_depth()
            tid = self._dec_temp_name_obj()
            self._leave_depth()
            self.brefs.push(_BK_NAME, tid)
            return tid
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            return self._temp_name_from_kv(k, v)
        if self._is_scalar_op(op):
            self._expect_zero_scalar(op, "Name")
            return 0
        return self._temp_name_from_ctor(self._read_ctor_obj(op))

    def _dec_dag_name_exprish(self):
        return self.name_pool.to_dag_idx(self._dec_temp_name_exprish())

    def _dec_name_obj(self):
        return self.name_pool.materialize_obj(self._dec_temp_name_obj())

    def _dec_binder_name_exprish(self):
        if self.keep_binder_names:
            return self._dec_dag_name_exprish()
        self._skip_exprish_inner()
        return 0

    # ---- Typed decoders: Level & List Level -------------------------------

    def _level_from_ctor(self, obj):
        cached = obj.cached_lidx
        if cached != -2:
            if cached < 0 and not self.in_nonkernel:
                raise LtarError("non-kernel Level.mvar in kernel context")
            return cached
        self._enter_depth()
        fks = obj.field_kinds
        fvs = obj.field_vals
        t = obj.tag
        if t == 1 and len(fks) == 1:  # succ
            c = self._level_from_kv(fks[0], fvs[0])
            lidx = -1 if c < 0 else self._intern_level(self.dag.levels[c].succ())
        elif (t == 2 or t == 3) and len(fks) == 2:  # max / imax
            c0 = self._level_from_kv(fks[0], fvs[0])
            c1 = self._level_from_kv(fks[1], fvs[1])
            if c0 < 0 or c1 < 0:
                lidx = -1
            else:
                lvls = self.dag.levels
                lvl = (
                    level_max(lvls[c0], lvls[c1]) if t == 2
                    else level_imax(lvls[c0], lvls[c1])
                )
                lidx = self._intern_level(lvl)
        elif t == 4 and len(fks) == 1:  # param
            tid = self._temp_name_from_kv(fks[0], fvs[0])
            lidx = self._intern_level(
                self.name_pool.materialize_obj(tid).as_level_param()
            )
        elif t == 5 and len(fks) == 1:  # mvar
            if not self.in_nonkernel:
                raise LtarError("Level.mvar not allowed in kernel ConstantInfo")
            lidx = -1
        else:
            raise LtarError("unexpected Ctor tag %d for Level" % t)
        obj.cached_lidx = lidx
        self._leave_depth()
        return lidx

    def _level_from_kv(self, k, v):
        if k == _BK_LEVEL:
            return v
        if k == _BK_NONE and self.in_nonkernel:
            return -1
        if k == _BK_SCALAR:
            if self.scalars[v] == 0:
                return 0
            raise LtarError("unexpected scalar %d for Level" % self.scalars[v])
        if k == _BK_OBJ:
            return self._level_from_ctor(self.shared_objs[v])
        raise LtarError("expected Level backref, got kind %d" % k)

    def _dec_level_exprish(self):
        op = self.zr.read_u8()
        if op == 0xFF:
            self._enter_depth()
            lidx = self._dec_level_exprish()
            self._leave_depth()
            self._push_bref(_BK_LEVEL, lidx)
            return lidx
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            return self._level_from_kv(k, v)
        if self._is_scalar_op(op):
            self._expect_zero_scalar(op, "Level")
            return 0
        if op == 0x20:
            self._enter_depth()
            lidx = self._dec_level_obj()
            self._leave_depth()
            return lidx
        return self._dec_level_exprish_op(op)

    def _dec_level_exprish_op(self, op):
        self._enter_depth()
        if op == 0x02:  # succ
            c = self._dec_level_exprish()
            res = -1 if c < 0 else self._intern_level(self.dag.levels[c].succ())
        elif op == 0x03 or op == 0x04:  # max / imax
            c0 = self._dec_level_exprish()
            c1 = self._dec_level_exprish()
            if c0 < 0 or c1 < 0:
                res = -1
            else:
                lvls = self.dag.levels
                lvl = (
                    level_max(lvls[c0], lvls[c1]) if op == 0x03
                    else level_imax(lvls[c0], lvls[c1])
                )
                res = self._intern_level(lvl)
        elif op == 0x05:  # param
            tid = self._dec_temp_name_exprish()
            res = self._intern_level(
                self.name_pool.materialize_obj(tid).as_level_param()
            )
        elif op == 0x06:  # mvar
            if not self.in_nonkernel:
                raise LtarError("Level.mvar not allowed in kernel ConstantInfo")
            self._skip_exprish_inner()
            res = -1
        else:
            raise LtarError("unexpected Level exprish opcode 0x%x" % op)
        self._leave_depth()
        return res

    def _dec_level_obj(self):
        op = self.zr.read_u8()
        if op == 0x80:
            self._enter_depth()
            lidx = self._dec_level_exprish()
            self._leave_depth()
            return lidx
        if op == 0xFF:
            self._enter_depth()
            lidx = self._dec_level_obj()
            self._leave_depth()
            self._push_bref(_BK_LEVEL, lidx)
            return lidx
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            return self._level_from_kv(k, v)
        if self._is_scalar_op(op):
            self._expect_zero_scalar(op, "Level")
            return 0
        return self._level_from_ctor(self._read_ctor_obj(op))

    def _level_list_from_obj(self, obj):
        cached = obj.cached_lidxs
        if cached is not None:
            return cached, obj.cached_has_lp
        fks, fvs = self._unpack_list_obj(obj, "Level")
        lvls = self.dag.levels
        lidxs = newlist_hint(len(fks))
        has_lp = False
        for i in range(len(fks)):
            lidx = self._level_from_kv(fks[i], fvs[i])
            if lidx < 0:
                return None, False
            if lvls[lidx].has_param:
                has_lp = True
            lidxs.append(lidx)
        obj.cached_lidxs = lidxs
        obj.cached_has_lp = has_lp
        return lidxs, has_lp

    def _level_list_from_kv(self, k, v):
        if k == _BK_SCALAR and self.scalars[v] == 0:
            return [], False
        if k == _BK_OBJ:
            return self._level_list_from_obj(self.shared_objs[v])
        if k == _BK_NONE and self.in_nonkernel:
            return None, False
        raise LtarError("unexpected Level list kind %d" % k)

    def _dec_level_list_obj(self):
        """Decode `List Level` -> ``(level_idxs, has_level_param)``."""
        zr = self.zr
        op = zr.read_u8()
        if op == 0xD0:  # List.nil (most common!)
            return [], False
        if op == 0xFF or self._is_backref_op(op):
            k, v = self._dec_bref_or_shared_kv(op)
            return self._level_list_from_kv(k, v)
        if self._is_scalar_op(op):
            self._expect_zero_scalar(op, "List Level")
            return [], False

        lvls = self.dag.levels
        lidxs = []
        has_lp = False
        invalid = False
        while True:
            sc_words = self._expect_cons_header(op, "Level")
            lidx = self._dec_level_obj()
            if lidx < 0:
                invalid = True
            else:
                if lvls[lidx].has_param:
                    has_lp = True
                lidxs.append(lidx)
            if sc_words > 0:
                zr.skip(sc_words << 3)
            op = zr.read_u8()
            if op == 0xD0:
                return (None, False) if invalid else (lidxs, has_lp)
            if op == 0xFF or self._is_backref_op(op):
                k, v = self._dec_bref_or_shared_kv(op)
                tail, t_lp = self._level_list_from_kv(k, v)
                if invalid or tail is None:
                    return None, False
                for x in tail:
                    lidxs.append(x)
                return lidxs, has_lp or t_lp
            if self._is_scalar_op(op):
                self._expect_zero_scalar(op, "List Level")
                return (None, False) if invalid else (lidxs, has_lp)

    # ---- Typed decoders: List Name, Literal, ReducibilityHints ------------

    def _name_list_from_kv(self, k, v, out):
        fks, fvs = self._unpack_list_kv(k, v, "Name")
        pool = self.name_pool
        for i in range(len(fks)):
            tid = self._temp_name_from_kv(fks[i], fvs[i])
            out.append(pool.materialize_obj(tid))

    def _dec_name_list_obj(self):
        zr = self.zr
        out = []
        while True:
            op = zr.read_u8()
            if op == 0xD0:
                return out
            if op == 0xFF or self._is_backref_op(op):
                k, v = self._dec_bref_or_shared_kv(op)
                self._name_list_from_kv(k, v, out)
                return out
            if self._is_scalar_op(op):
                self._expect_zero_scalar(op, "List Name")
                return out
            sc_words = self._expect_cons_header(op, "Name")
            out.append(self._dec_name_obj())
            if sc_words > 0:
                zr.skip(sc_words << 3)

    def _lit_from_ctor(self, obj):
        if obj.tag == 0 and len(obj.field_kinds) == 1:
            return _mk_litnat(
                self._nat_bigint_from_kv(obj.field_kinds[0], obj.field_vals[0])
            )
        if obj.tag == 1 and len(obj.field_kinds) == 1:
            if obj.field_kinds[0] != _BK_STR:
                raise LtarError("expected String in Literal.strVal")
            return _mk_litstr(self.strings[obj.field_vals[0]])
        raise LtarError("unexpected Literal Ctor tag %d" % obj.tag)

    def _dec_lit_obj(self):
        op = self.zr.read_u8()
        if op == 0xFF or self._is_backref_op(op):
            k, v = self._dec_bref_or_shared_kv(op)
            if k != _BK_OBJ:
                raise LtarError("expected Literal object backref, got kind %d" % k)
            return self._lit_from_ctor(self.shared_objs[v])
        return self._lit_from_ctor(self._read_ctor_obj(op))

    def _hints_from_u32(self, h):
        val = intmask(h)
        if val < 0:
            raise LtarError("ReducibilityHints.regular height out of range")
        return val

    def _hints_from_scalar(self, sc):
        if sc == 0:
            return HINT_OPAQUE
        if sc == 1:
            return HINT_ABBREV
        raise LtarError("unexpected ReducibilityHints scalar %d" % sc)

    def _hints_from_kv(self, k, v):
        if k == _BK_SCALAR:
            return self._hints_from_scalar(self.scalars[v])
        if k == _BK_OBJ:
            obj = self.shared_objs[v]
            if obj.tag == 2 and len(obj.scalars) >= 4:
                return self._hints_from_u32(_unpack_u32_le_uint(obj.scalars, 0))
            raise LtarError("unexpected ReducibilityHints Ctor tag %d" % obj.tag)
        raise LtarError("unexpected ReducibilityHints backref kind %d" % k)

    def _dec_hints_obj(self):
        op = self.zr.read_u8()
        if op == 0xFF or self._is_backref_op(op):
            k, v = self._dec_bref_or_shared_kv(op)
            return self._hints_from_kv(k, v)
        if self._is_scalar_op(op):
            return self._hints_from_scalar(self._read_i64(op))
        tag, num_objs, sc_words = self._parse_ctor_header(op)
        if tag != 2 or num_objs != 0 or sc_words < 1:
            raise LtarError("unexpected ReducibilityHints ctor tag=%d" % tag)
        w = self._read_scalar_u64(sc_words)
        return self._hints_from_u32(r_uint(w & r_ulonglong(0xFFFFFFFF)))

    # ---- Typed decoders: Expr -> FlatDAG ----------------------------------

    def _check_bvar(self, bidx):
        if bidx < 0 or bidx >= _LOOSE_MASK:
            raise LtarError("bvar index out of range: %d" % bidx)
        return bidx

    def _check_proj_idx(self, fidx):
        if fidx < 0 or fidx > _MAX_PROJ_IDX:
            raise LtarError("projection field index out of range: %d" % fidx)
        return fidx

    def _emit_const(self, cnidx, lidxs, has_lp):
        dag = self.dag
        nid = self._alloc_nid()
        nl = len(lidxs)
        if nl == 0:
            dag.set_const0(nid, cnidx, 0)
        elif nl == 1:
            dag.set_const1(nid, cnidx, lidxs[0], has_lp, 0)
        else:
            dag.set_const_many(nid, cnidx, lidxs, has_lp, 0)
        return nid

    def _expr_from_kv(self, k, v):
        if k == _BK_EXPR:
            return v
        if k == _BK_NONE and self.in_nonkernel:
            return -1
        if k == _BK_OBJ:
            return self._expr_from_ctor_obj(self.shared_objs[v])
        raise LtarError("expected Expr backref, got kind %d" % k)

    def _expr_from_ctor_obj(self, obj):
        """Materialize a generic Ctor `_LgzObj` (tags 0..11) into `FlatDAG`."""
        cached = obj.cached_nid
        if cached != -2:
            if cached < 0:
                if not self.in_nonkernel:
                    raise LtarError("non-kernel fvar/mvar in kernel Expr")
            else:
                self._mark_dag_shared(cached)
            return cached
        self._enter_depth()
        dag = self.dag
        t = obj.tag
        fks = obj.field_kinds
        fvs = obj.field_vals
        nf = len(fks)
        nid = -1
        if t == 0 and nf == 1:  # bvar
            bidx = self._check_bvar(self._nat_int_from_kv(fks[0], fvs[0]))
            nid = self._alloc_nid()
            dag.set_bvar(nid, bidx, 0)
        elif (t == 1 or t == 2) and nf == 1:  # fvar / mvar
            if not self.in_nonkernel:
                raise LtarError("Expr.fvar/mvar not allowed in kernel")
            nid = -1
        elif t == 3 and nf == 1:  # sort
            lidx = self._level_from_kv(fks[0], fvs[0])
            if lidx >= 0:
                nid = self._alloc_nid()
                dag.set_sort(nid, lidx, dag.levels[lidx].has_param, 0)
        elif t == 4 and nf == 2:  # const
            tid = self._temp_name_from_kv(fks[0], fvs[0])
            cnidx = self.name_pool.to_dag_idx(tid)
            lidxs, has_lp = self._level_list_from_kv(fks[1], fvs[1])
            if lidxs is not None:
                nid = self._emit_const(cnidx, lidxs, has_lp)
        elif t == 5 and nf == 2:  # app
            fn_id = self._expr_from_kv(fks[0], fvs[0])
            arg_id = self._expr_from_kv(fks[1], fvs[1])
            if fn_id >= 0 and arg_id >= 0:
                nid = self._alloc_nid()
                dag.set_app(nid, fn_id, arg_id, 0)
        elif (t == 6 or t == 7) and nf == 3:  # lam / forallE
            bnidx = (
                self.name_pool.to_dag_idx(
                    self._temp_name_from_kv(fks[0], fvs[0])
                )
                if self.keep_binder_names else 0
            )
            tid_e = self._expr_from_kv(fks[1], fvs[1])
            bid_e = self._expr_from_kv(fks[2], fvs[2])
            if tid_e >= 0 and bid_e >= 0:
                binfo = ord(obj.scalars[8]) if len(obj.scalars) > 8 else 0
                style = _BINDER_STYLES[binfo & 3]
                nid = self._alloc_nid()
                dag.set_binder(
                    nid, DAG_LAM if t == 6 else DAG_FORALL, style,
                    bnidx, tid_e, bid_e, 0,
                )
        elif t == 8 and nf == 4:  # letE
            bnidx = (
                self.name_pool.to_dag_idx(
                    self._temp_name_from_kv(fks[0], fvs[0])
                )
                if self.keep_binder_names else 0
            )
            tid_e = self._expr_from_kv(fks[1], fvs[1])
            vid_e = self._expr_from_kv(fks[2], fvs[2])
            bid_e = self._expr_from_kv(fks[3], fvs[3])
            if tid_e >= 0 and vid_e >= 0 and bid_e >= 0:
                nid = self._alloc_nid()
                dag.set_let(nid, bnidx, tid_e, vid_e, bid_e, 0)
        elif t == 9 and nf == 1:  # lit
            if fks[0] != _BK_OBJ:
                raise LtarError("expected Literal in Expr.lit")
            lit = self._lit_from_ctor(self.shared_objs[fvs[0]])
            nid = self._alloc_nid()
            dag.set_lit(nid, lit, 0)
        elif t == 10 and nf == 2:  # mdata (strip)
            nid = self._expr_from_kv(fks[1], fvs[1])
        elif t == 11 and nf == 3:  # proj
            snidx = self.name_pool.to_dag_idx(
                self._temp_name_from_kv(fks[0], fvs[0])
            )
            fidx = self._check_proj_idx(self._nat_int_from_kv(fks[1], fvs[1]))
            sid_e = self._expr_from_kv(fks[2], fvs[2])
            if sid_e >= 0:
                nid = self._alloc_nid()
                dag.set_proj(nid, snidx, fidx, sid_e, 0)
        else:
            raise LtarError(
                "unexpected Expr Ctor tag=%d nobjs=%d" % (t, nf)
            )
        obj.cached_nid = nid
        self._leave_depth()
        return nid

    def _dec_exprish(self):
        op = self.zr.read_u8()
        if op == 0xFF:
            self._enter_depth()
            nid = self._dec_exprish()
            self._leave_depth()
            self._push_bref(_BK_EXPR, nid)
            return nid
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if k == _BK_EXPR:
                return v
            return self._expr_from_kv(k, v)
        if op == 0x20:
            self._enter_depth()
            nid = self._dec_expr_obj()
            self._leave_depth()
            return nid
        return self._dec_exprish_op(op)

    def _dec_exprish_op(self, op):
        self._enter_depth()
        dag = self.dag
        if 0x21 <= op <= 0x5F:  # N-ary app (0x21..0x3F) & fused const+app (0x40..0x5F)
            if op <= 0x3F:
                fn_id = self._dec_exprish()
            else:
                cnidx = self._dec_dag_name_exprish()
                lidxs, has_lp = self._dec_level_list_obj()
                fn_id = -1 if lidxs is None else self._emit_const(cnidx, lidxs, has_lp)
            n = op & 0x1F
            i = 0
            while i < n:
                arg_id = self._dec_exprish()
                if fn_id < 0 or arg_id < 0:
                    fn_id = -1
                else:
                    nid = self._alloc_nid()
                    dag.set_app(nid, fn_id, arg_id, 0)
                    fn_id = nid
                i += 1
            res = fn_id
        elif (op & 0xF8) == 0x18:  # lam (0x18..0x1b) / forallE (0x1c..0x1f)
            bnidx = self._dec_binder_name_exprish()
            tid = self._dec_exprish()
            bid = self._dec_exprish()
            if tid < 0 or bid < 0:
                res = -1
            else:
                tag = DAG_LAM if op < 0x1C else DAG_FORALL
                style = _BINDER_STYLES[op & 3]
                res = self._alloc_nid()
                dag.set_binder(res, tag, style, bnidx, tid, bid, 0)
        elif op == 0x07:  # bvar
            bidx = self._check_bvar(self._dec_nat_int_obj())
            res = self._alloc_nid()
            dag.set_bvar(res, bidx, 0)
        elif op == 0x0A:  # sort
            lidx = self._dec_level_exprish()
            if lidx < 0:
                res = -1
            else:
                res = self._alloc_nid()
                dag.set_sort(res, lidx, dag.levels[lidx].has_param, 0)
        elif op == 0x0E or op == 0x0F:  # letE
            bnidx = self._dec_binder_name_exprish()
            tid = self._dec_exprish()
            vid = self._dec_exprish()
            bid = self._dec_exprish()
            if tid < 0 or vid < 0 or bid < 0:
                res = -1
            else:
                res = self._alloc_nid()
                dag.set_let(res, bnidx, tid, vid, bid, 0)
        elif op == 0x0C:  # mdata (strip metadata, decode inner Expr)
            self._skip_obj()
            res = self._dec_exprish()
        elif op == 0x0D:  # proj
            snidx = self._dec_dag_name_exprish()
            fidx = self._check_proj_idx(self._dec_nat_int_obj())
            sid = self._dec_exprish()
            if sid < 0:
                res = -1
            else:
                res = self._alloc_nid()
                dag.set_proj(res, snidx, fidx, sid, 0)
        elif op == 0x0B:  # lit
            lit = self._dec_lit_obj()
            res = self._alloc_nid()
            dag.set_lit(res, lit, 0)
        elif op == 0x08 or op == 0x09:  # fvar / mvar
            if not self.in_nonkernel:
                raise LtarError(
                    "Expr.fvar/mvar (0x%x) not allowed in kernel ConstantInfo" % op
                )
            self._skip_exprish_inner()
            res = -1
        else:
            raise LtarError("unexpected Expr exprish opcode 0x%x" % op)
        self._leave_depth()
        return res

    def _dec_expr_obj(self):
        op = self.zr.read_u8()
        if op == 0x80:
            self._enter_depth()
            nid = self._dec_exprish()
            self._leave_depth()
            return nid
        if op == 0xFF:
            self._enter_depth()
            nid = self._dec_expr_obj()
            self._leave_depth()
            self._push_bref(_BK_EXPR, nid)
            return nid
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if k == _BK_EXPR:
                return v
            return self._expr_from_kv(k, v)
        return self._expr_from_ctor_obj(self._read_ctor_obj(op))

    # ---- ConstantVal, RecursorRule, ConstantInfo, ModuleData --------------

    def _dec_constant_val(self):
        zr = self.zr
        op = zr.read_u8()
        shared = False
        if op == 0xFF:
            shared = True
            op = zr.read_u8()
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if shared:
                self._push_bref(k, v)
            if k == _BK_CVAL:
                cv = self.shared_cvals[v]
                return cv.name, cv.levels, cv.type_id
            if k == _BK_OBJ:
                obj = self.shared_objs[v]
                if obj.tag != 0 or len(obj.field_kinds) != 3:
                    raise LtarError("unexpected ConstantVal Ctor")
                nm = self.name_pool.materialize_obj(
                    self._temp_name_from_kv(obj.field_kinds[0], obj.field_vals[0])
                )
                lvls_out = []
                self._name_list_from_kv(
                    obj.field_kinds[1], obj.field_vals[1], lvls_out,
                )
                type_id = self._require_valid_nid(
                    self._expr_from_kv(obj.field_kinds[2], obj.field_vals[2]),
                    "ConstantVal.type",
                )
                return nm, _freeze_level_names(lvls_out), type_id
            raise LtarError("unexpected ConstantVal backref kind %d" % k)
        tag, num_objs, sc_words = self._parse_ctor_header(op)
        if tag != 0 or num_objs != 3:
            raise LtarError(
                "unexpected ConstantVal header tag=%d nobjs=%d" % (tag, num_objs)
            )
        name = self._dec_name_obj()
        levels = _freeze_level_names(self._dec_name_list_obj())
        type_id = self._require_valid_nid(self._dec_expr_obj(), "ConstantVal.type")
        if sc_words > 0:
            zr.skip(sc_words << 3)
        if shared:
            self.brefs.push(
                _BK_CVAL,
                _append_idx(self.shared_cvals, _LgzCVal(name, levels, type_id)),
            )
        return name, levels, type_id

    def _rec_rule_from_ctor(self, obj):
        if obj.tag != 0 or len(obj.field_kinds) != 3:
            raise LtarError("unexpected RecursorRule Ctor")
        ctor_name = self.name_pool.materialize_obj(
            self._temp_name_from_kv(obj.field_kinds[0], obj.field_vals[0])
        )
        nfields = self._nat_int_from_kv(obj.field_kinds[1], obj.field_vals[1])
        rhs_id = self._require_valid_nid(
            self._expr_from_kv(obj.field_kinds[2], obj.field_vals[2]),
            "RecursorRule.rhs",
        )
        return RecRule(ctor_name, nfields, None, rhs_id)

    def _dec_rec_rule_obj(self):
        op = self.zr.read_u8()
        if op == 0xFF or self._is_backref_op(op):
            k, v = self._dec_bref_or_shared_kv(op)
            if k != _BK_OBJ:
                raise LtarError("unexpected RecursorRule backref kind %d" % k)
            return self._rec_rule_from_ctor(self.shared_objs[v])
        return self._rec_rule_from_ctor(self._read_ctor_obj(op))

    def _dec_rec_rules_list_obj(self):
        zr = self.zr
        rules = []
        while True:
            op = zr.read_u8()
            if op == 0xD0:
                return rules
            if op == 0xFF or self._is_backref_op(op):
                k, v = self._dec_bref_or_shared_kv(op)
                fks, fvs = self._unpack_list_kv(k, v, "RecursorRule")
                for i in range(len(fks)):
                    if fks[i] != _BK_OBJ:
                        raise LtarError("unexpected RecursorRule item")
                    rules.append(
                        self._rec_rule_from_ctor(self.shared_objs[fvs[i]])
                    )
                return rules
            if self._is_scalar_op(op):
                self._expect_zero_scalar(op, "List RecursorRule")
                return rules
            sc_words = self._expect_cons_header(op, "RecursorRule")
            rules.append(self._dec_rec_rule_obj())
            if sc_words > 0:
                zr.skip(sc_words << 3)

    def _dec_constant_info(self):
        zr = self.zr
        op = zr.read_u8()
        shared_ci = False
        if op == 0xFF:
            shared_ci = True
            op = zr.read_u8()
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if shared_ci:
                self._push_bref(k, v)
            if k != _BK_DECL:
                raise LtarError("expected ConstantInfo backref, got kind %d" % k)
            return self.decls[v]

        ci_tag, ci_nobjs, ci_sc = self._parse_ctor_header(op)
        if ci_nobjs != 1 or ci_sc != 0:
            raise LtarError(
                "unexpected ConstantInfo wrapper tag=%d nobjs=%d" % (ci_tag, ci_nobjs)
            )
        if ci_tag < 0 or ci_tag >= len(_CI_EXPECTED_NOBJS):
            raise LtarError("unexpected ConstantInfo tag %d" % ci_tag)

        vop = zr.read_u8()
        shared_val = False
        if vop == 0xFF:
            shared_val = True
            vop = zr.read_u8()
        if self._is_backref_op(vop):
            raise LtarError("unexpected backref for *Val inside ConstantInfo")
        vtag, vnobjs, vsc = self._parse_ctor_header(vop)
        if vtag != 0 or vnobjs != _CI_EXPECTED_NOBJS[ci_tag]:
            raise LtarError("unexpected ConstantInfo[%d] value header" % ci_tag)
        if (ci_tag == 2 and vsc != 0) or (ci_tag != 2 and vsc < 1):
            raise LtarError(
                "unexpected ConstantInfo[%d] scalar count %d" % (ci_tag, vsc)
            )

        name, levels, type_id = self._dec_constant_val()
        if ci_tag == 0:  # axiomInfo -> AxiomVal
            sc0 = self._read_scalar_u64(vsc)
            decl = name.axiom(
                type=None, levels=levels,
                is_unsafe=_sc_byte(sc0, 0) != 0, type_id=type_id,
            )
        elif ci_tag == 1:  # defnInfo -> DefinitionVal
            value_id = self._require_valid_nid(
                self._dec_expr_obj(), "DefinitionVal.value",
            )
            hint = self._dec_hints_obj()
            all_names = self._dec_name_list_obj()
            sc0 = self._read_scalar_u64(vsc)
            sb = _sc_byte(sc0, 0)
            if sb >= len(_SAFETY_FROM_LEAN):
                raise LtarError("unexpected DefinitionSafety byte %d" % sb)
            safety = _SAFETY_FROM_LEAN[sb]
            # Lean 4 emits 1-element mutualDefnDecl with safety=partial and
            # all=[self] for private `partial` `_unsafe_rec` helpers (e.g.
            # `Array.extract.loop._unsafe_rec` in `Init.Prelude`).
            keep_all = (
                len(all_names) > 1
                or (
                    safety == SAFETY_PARTIAL
                    and len(all_names) == 1
                    and all_names[0].syntactic_eq(name)
                )
            )
            decl = name.definition(
                type=None, value=None, hint=hint, levels=levels,
                safety=safety, all=all_names if keep_all else None,
                value_id=value_id, type_id=type_id,
            )
        elif ci_tag == 2:  # thmInfo -> TheoremVal
            value_id = self._require_valid_nid(
                self._dec_expr_obj(), "TheoremVal.value",
            )
            self._skip_obj()  # all
            decl = name.theorem(
                type=None, value=None, levels=levels,
                value_id=value_id, type_id=type_id,
            )
        elif ci_tag == 3:  # opaqueInfo -> OpaqueVal
            value_id = self._require_valid_nid(
                self._dec_expr_obj(), "OpaqueVal.value",
            )
            self._skip_obj()  # all
            sc0 = self._read_scalar_u64(vsc)
            decl = name.opaque(
                type=None, value=None, levels=levels,
                is_unsafe=_sc_byte(sc0, 0) != 0,
                value_id=value_id, type_id=type_id,
            )
        elif ci_tag == 4:  # quotInfo -> QuotVal
            sc0 = self._read_scalar_u64(vsc)
            qkind = _sc_byte(sc0, 0)
            if qkind < 0 or qkind > 3:
                raise LtarError("unexpected QuotKind byte %d" % qkind)
            decl = name.quotient(
                type=None, kind=qkind, levels=levels, type_id=type_id,
            )
        elif ci_tag == 5:  # inductInfo -> InductiveVal
            num_params = self._dec_nat_int_obj()
            num_indices = self._dec_nat_int_obj()
            all_names = self._dec_name_list_obj()
            if not all_names:
                raise LtarError("InductiveVal has empty `all` list")
            ctor_names = self._dec_name_list_obj()
            num_nested = self._dec_nat_int_obj()
            sc0 = self._read_scalar_u64(vsc)
            decl = name.inductive(
                type=None,
                all=all_names,
                num_nested=num_nested,
                num_params=num_params,
                num_indices=num_indices,
                is_reflexive=_sc_byte(sc0, 16) != 0,
                is_recursive=_sc_byte(sc0, 0) != 0,
                levels=levels,
                ctor_names=ctor_names,
                is_unsafe=_sc_byte(sc0, 8) != 0,
                type_id=type_id,
            )
        elif ci_tag == 6:  # ctorInfo -> ConstructorVal
            induct = self._dec_name_obj()
            cidx = self._dec_nat_int_obj()
            num_params = self._dec_nat_int_obj()
            num_fields = self._dec_nat_int_obj()
            sc0 = self._read_scalar_u64(vsc)
            decl = name.constructor(
                type=None,
                num_params=num_params,
                num_fields=num_fields,
                cidx=cidx,
                levels=levels,
                is_unsafe=_sc_byte(sc0, 0) != 0,
                induct=induct,
                type_id=type_id,
            )
        else:  # ci_tag == 7: recInfo -> RecursorVal
            all_names = self._dec_name_list_obj()
            if not all_names:
                raise LtarError("RecursorVal has empty `all` list")
            num_params = self._dec_nat_int_obj()
            num_indices = self._dec_nat_int_obj()
            num_motives = self._dec_nat_int_obj()
            num_minors = self._dec_nat_int_obj()
            rules = self._dec_rec_rules_list_obj()
            sc0 = self._read_scalar_u64(vsc)
            decl = name.recursor(
                type=None,
                all=all_names,
                rules=rules,
                k=_sc_byte(sc0, 0) != 0,
                num_params=num_params,
                num_indices=num_indices,
                num_motives=num_motives,
                num_minors=num_minors,
                levels=levels,
                is_unsafe=_sc_byte(sc0, 8) != 0,
                type_id=type_id,
            )

        if shared_val:
            self.brefs.push(_BK_NONE, 0)

        decl_pos = self._record_decl(decl)
        if shared_ci:
            self.brefs.push(_BK_DECL, decl_pos)
        return decl

    def _record_decl(self, decl):
        prev_pos = self.decl_by_name.get(decl.name, -1)
        if prev_pos >= self.entry_decl_start:
            rel = prev_pos - self.entry_decl_start
            if self.decl_part[rel] < self.cur_part:
                # Multi-part LGZ3 (.olean -> .olean.server -> .olean.private):
                # a later part upgrades an earlier exported stub.
                self.decls[prev_pos] = decl
                self.decl_part[rel] = self.cur_part
                return prev_pos
        pos = len(self.decls)
        self.decls.append(decl)
        self.decl_part.append(self.cur_part)
        if prev_pos < 0:
            self.decl_by_name[decl.name] = pos
        return pos

    def _push_shared_array_bref(self, n, is_constants=False):
        if n == 0:
            self.brefs.push(
                _BK_OBJ,
                _append_idx(self.shared_objs, _LgzObj(-1, [], [], "")),
            )
        elif is_constants:
            self.brefs.push(_BK_CONSTANTS_ARR, 0)
        else:
            self.brefs.push(_BK_NONE, 0)

    def _begin_array_obj(self, label, is_constants=False):
        """Parse an Array field header (handling `0xFF` and backrefs).

        Returns ``(count, shared)``, with ``count == -1`` if a backref was
        consumed.
        """
        zr = self.zr
        shared = False
        op = zr.read_u8()
        if op == 0xFF:
            shared = True
            op = zr.read_u8()
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if shared:
                self._push_bref(k, v)
            if is_constants and k != _BK_CONSTANTS_ARR and (
                k != _BK_OBJ
                or self.shared_objs[v].tag != -1
                or len(self.shared_objs[v].field_kinds) != 0
            ):
                raise LtarError(
                    "unexpected non-empty backref for ModuleData.%s" % label
                )
            return -1, False
        if op != 0x00:
            raise LtarError("expected Array for ModuleData.%s" % label)
        return self._read_nonneg_i64(zr.read_u8(), label), shared

    def decode_module_data(self, part_idx, skip_tail=True):
        """Decode one top-level `ModuleData` object from the `LGZ` stream."""
        self.cur_part = part_idx
        zr = self.zr
        shared_md = False
        op = zr.read_u8()
        if op == 0xFF:
            shared_md = True
            op = zr.read_u8()
        if self._is_backref_op(op):
            k, v = self._read_bref_kv(op)
            if shared_md:
                self._push_bref(k, v)
            return
        tag, num_objs, sc_words = self._parse_ctor_header(op)
        if tag != 0 or num_objs < 3:
            raise LtarError(
                "unexpected ModuleData header tag=%d nobjs=%d" % (tag, num_objs)
            )

        # Field 0: imports (skip, maintaining 0xff backrefs).
        self._skip_obj()

        # Field 1: constNames (Array Name).
        n_cn, shared_cn = self._begin_array_obj("constNames")
        if n_cn >= 0:
            pool = self.name_pool
            i = 0
            while i < n_cn:
                pool.to_dag_idx(self._dec_temp_name_obj())
                i += 1
            if shared_cn:
                self._push_shared_array_bref(n_cn)

        # Field 2: constants (Array ConstantInfo).
        n_cs, shared_cs = self._begin_array_obj(
            "constants", is_constants=True,
        )
        if n_cs >= 0:
            i = 0
            while i < n_cs:
                self._dec_constant_info()
                i += 1
            if shared_cs:
                self._push_shared_array_bref(n_cs, is_constants=True)

        # Remaining fields (extraConstNames, entries, ...): skip only when
        # another LGZ part follows in the same zstd stream.
        if skip_tail:
            f = 3
            while f < num_objs:
                self._skip_obj()
                f += 1
            if sc_words > 0:
                zr.skip(sc_words << 3)
            if shared_md:
                self.brefs.push(_BK_NONE, 0)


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


def load_ltar_fd(fd, keep_binder_names=False, dict_path=None):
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
                    dec = None
                    try:
                        zr = fr.open_zstd_stream(comp_size)
                        dict_id = zr.peek_dict_id()
                        if dict_id != r_uint(0):
                            dd = ddicts.get(dict_id, None)
                            if dd is None:
                                dd = load_zstd_dict(dict_id, dict_path=dict_path)
                                ddicts[dict_id] = dd
                            zr.set_ddict(dd)
                        uncomp_size = _read_lgz_header(zr)
                        if dag is None:
                            dag = _size_initial_dag(uncomp_size, keep_binder_names)
                        dec = _LgzDecoder(
                            zr, dag, next_nid, keep_binder_names,
                            decls, decl_by_name, uncomp_size,
                        )
                        for p in range(part_count):
                            dec.decode_module_data(p, skip_tail=(p + 1 < part_count))
                        next_nid = dec.next_nid
                        if zr.comp_rem > 0:
                            fr.skip(zr.comp_rem)
                    except rzstd.ZstdError as e:
                        raise LtarError(e.msg)
                    finally:
                        if dec is not None:
                            dec.free()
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


def load_ltar_path(path, keep_binder_names=False, dict_path=None):
    """Stream-decode an `.ltar` file at ``path`` into an `LtarResult`."""
    fd = os.open(path, os.O_RDONLY | _O_BINARY, 0o644)
    try:
        return load_ltar_fd(
            fd, keep_binder_names=keep_binder_names, dict_path=dict_path,
        )
    finally:
        rposix.close_quiet(fd)
