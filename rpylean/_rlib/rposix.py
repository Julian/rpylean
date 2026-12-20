"""
POSIX, file-descriptor, cache-directory, and C stdio helpers extending
``rpython.rlib.rposix``.
"""

from __future__ import absolute_import

import errno
import os
import stat
import sys

from rpython.rlib import rposix as _rposix
from rpython.rlib.objectmodel import specialize
from rpython.rlib.rfile import create_popen_file
from rpython.rlib.rstring import StringBuilder
from rpython.rtyper.lltypesystem import lltype, rffi
from rpython.translator.tool.cbuild import ExternalCompilationInfo

_SC_NPROCESSORS_ONLN = getattr(_rposix, "sysconf_names", {}).get(
    "SC_NPROCESSORS_ONLN", -1,
)

_stdio_eci = ExternalCompilationInfo(
    post_include_bits=[
        "RPY_EXTERN void rlib_flush_stdio(void);",
    ],
    separate_module_sources=["""
#include <stdio.h>

RPY_EXTERN void rlib_flush_stdio(void) {
    fflush(NULL);
}
"""],
)
_c_flush_stdio = rffi.llexternal(
    "rlib_flush_stdio", [], lltype.Void,
    compilation_info=_stdio_eci, _nowrapper=True,
)

HAVE_MMAP_SHARED = sys.platform != "win32"
HAVE_FORK = hasattr(os, "fork")
O_BINARY = getattr(os, "O_BINARY", 0)
_IS_WIN32 = sys.platform == "win32"

if HAVE_MMAP_SHARED:
    _mmap_pread_eci = ExternalCompilationInfo(
        includes=["stdint.h"],
        post_include_bits=[
            "RPY_EXTERN intptr_t rlib_pread(int fd, void *buf, intptr_t count, intptr_t offset);",
            "RPY_EXTERN void *rlib_mmap_anon(intptr_t size, int shared);",
            "RPY_EXTERN int rlib_release_anon_pages(void *ptr, intptr_t size);",
            "RPY_EXTERN int rlib_munmap(void *ptr, intptr_t size);",
        ],
        separate_module_sources=["""
#include <errno.h>
#include <stdint.h>
#include <sys/mman.h>
#include <unistd.h>

#ifndef MAP_ANON
#define MAP_ANON MAP_ANONYMOUS
#endif

RPY_EXTERN intptr_t rlib_pread(int fd, void *buf, intptr_t count, intptr_t offset) {
    ssize_t n;
    do {
        n = pread(fd, buf, (size_t)count, (off_t)offset);
    } while (n < 0 && errno == EINTR);
    return (intptr_t)n;
}

RPY_EXTERN void *rlib_mmap_anon(intptr_t size, int shared) {
    void *p;
    if (size <= 0) {
        return NULL;
    }
    p = mmap(NULL, (size_t)size, PROT_READ | PROT_WRITE,
             (shared ? MAP_SHARED : MAP_PRIVATE) | MAP_ANON, -1, 0);
    return (p == MAP_FAILED) ? NULL : p;
}

RPY_EXTERN int rlib_release_anon_pages(void *ptr, intptr_t size) {
    if (!ptr || size <= 0) {
        return 0;
    }
#ifdef __APPLE__
    {
        void *p = mmap(ptr, (size_t)size, PROT_READ | PROT_WRITE,
                       MAP_FIXED | MAP_PRIVATE | MAP_ANON, -1, 0);
        return (p == MAP_FAILED) ? -1 : 0;
    }
#else
    return madvise(ptr, (size_t)size, MADV_DONTNEED);
#endif
}

RPY_EXTERN int rlib_munmap(void *ptr, intptr_t size) {
    if (!ptr || size <= 0) {
        return 0;
    }
    return munmap(ptr, (size_t)size);
}
"""],
    )
    _c_pread = rffi.llexternal(
        "rlib_pread",
        [rffi.INT, rffi.VOIDP, lltype.Signed, lltype.Signed],
        lltype.Signed,
        compilation_info=_mmap_pread_eci,
        save_err=rffi.RFFI_SAVE_ERRNO,
    )
    _c_mmap_anon = rffi.llexternal(
        "rlib_mmap_anon",
        [lltype.Signed, rffi.INT],
        rffi.VOIDP,
        compilation_info=_mmap_pread_eci,
    )
    _c_release_anon_pages = rffi.llexternal(
        "rlib_release_anon_pages",
        [rffi.VOIDP, lltype.Signed],
        rffi.INT,
        compilation_info=_mmap_pread_eci,
        releasegil=False,
    )
    _c_munmap = rffi.llexternal(
        "rlib_munmap",
        [rffi.VOIDP, lltype.Signed],
        rffi.INT,
        compilation_info=_mmap_pread_eci,
        releasegil=False,
    )


def cpu_count():
    """Return the number of online CPUs, or 1 if detection is unavailable."""
    if _SC_NPROCESSORS_ONLN >= 0:
        try:
            n = _rposix.sysconf(_SC_NPROCESSORS_ONLN)
            if n > 0:
                return n
        except OSError:
            pass
    return 1


def ensure_dir(path, mode=0o755):
    """Best-effort ``mkdir`` for a single directory, ignoring ``OSError``."""
    try:
        os.mkdir(path, mode)
    except OSError:
        pass


def makedirs(path, mode=0o755):
    """Best-effort recursive directory creation, ignoring ``OSError``."""
    if not path:
        return
    # Walk prefixes separated by '/' and create each missing component.
    n = len(path)
    i = 1 if path[0] == "/" else 0
    while i < n:
        slash = path.find("/", i)
        if slash < 0:
            ensure_dir(path, mode)
            return
        if slash > i:
            ensure_dir(path[:slash], mode)
        i = slash + 1


if sys.platform == "darwin":
    def _base_cache_dir():
        """The per-user cache directory: ``~/Library/Caches``."""
        home = os.environ.get("HOME")
        if not home:
            return ""
        return home + "/Library/Caches"
else:
    def _base_cache_dir():
        """The per-user cache directory: ``$XDG_CACHE_HOME`` or ``~/.cache``."""
        xdg = os.environ.get("XDG_CACHE_HOME")
        if xdg:
            return xdg
        home = os.environ.get("HOME")
        if not home:
            return ""
        return home + "/.cache"


def user_cache_dir(app_name=None, create=False):
    """Return the per-user cache directory (optionally scoped to ``app_name``),
    or ``""`` if it cannot be determined. When ``create`` is True, best-effort
    create the directory (and any missing parent directories)."""
    base = _base_cache_dir()
    if not base:
        return ""
    target = base + "/" + app_name if app_name else base
    if create:
        makedirs(target)
    return target


def close_quiet(fd):
    """Close file descriptor ``fd`` if non-negative, ignoring ``OSError``."""
    if fd >= 0:
        try:
            os.close(fd)
        except OSError:
            pass


def dup2(old_fd, new_fd):
    """``os.dup2`` retrying on ``EINTR``."""
    while True:
        try:
            os.dup2(old_fd, new_fd)
            return
        except OSError as err:
            if err.errno == errno.EINTR:
                continue
            raise


def write_all(fd, data):
    """Write all bytes of ``data`` to ``fd`` in 64 KiB chunks, retrying EINTR."""
    total = len(data)
    pos = 0
    while pos < total:
        assert pos >= 0
        end = pos + 65536
        if end > total:
            end = total
        chunk = data if (pos == 0 and end == total) else data[pos:end]
        try:
            n = os.write(fd, chunk)
        except OSError as err:
            if err.errno == errno.EINTR:
                continue
            raise
        if n <= 0:
            raise OSError(errno.EPIPE, "short write")
        pos += n


def _read_eintr(fd, n):
    while True:
        try:
            return os.read(fd, n)
        except OSError as err:
            if err.errno == errno.EINTR:
                continue
            raise


def read_all(fd):
    """Read ``fd`` until EOF (retrying EINTR) and return the bytes as a str."""
    sb = StringBuilder()
    while True:
        chunk = _read_eintr(fd, 65536)
        if not chunk:
            break
        sb.append(chunk)
    return sb.build()


def read_exact(fd, n):
    """Read exactly ``n`` bytes from ``fd`` (retrying EINTR), or return
    ``None`` if EOF is reached before ``n`` bytes are read."""
    assert n >= 0
    if n == 0:
        return ""
    first = _read_eintr(fd, n)
    if not first:
        return None
    if len(first) == n:
        return first
    sb = StringBuilder(n)
    sb.append(first)
    got = len(first)
    while got < n:
        rem = n - got
        assert rem > 0
        chunk = _read_eintr(fd, rem)
        if not chunk:
            return None
        sb.append(chunk)
        got += len(chunk)
    return sb.build()


@specialize.argtype(1)
def raw_read(fd, dst, count):
    """Read up to ``count`` bytes from ``fd`` into raw pointer ``dst``,
    retrying on ``EINTR``."""
    assert count >= 0
    void_buf = rffi.cast(rffi.VOIDP, dst)
    while True:
        try:
            return _rposix.handle_posix_error(
                'read', _rposix.c_read(fd, void_buf, count),
            )
        except OSError as err:
            if err.errno != errno.EINTR:
                raise


@specialize.argtype(1)
def raw_pread(fd, dst, count, offset):
    """Read up to ``count`` bytes from ``fd`` at ``offset`` into raw pointer
    ``dst`` without modifying the open file offset, retrying on ``EINTR``."""
    assert count >= 0 and offset >= 0
    if not HAVE_MMAP_SHARED:
        raise OSError(errno.ENOSYS, "pread unavailable")
    return _rposix.handle_posix_error(
        'pread',
        _c_pread(
            rffi.cast(rffi.INT, fd),
            rffi.cast(rffi.VOIDP, dst),
            count,
            offset,
        ),
    )


def _mmap_anon(size, shared):
    if not HAVE_MMAP_SHARED or size <= 0:
        return lltype.nullptr(rffi.VOIDP.TO)
    return _c_mmap_anon(size, rffi.cast(rffi.INT, 1 if shared else 0))


def mmap_shared_anon(size):
    """Map ``size`` zero-filled bytes with ``MAP_SHARED | MAP_ANON``, or
    return a null ``VOIDP`` on failure / unsupported platforms."""
    return _mmap_anon(size, True)


def mmap_private_anon(size):
    """Map ``size`` demand-paged zero-filled bytes with ``MAP_PRIVATE | MAP_ANON``,
    or return a null ``VOIDP`` on failure / unsupported platforms."""
    return _mmap_anon(size, False)


@specialize.argtype(0)
def release_anon_pages(ptr, size):
    """Release physical pages for a page-aligned anonymous ``MAP_PRIVATE``
    region ``[ptr, ptr + size)``, returning it to fresh demand-paged zeros."""
    if not HAVE_MMAP_SHARED or size <= 0:
        return
    vptr = rffi.cast(rffi.VOIDP, ptr)
    if vptr:
        _c_release_anon_pages(vptr, size)


@specialize.argtype(0)
def munmap_raw(ptr, size):
    """Unmap a region previously returned by ``mmap_*_anon``.

    Returns ``0`` on success, ``-1`` on error.
    """
    if not HAVE_MMAP_SHARED or size <= 0:
        return 0
    vptr = rffi.cast(rffi.VOIDP, ptr)
    if vptr:
        return rffi.cast(lltype.Signed, _c_munmap(vptr, size))
    return 0


def waitpid(pid, options=0):
    """``os.waitpid`` retrying on ``EINTR``."""
    while True:
        try:
            return os.waitpid(pid, options)
        except OSError as err:
            if err.errno == errno.EINTR:
                continue
            raise


if HAVE_FORK:
    def describe_wait_status(status, label="worker"):
        """Return a diagnostic message for a non-zero ``waitpid`` status, or ``None``."""
        if os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0:
            return None
        if os.WIFSIGNALED(status):
            return "%s killed by signal %d" % (label, os.WTERMSIG(status))
        if os.WIFEXITED(status):
            return "%s exited with code %d" % (label, os.WEXITSTATUS(status))
        return "%s terminated abnormally (status=%d)" % (label, status)
else:
    def describe_wait_status(status, label="worker"):
        """Return a diagnostic message for a non-zero wait status, or ``None``."""
        if status == 0:
            return None
        return "%s terminated abnormally (status=%d)" % (label, status)


def read_file_bytes(path):
    """Read a regular file at ``path`` into a ``str``, or return ``None`` on error."""
    try:
        st = os.stat(path)
    except OSError:
        return None
    if not stat.S_ISREG(st.st_mode):
        return None
    try:
        fd = os.open(path, os.O_RDONLY | O_BINARY, 0o644)
    except OSError:
        return None
    try:
        return read_all(fd)
    except OSError:
        return None
    finally:
        close_quiet(fd)


def write_file_atomic(path, data, mode=0o644):
    """Write ``data`` to a sibling temp file and rename to ``path``.

    On POSIX, ``os.rename`` atomically replaces an existing ``path``; on
    Windows it raises ``OSError(EEXIST)`` if ``path`` already exists.
    """
    tmp = "%s.tmp.%d" % (path, os.getpid())
    fd = -1
    created = False
    renamed = False
    try:
        fd = os.open(
            tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | O_BINARY, mode,
        )
        created = True
        write_all(fd, data)
        cur = fd
        fd = -1
        os.close(cur)
        os.rename(tmp, path)
        renamed = True
    finally:
        if fd >= 0:
            close_quiet(fd)
        if created and not renamed:
            try:
                os.unlink(tmp)
            except OSError:
                pass


def write_file_atomic_quiet(path, data, mode=0o644):
    """Best-effort :func:`write_file_atomic`, ignoring ``OSError``."""
    try:
        write_file_atomic(path, data, mode)
        return True
    except OSError:
        return False


def popen_first_line(cmd, quiet_stderr=False):
    """Run ``cmd`` via ``popen`` and return its stripped first stdout line, or
    ``None`` on error or empty output."""
    full_cmd = cmd
    if quiet_stderr:
        full_cmd = cmd + (" 2>NUL" if _IS_WIN32 else " 2>/dev/null")
    try:
        pipe = create_popen_file(full_cmd, "r")
    except OSError:
        return None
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
    if not line:
        return None
    return line


def probe_seekable_stream(stream):
    """Return ``(start_pos, total_end, remaining_size)`` for a seekable stream,
    restoring its original offset."""
    start_pos = stream.tell()
    stream.seek(0, 2)
    total_end = stream.tell()
    stream.seek(start_pos, 0)
    return start_pos, total_end, total_end - start_pos


_HAVE_KILL = hasattr(os, "kill")
_SIGTERM = 15


def reap_children(pids, rfds, send_sigterm=False):
    """Best-effort close of open pipe fds and reaping of child pids."""
    for i in range(len(rfds)):
        if rfds[i] >= 0:
            close_quiet(rfds[i])
            rfds[i] = -1
    if send_sigterm and _HAVE_KILL:
        for i in range(len(pids)):
            pid = pids[i]
            if pid > 0:
                try:
                    os.kill(pid, _SIGTERM)
                except OSError:
                    pass
    for i in range(len(pids)):
        pid = pids[i]
        if pid > 0:
            try:
                waitpid(pid)
            except OSError:
                pass
            pids[i] = -1


def flush_stdio():
    """Flush all open C stdio streams (``fflush(NULL)``)."""
    _c_flush_stdio()


class redirect_fd(object):
    """Context manager redirecting file descriptor ``src_fd`` to ``dst_fd``.

    Flushes C stdio before redirecting and before restoring. If ``dup`` or
    ``dup2`` fails, or if ``dst_fd`` is closed (``dup(src_fd) == dst_fd``),
    the block runs without redirecting.
    """

    _attrs_ = ['_src_fd', '_dst_fd', '_saved']

    def __init__(self, src_fd, dst_fd):
        self._src_fd = src_fd
        self._dst_fd = dst_fd
        self._saved = -1

    def __enter__(self):
        flush_stdio()
        saved = -1
        try:
            saved = os.dup(self._src_fd)
            if saved == self._dst_fd:
                close_quiet(saved)
                saved = -1
            else:
                dup2(self._dst_fd, self._src_fd)
        except OSError:
            if saved >= 0:
                close_quiet(saved)
                saved = -1
        self._saved = saved
        return self

    def __exit__(self, *args):
        saved = self._saved
        if saved >= 0:
            self._saved = -1
            flush_stdio()
            try:
                dup2(saved, self._src_fd)
            except OSError:
                pass
            close_quiet(saved)
