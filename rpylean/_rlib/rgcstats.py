"""
Translated-only RPython GC memory, timing, and heap-dump helpers.

Every stat helper returns 0 / 0.0 when running untranslated on PyPy where
``rgc.get_stats`` is unavailable.
"""

from __future__ import absolute_import

import errno
import os

from rpython.rlib import rgc
from rpython.rlib.jit import dont_look_inside
from rpython.rlib.objectmodel import specialize, we_are_translated

from rpylean._rlib.rposix import close_quiet, write_all


@dont_look_inside
@specialize.arg(0)
def _get_stat(stat_id):
    # `dont_look_inside` because `gc_get_stats` has no JIT equivalent
    # and `live_memory`/`peak_memory` may be reached from JIT-traced code.
    if we_are_translated():
        return rgc.get_stats(stat_id)
    return 0


def gc_time_seconds():
    """Total GC time so far in seconds."""
    return _get_stat(rgc.TOTAL_GC_TIME) * 0.001


def bytes_allocated():
    """Current OS-allocated GC heap bytes (arenas including free slots,
    raw-malloced blocks, and nursery).

    Note: this is an instantaneous snapshot, not a monotonic cumulative counter
    — it decreases when major GC releases empty arenas.
    """
    return _get_stat(rgc.TOTAL_ALLOCATED_MEMORY)


def peak_allocated_memory():
    """Process-wide peak OS-allocated GC heap bytes (monotonic high-water mark)."""
    return _get_stat(rgc.PEAK_ALLOCATED_MEMORY)


def live_memory():
    """Current live heap size in bytes."""
    return _get_stat(rgc.TOTAL_MEMORY)


def arena_memory():
    """Live GC-arena bytes (small objects)."""
    return _get_stat(rgc.TOTAL_ARENA_MEMORY)


def rawmalloced_memory():
    """Live raw-malloced bytes (large objects: big lists/dicts/strings)."""
    return _get_stat(rgc.TOTAL_RAWMALLOCED_MEMORY)


def peak_memory():
    """Process-wide peak heap size so far in bytes."""
    return _get_stat(rgc.PEAK_MEMORY)


def dump_heap(heap_path, typeids_path):
    """
    Dump the translated RPython heap and compressed typeids table to disk.

    Raises ``OSError`` if either output file cannot be opened or written.
    """
    fd = -1
    try:
        fd = os.open(
            heap_path,
            os.O_WRONLY | os.O_CREAT | os.O_TRUNC,
            0o644,
        )
        if not rgc.dump_rpy_heap(fd):
            raise OSError(errno.EIO, "dump_rpy_heap failed")
        cur = fd
        fd = -1
        os.close(cur)
        fd = os.open(
            typeids_path,
            os.O_WRONLY | os.O_CREAT | os.O_TRUNC,
            0o644,
        )
        # ``get_typeids_z`` hands back a low-level char array,
        # not a str — join it the way pypy's gc module does.
        array = rgc.get_typeids_z()
        blob = ''.join([array[i] for i in range(len(array))])
        write_all(fd, blob)
        cur = fd
        fd = -1
        os.close(cur)
    finally:
        close_quiet(fd)
