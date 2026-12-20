"""
Arbitrary-precision integer conversion helpers extending
``rpython.rlib.rbigint``.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import always_inline, specialize
from rpython.rlib.rarithmetic import intmask, r_ulonglong
from rpython.rlib.rbigint import rbigint
from rpython.rtyper.lltypesystem import rffi

from rpylean._rlib import rraw


@always_inline
def _u64_limb_to_bigint(limb):
    """Convert an unsigned 64-bit limb (``r_ulonglong``) to ``rbigint``
    (32-bit safe)."""
    if rraw.IS_64BIT:
        lo = intmask(limb & r_ulonglong(0xFFFFFFFF))
        hi = intmask(limb >> 32)
        if hi == 0:
            return rbigint.fromint(lo)
        return rbigint.fromint(hi).lshift(32).add(rbigint.fromint(lo))
    hi3 = intmask((limb >> 48) & r_ulonglong(0xFFFF))
    hi2 = intmask((limb >> 32) & r_ulonglong(0xFFFF))
    lo1 = intmask((limb >> 16) & r_ulonglong(0xFFFF))
    lo0 = intmask(limb & r_ulonglong(0xFFFF))
    r = rbigint.fromint(hi3)
    r = r.lshift(16).add(rbigint.fromint(hi2))
    r = r.lshift(16).add(rbigint.fromint(lo1))
    return r.lshift(16).add(rbigint.fromint(lo0))


@specialize.argtype(0)
def limbs_to_bigint(limbs, start, end):
    """Convert little-endian 64-bit unsigned limbs ``limbs[start:end]`` into
    an ``rbigint`` via divide-and-conquer (``O(n log n)`` shifts/adds).

    Specialized on ``limbs`` so both Python ``list[r_ulonglong]`` and raw C
    ``rffi.ULONGP``/``rffi.ULONGLONGP`` arrays share one zero-copy
    implementation.
    """
    count = end - start
    if count <= 0:
        return rbigint.fromint(0)
    if count == 1:
        return _u64_limb_to_bigint(rffi.cast(rffi.ULONGLONG, limbs[start]))
    mid = start + (count >> 1)
    low = limbs_to_bigint(limbs, start, mid)
    high = limbs_to_bigint(limbs, mid, end)
    return high.lshift((mid - start) << 6).add(low)
