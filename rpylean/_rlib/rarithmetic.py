"""
Overflow-checked machine-integer arithmetic helpers extending
``rpython.rlib.rarithmetic``.
"""

from __future__ import absolute_import

from rpython.rlib import jit
from rpython.rlib.objectmodel import we_are_translated
from rpython.rlib.rarithmetic import LONG_BIT, ovfcheck


@jit.dont_look_inside
def gcd(a, b):
    """Iterative Euclidean GCD for non-negative machine integers."""
    if not we_are_translated():
        assert a >= 0 and b >= 0
    while b != 0:
        a, b = b, a % b
    return a


@jit.dont_look_inside
def pow_nonneg_ovf(base, exp):
    """Compute ``base ** exp`` for non-negative machine integers, returning
    ``-1`` if the result overflows a signed machine word."""
    if not we_are_translated():
        assert base >= 0 and exp >= 0
    if exp == 0:
        return 1
    if base == 0:
        return 0
    if base == 1:
        return 1
    if exp > LONG_BIT - 2:
        return -1
    res = 1
    b = base
    e = exp
    try:
        while e > 0:
            if e & 1:
                res = ovfcheck(res * b)
            e >>= 1
            if e > 0:
                b = ovfcheck(b * b)
    except OverflowError:
        return -1
    return res
