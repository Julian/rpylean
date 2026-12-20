"""
Shared Lean 4 runtime / `.olean` / `LGZ` ABI constants and GMP/MPZ limb decoder.

Both the Lean C FFI walker (`rpylean.ffi._runtime`) and the streaming `.ltar` /
`LGZ` decoder (`rpylean._parser._lgz`) read Lean 4's compiled object layout
(constructor tags, binder info, definition safety, `*Val` field counts, and
64-bit little-endian GMP `mpz_t` limbs). Keeping those definitions here ensures
a single source of truth across both frontends.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import always_inline, specialize
from rpython.rlib.rarithmetic import intmask, r_ulonglong
from rpython.rlib.rbigint import rbigint
from rpython.rtyper.lltypesystem import rffi

from rpylean._objects._exprs import (
    _BINDER_DEFAULT,
    _BINDER_IMPLICIT,
    _BINDER_INSTANCE,
    _BINDER_STRICT_IMPLICIT,
)
from rpylean._objects._names import (
    SAFETY_PARTIAL,
    SAFETY_SAFE,
    SAFETY_UNSAFE,
)
from rpylean._rlib import rraw

# ---- Lean 4 constructor tags ----------------------------------------------

#: `List` (`Init.Prelude`): 0=nil, 1=cons(head, tail).
LIST_TAG_CONS = 1

#: `Lean.Name` (`Init.Prelude`): 0=anonymous, 1=str(pre, s), 2=num(pre, i).
NAME_TAG_STR = 1
NAME_TAG_NUM = 2

#: `Lean.Level` (`Lean/Level.lean`): 0=zero .. 5=mvar.
LEVEL_TAG_ZERO = 0
LEVEL_TAG_SUCC = 1
LEVEL_TAG_MAX = 2
LEVEL_TAG_IMAX = 3
LEVEL_TAG_PARAM = 4
LEVEL_TAG_MVAR = 5

#: `Lean.Expr` (`Lean/Expr.lean`): 0=bvar .. 11=proj.
EXPR_TAG_BVAR = 0
EXPR_TAG_FVAR = 1
EXPR_TAG_MVAR = 2
EXPR_TAG_SORT = 3
EXPR_TAG_CONST = 4
EXPR_TAG_APP = 5
EXPR_TAG_LAM = 6
EXPR_TAG_FORALL = 7
EXPR_TAG_LET = 8
EXPR_TAG_LIT = 9
EXPR_TAG_MDATA = 10
EXPR_TAG_PROJ = 11

#: `Lean.Literal` (`Lean/Expr.lean`): 0=natVal, 1=strVal, 2=byteArrayVal.
LIT_TAG_NAT = 0
LIT_TAG_STR = 1
LIT_TAG_BYTE_ARRAY = 2

#: `Lean.ReducibilityHints` (`Lean/Declaration.lean`): 0=opaque, 1=abbrev, 2=regular.
HINTS_TAG_OPAQUE = 0
HINTS_TAG_ABBREV = 1
HINTS_TAG_REGULAR = 2

#: `Lean.ConstantInfo` (`Lean/Declaration.lean`): 0=axiomInfo .. 7=recInfo.
CI_TAG_AXIOM = 0
CI_TAG_DEFN = 1
CI_TAG_THM = 2
CI_TAG_OPAQUE = 3
CI_TAG_QUOT = 4
CI_TAG_INDUCT = 5
CI_TAG_CTOR = 6
CI_TAG_REC = 7

#: Expected object-field counts for `*Val` structs of `ConstantInfo` tags 0..7:
#: AxiomVal, DefinitionVal, TheoremVal, OpaqueVal, QuotVal,
#: InductiveVal, ConstructorVal, RecursorVal.
CI_EXPECTED_NOBJS = [1, 4, 3, 3, 1, 6, 5, 7]

#: `Lean.BinderInfo` (0=default, 1=implicit, 2=strictImplicit, 3=instImplicit)
#: mapped to rpylean's binder style constants.
BINDER_STYLES = [
    _BINDER_DEFAULT,
    _BINDER_IMPLICIT,
    _BINDER_STRICT_IMPLICIT,
    _BINDER_INSTANCE,
]

#: `Lean.DefinitionSafety` (0=unsafe, 1=safe, 2=partial) mapped to rpylean's
#: `SAFETY_*` constants.
SAFETY_FROM_LEAN = [
    SAFETY_UNSAFE,
    SAFETY_SAFE,
    SAFETY_PARTIAL,
]


@always_inline
def binder_style_from_lean(tag):
    """Map a `Lean.BinderInfo` byte to an rpylean binder style constant,
    defaulting to `_BINDER_DEFAULT` if out of range."""
    if 0 <= tag < len(BINDER_STYLES):
        return BINDER_STYLES[tag]
    return _BINDER_DEFAULT


def def_mutual_all(name, safety, all_names):
    """Normalize `DefinitionVal.all` to `None` unless the definition is
    part of a multi-member mutual block or a 1-element partial mutual
    definition (e.g. private `_unsafe_rec` helpers in `Init.Prelude`)."""
    if len(all_names) > 1 or (
        safety == SAFETY_PARTIAL
        and len(all_names) == 1
        and all_names[0].syntactic_eq(name)
    ):
        return all_names
    return None


# ---- Shared divide-and-conquer 64-bit MPZ limb decoder --------------------

@always_inline
def _u64_limb_to_bigint(limb):
    """Convert an unsigned 64-bit limb (`r_ulonglong`) to `rbigint` (32-bit safe)."""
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
    an `rbigint` via divide-and-conquer (``O(n log n)`` shifts/adds).

    Specialized on ``limbs`` so both Python ``list[r_ulonglong]`` (from `LGZ`
    streams) and raw ``rffi.ULONGP`` GMP arrays (from Lean FFI) share one
    implementation without extra copies or wrappers.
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
