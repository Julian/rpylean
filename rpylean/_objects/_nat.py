"""
Kernel-native binary `Nat` arithmetic op dispatch and `rbigint` evaluation.
"""

from rpylean._objects._exprs import (
    _BIG_ONE,
    _BIG_ZERO,
    _REDUCE_POW_MAX_EXP,
    BOOL_FALSE,
    BOOL_TRUE,
    NAT_ADD,
    NAT_BEQ,
    NAT_BLE,
    NAT_DIV,
    NAT_GCD,
    NAT_LAND,
    NAT_LOR,
    NAT_MOD,
    NAT_MUL,
    NAT_POW,
    NAT_SHIFT_LEFT,
    NAT_SHIFT_RIGHT,
    NAT_SUB,
    NAT_XOR,
    _mk_litnat,
)
from rpylean._objects._names import name_eq

NAT_OP_NONE = 0
NAT_OP_ADD = 1
NAT_OP_SUB = 2
NAT_OP_MUL = 3
NAT_OP_POW = 4
NAT_OP_GCD = 5
NAT_OP_MOD = 6
NAT_OP_DIV = 7
NAT_OP_BEQ = 8
NAT_OP_BLE = 9
NAT_OP_LAND = 10
NAT_OP_LOR = 11
NAT_OP_XOR = 12
NAT_OP_SHL = 13
NAT_OP_SHR = 14


def nat_op_id(name):
    """Tag identifying a kernel native binary Nat op, or `NAT_OP_NONE`."""
    # Use `name_eq` (`@always_inline` pointer identity) so a promoted name folds in the JIT.
    if name_eq(name, NAT_ADD.name):
        return NAT_OP_ADD
    if name_eq(name, NAT_SUB.name):
        return NAT_OP_SUB
    if name_eq(name, NAT_MUL.name):
        return NAT_OP_MUL
    if name_eq(name, NAT_POW.name):
        return NAT_OP_POW
    if name_eq(name, NAT_GCD.name):
        return NAT_OP_GCD
    if name_eq(name, NAT_MOD.name):
        return NAT_OP_MOD
    if name_eq(name, NAT_DIV.name):
        return NAT_OP_DIV
    if name_eq(name, NAT_BEQ.name):
        return NAT_OP_BEQ
    if name_eq(name, NAT_BLE.name):
        return NAT_OP_BLE
    if name_eq(name, NAT_LAND.name):
        return NAT_OP_LAND
    if name_eq(name, NAT_LOR.name):
        return NAT_OP_LOR
    if name_eq(name, NAT_XOR.name):
        return NAT_OP_XOR
    if name_eq(name, NAT_SHIFT_LEFT.name):
        return NAT_OP_SHL
    if name_eq(name, NAT_SHIFT_RIGHT.name):
        return NAT_OP_SHR
    return NAT_OP_NONE


def is_nat_binop(name):
    """Whether ``name`` is one of the kernel's native binary Nat ops."""
    return nat_op_id(name) != NAT_OP_NONE


def nat_op_bigint(op_id, v1, v2):
    """Evaluate one of the 12 arithmetic `NAT_OP_*` ops on `rbigint`s, or
    return ``None`` if `op_id` declines (exponent/shift past cap) or is not
    an arithmetic op."""
    if op_id == NAT_OP_ADD:
        return v1.add(v2)
    if op_id == NAT_OP_SUB:
        if v1.lt(v2):
            return _BIG_ZERO
        return v1.sub(v2)
    if op_id == NAT_OP_MUL:
        return v1.mul(v2)
    if op_id == NAT_OP_POW:
        if v2.eq(_BIG_ZERO) or v1.eq(_BIG_ONE):
            return _BIG_ONE
        if v1.eq(_BIG_ZERO):
            return _BIG_ZERO
        if v2.gt(_REDUCE_POW_MAX_EXP):
            return None
        return v1.pow(v2)
    if op_id == NAT_OP_GCD:
        return v1.gcd(v2)
    if op_id == NAT_OP_MOD:
        if v2.eq(_BIG_ZERO):
            return v1
        return v1.mod(v2)
    if op_id == NAT_OP_DIV:
        if v2.eq(_BIG_ZERO):
            return _BIG_ZERO
        return v1.div(v2)
    if op_id == NAT_OP_LAND:
        return v1.and_(v2)
    if op_id == NAT_OP_LOR:
        return v1.or_(v2)
    if op_id == NAT_OP_XOR:
        return v1.xor(v2)
    if op_id == NAT_OP_SHL:
        if v1.eq(_BIG_ZERO):
            return _BIG_ZERO
        if v2.eq(_BIG_ZERO):
            return v1
        if v2.gt(_REDUCE_POW_MAX_EXP):
            return None
        return v1.lshift(v2.toint())
    if op_id == NAT_OP_SHR:
        if v1.eq(_BIG_ZERO):
            return _BIG_ZERO
        try:
            shift = v2.toint()
        except OverflowError:
            return _BIG_ZERO
        return v1.rshift(shift)
    return None


def nat_binop_value(name, v1, v2):
    """
    The native result of the binary Nat op ``name`` on the literal
    values ``v1`` and ``v2``: a ``LitNat``, a ``Bool`` constant for
    the predicates, or ``None`` when the op declines (a power with an
    exponent past the cap).
    """
    op_id = nat_op_id(name)
    if op_id == NAT_OP_BEQ:
        return BOOL_TRUE if v1.eq(v2) else BOOL_FALSE
    if op_id == NAT_OP_BLE:
        return BOOL_TRUE if v1.le(v2) else BOOL_FALSE
    res = nat_op_bigint(op_id, v1, v2)
    if res is None:
        return None
    return _mk_litnat(res)
