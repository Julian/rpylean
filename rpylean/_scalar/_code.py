"""
Persistent immutable CodeNode representation, value/continuation types,
native Nat arithmetic helpers, and AST/ExprArena -> CodeNode compiler
for rpylean's JIT-traced scalar VM (`rpylean._scalar._vm`).
"""

import sys

from rpython.rlib import jit
from rpython.rlib.objectmodel import r_dict
from rpython.rlib.rarithmetic import LONG_BIT, ovfcheck
from rpython.rlib.rbigint import rbigint

from rpylean._env._analyses import (
    _pm_decl_ret_sort,
    init_prop_mask,
)
from rpylean._env._lookup import find_decl
from rpylean._objects._ir import (
    KIND_APP,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    is_leaf,
)
from rpylean.objects import (
    BOOL_FALSE,
    BOOL_TRUE,
    NAT_OP_ADD as OP_ADD,
    NAT_OP_BEQ as OP_BEQ,
    NAT_OP_BLE as OP_BLE,
    NAT_OP_DIV as OP_DIV,
    NAT_OP_GCD as OP_GCD,
    NAT_OP_LAND as OP_LAND,
    NAT_OP_LOR as OP_LOR,
    NAT_OP_MOD as OP_MOD,
    NAT_OP_MUL as OP_MUL,
    NAT_OP_NONE as OP_NONE,
    NAT_OP_POW as OP_POW,
    NAT_OP_SHL as OP_SHL,
    NAT_OP_SHR as OP_SHR,
    NAT_OP_SUB as OP_SUB,
    NAT_OP_XOR as OP_XOR,
    NAT_ZERO,
    App,
    BVar,
    Const,
    Constructor,
    Definition,
    Inductive,
    Lambda,
    Let,
    LitNat,
    LitStr,
    Proj,
    Quotient,
    Recursor,
    _BIG_ONE,
    _BIG_ZERO,
    _NAT_REC_NAME,
    _NAT_SUCC_NAME,
    _QUOT_LIFT_NAME,
    _QUOT_MK_NAME,
    _canonical_const,
    expr_id_dict,
    nat_op_bigint,
    nat_op_id,
    syntactic_eq,
)


# ---- Bail signal ---------------------------------------------------------

class _EvalBail(Exception):
    """Raised when evaluation encounters a stuck neutral, K-like recursor on
    a non-constructor, or unsupported construct; the caller falls back to
    `KernelChecker`'s general reduction/def_eq."""


# ---- Constructor tags ----------------------------------------------------

CTOR_NORMAL = 0
CTOR_BOOL_TRUE = 1
CTOR_BOOL_FALSE = 2
CTOR_NAT_ZERO = 3
CTOR_NAT_SUCC = 4
CTOR_QUOT_MK = 5


# ---- CodeNode tags -------------------------------------------------------

TAG_VAL = 0
TAG_BVAR = 1
TAG_LAM = 2
TAG_APP = 3
TAG_LET = 4
TAG_PROJ = 5
TAG_CTOR = 6
TAG_DEF = 7
TAG_REC = 8
TAG_QUOT_LIFT = 9
TAG_OPAQUE = 10
TAG_NAT_OP = 11
TAG_FULL_CTOR = 12
TAG_THUNK = 13


# ---- Runtime slots (Values and Thunks) -----------------------------------

class Slot(object):
    """Either an already-evaluated WHNF `Val` or a call-by-need `Thunk`."""

    _attrs_ = []


class Val(Slot):
    """A value in weak head normal form."""

    _attrs_ = []


class VSmallNat(Val):
    """A non-negative Nat fitting in a signed machine word."""

    _attrs_ = ['n']
    _immutable_fields_ = ['n']

    def __init__(self, n):
        self.n = n


_MAX_SMALL_NAT = rbigint.fromint((1 << (LONG_BIT - 3)) - 1)
_SMALL_NATS = [VSmallNat(i) for i in range(256)]
_NAT_ZERO_VAL = _SMALL_NATS[0]


def mk_small_nat(n):
    if not jit.we_are_jitted() and 0 <= n < 256:
        return _SMALL_NATS[n]
    return VSmallNat(n)


def mk_const_small_nat(n):
    if 0 <= n < 256:
        return _SMALL_NATS[n]
    return VSmallNat(n)


class VBigNat(Val):
    """A Nat too large for a signed machine word."""

    _attrs_ = ['big']
    _immutable_fields_ = ['big']

    def __init__(self, big):
        self.big = big


def mk_nat_from_bigint(big):
    if big.le(_MAX_SMALL_NAT) and big.ge(_BIG_ZERO):
        return mk_small_nat(big.toint())
    return VBigNat(big)


def mk_const_nat_from_bigint(big):
    if big.le(_MAX_SMALL_NAT) and big.ge(_BIG_ZERO):
        return mk_const_small_nat(big.toint())
    return VBigNat(big)


class VCtor(Val):
    """A saturated constructor application storing only its `num_fields` fields."""

    _attrs_ = ['ctor_node']
    _immutable_fields_ = ['ctor_node']

    def __init__(self, ctor_node):
        self.ctor_node = ctor_node


class VCtor0(VCtor):
    """A saturated constructor with 0 fields (shared singleton per CCtor)."""

    _attrs_ = []


class VCtor1(VCtor):
    """A saturated constructor with 1 field (no array allocation)."""

    _attrs_ = ['f0']
    _immutable_fields_ = ['f0']

    def __init__(self, ctor_node, f0):
        self.ctor_node = ctor_node
        self.f0 = f0


class VCtor2(VCtor):
    """A saturated constructor with 2 fields (no array allocation)."""

    _attrs_ = ['f0', 'f1']
    _immutable_fields_ = ['f0', 'f1']

    def __init__(self, ctor_node, f0, f1):
        self.ctor_node = ctor_node
        self.f0 = f0
        self.f1 = f1


class VCtorN(VCtor):
    """A saturated constructor with 3+ fields."""

    _attrs_ = ['fields']
    _immutable_fields_ = ['fields[*]']

    def __init__(self, ctor_node, fields):
        self.ctor_node = ctor_node
        self.fields = fields


class VPartialCtor(Val):
    """An under-applied constructor waiting for more arguments."""

    _attrs_ = ['ctor_node', 'collected']
    _immutable_fields_ = ['ctor_node', 'collected[*]']

    def __init__(self, ctor_node, collected):
        self.ctor_node = ctor_node
        self.collected = collected


class VClosure(Val):
    """An unapplied lambda closed over its environment."""

    _attrs_ = ['lam_node', 'env']
    _immutable_fields_ = ['lam_node', 'env']

    def __init__(self, lam_node, env):
        self.lam_node = lam_node
        self.env = env


class VAtom(Val):
    """An inert non-reducible value (Sort, ForAll, opaque const, etc.)."""

    _attrs_ = []


_V_ATOM = VAtom()


class VLitStr(Val):
    """A string literal, lazily expanded to its kernel `String.ofList`
    constructor value on first projection or recursor match."""

    _attrs_ = ['lit', 'expanded']
    _immutable_fields_ = ['lit']

    def __init__(self, lit):
        self.lit = lit
        self.expanded = None


class Thunk(Slot):
    """A call-by-need suspension, updated in place when first forced."""

    _attrs_ = ['val', 'code', 'env']
    _immutable_fields_ = ['code', 'env']

    def __init__(self, code, env):
        self.val = None
        self.code = code
        self.env = env


class RecNatThunk(Thunk):
    """Suspended `Nat.rec motive zero_case succ_case pred`."""

    _attrs_ = ['motive', 'zero_case', 'succ_case', 'pred_slot']
    _immutable_fields_ = ['motive', 'zero_case', 'succ_case', 'pred_slot']

    def __init__(self, rec_node, motive, zero_case, succ_case, pred_slot):
        self.val = None
        self.code = rec_node
        self.env = None
        self.motive = motive
        self.zero_case = zero_case
        self.succ_case = succ_case
        self.pred_slot = pred_slot


# ---- Linked de Bruijn environment ----------------------------------------

class Env(object):
    """Compact immutable linked de Bruijn environment (24 bytes, zero guards)."""

    _attrs_ = ['slot', 'prev']
    _immutable_fields_ = ['slot', 'prev']

    def __init__(self, slot, prev):
        self.slot = slot
        self.prev = prev


def extend_env(prev, slot):
    return Env(slot, prev)


@jit.unroll_safe
def _lookup_small(env, idx):
    cur = env
    i = idx
    while i > 0:
        cur = cur.prev
        if cur is None:
            raise _EvalBail()
        i -= 1
    return cur.slot


@jit.dont_look_inside
def _lookup_deep(env, idx):
    cur = env
    i = idx
    while i > 0:
        cur = cur.prev
        if cur is None:
            raise _EvalBail()
        i -= 1
    return cur.slot


def lookup_env(env, idx):
    if env is None or idx < 0:
        raise _EvalBail()
    if idx <= 8:
        return _lookup_small(env, idx)
    return _lookup_deep(env, idx)


# ---- Linked argument and continuation stacks -----------------------------

class ArgNode(object):
    """Immutable linked argument stack (virtualized away inside JIT loops)."""

    _attrs_ = ['slot', 'tail']
    _immutable_fields_ = ['slot', 'tail']

    def __init__(self, slot, tail):
        self.slot = slot
        self.tail = tail


class Cont(object):
    _attrs_ = ['next']
    _immutable_fields_ = ['next']


class KUpdate(Cont):
    _attrs_ = ['thunk', 'args']
    _immutable_fields_ = ['thunk', 'args']

    def __init__(self, thunk, args, next):
        self.thunk = thunk
        self.args = args
        self.next = next


class KProj(Cont):
    _attrs_ = ['struct_id', 'field_idx', 'args']
    _immutable_fields_ = ['struct_id', 'field_idx', 'args']

    def __init__(self, struct_id, field_idx, args, next):
        self.struct_id = struct_id
        self.field_idx = field_idx
        self.args = args
        self.next = next


class KRecMajor(Cont):
    _attrs_ = ['rec_node', 'prefix', 'args']
    _immutable_fields_ = ['rec_node', 'prefix[*]', 'args']

    def __init__(self, rec_node, prefix, args, next):
        self.rec_node = rec_node
        self.prefix = prefix
        self.args = args
        self.next = next


class KNatOp1(Cont):
    _attrs_ = ['op_id', 'arg2', 'args']
    _immutable_fields_ = ['op_id', 'arg2', 'args']

    def __init__(self, op_id, arg2, args, next):
        self.op_id = op_id
        self.arg2 = arg2
        self.args = args
        self.next = next


class KNatOp2(Cont):
    _attrs_ = ['op_id', 'v1', 'args']
    _immutable_fields_ = ['op_id', 'v1', 'args']

    def __init__(self, op_id, v1, args, next):
        self.op_id = op_id
        self.v1 = v1
        self.args = args
        self.next = next


class KNatSucc(Cont):
    _attrs_ = ['succs']
    _immutable_fields_ = ['succs']

    def __init__(self, succs, next):
        self.succs = succs
        self.next = next


class KQuotLift(Cont):
    _attrs_ = ['fn_slot', 'args']
    _immutable_fields_ = ['fn_slot', 'args']

    def __init__(self, fn_slot, args, next):
        self.fn_slot = fn_slot
        self.args = args
        self.next = next


# ---- Immutable CodeNode graph --------------------------------------------

#: Sticky bit in `CodeNode._bvar_mask` indicating a free `BVar(idx)` with
#: `idx >= 61` (conservative: treated as potentially referencing any binder).
_BVAR_OVERFLOW_BIT = 1 << 61


class CodeNode(object):
    _attrs_ = ['tag', 'jit_hot', '_bvar_mask']
    _immutable_fields_ = ['tag', 'jit_hot?', '_bvar_mask']
    jit_hot = False
    _bvar_mask = 0


class CVal(CodeNode):
    _attrs_ = ['val']
    _immutable_fields_ = ['val']

    def __init__(self, val):
        self.tag = TAG_VAL
        self._bvar_mask = 0
        self.val = val


class CThunk(CodeNode):
    """A closed expression pre-wrapped in a single shared call-by-need Thunk."""

    _attrs_ = ['thunk']
    _immutable_fields_ = ['thunk']

    def __init__(self, thunk):
        self.tag = TAG_THUNK
        self._bvar_mask = 0
        self.thunk = thunk


class CBVar(CodeNode):
    _attrs_ = ['idx']
    _immutable_fields_ = ['idx']

    def __init__(self, idx):
        self.tag = TAG_BVAR
        self.idx = idx
        self._bvar_mask = (1 << idx) if idx < 61 else _BVAR_OVERFLOW_BIT


class CLam(CodeNode):
    _attrs_ = ['body', 'closed_val', 'uses_arg']
    _immutable_fields_ = ['body', 'closed_val', 'uses_arg']

    def __init__(self, body):
        self.tag = TAG_LAM
        self.body = body
        bm = body._bvar_mask
        self.uses_arg = (bm & 1) != 0 or (bm & _BVAR_OVERFLOW_BIT) != 0
        out_mask = (bm >> 1) | (bm & _BVAR_OVERFLOW_BIT)
        self._bvar_mask = out_mask
        self.closed_val = VClosure(self, None) if out_mask == 0 else None


class CApp(CodeNode):
    """Flattened application spine `fn args[0] args[1] ... args[n-1]`."""

    _attrs_ = ['fn', 'args']
    _immutable_fields_ = ['fn', 'args[*]']

    def __init__(self, fn, args):
        self.tag = TAG_APP
        self.fn = fn
        self.args = args
        m = fn._bvar_mask
        for a in args:
            m |= a._bvar_mask
        self._bvar_mask = m


class CLet(CodeNode):
    _attrs_ = ['val_code', 'body', 'uses_val']
    _immutable_fields_ = ['val_code', 'body', 'uses_val']

    def __init__(self, val_code, body):
        self.tag = TAG_LET
        self.val_code = val_code
        self.body = body
        bm = body._bvar_mask
        self.uses_val = (bm & 1) != 0 or (bm & _BVAR_OVERFLOW_BIT) != 0
        self._bvar_mask = val_code._bvar_mask | (bm >> 1) | (bm & _BVAR_OVERFLOW_BIT)


class CProj(CodeNode):
    _attrs_ = ['struct_code', 'struct_id', 'field_idx']
    _immutable_fields_ = ['struct_code', 'struct_id', 'field_idx']

    def __init__(self, struct_code, struct_id, field_idx):
        self.tag = TAG_PROJ
        self.struct_code = struct_code
        self.struct_id = struct_id
        self.field_idx = field_idx
        self._bvar_mask = struct_code._bvar_mask


class CCtor(CodeNode):
    _attrs_ = [
        'cidx', 'ctor_id', 'induct_id', 'num_params', 'num_fields',
        'total_arity', 'tag_kind', 'prop_field_mask',
        'zero_field_val', 'singleton_val',
    ]
    _immutable_fields_ = [
        'cidx', 'ctor_id', 'induct_id', 'num_params', 'num_fields',
        'total_arity', 'tag_kind', 'prop_field_mask',
        'zero_field_val', 'singleton_val',
    ]

    def __init__(self, cidx, ctor_id, induct_id, num_params, num_fields,
                 tag_kind, prop_field_mask=0):
        self.tag = TAG_CTOR
        self._bvar_mask = 0
        self.cidx = cidx
        self.ctor_id = ctor_id
        self.induct_id = induct_id
        self.num_params = num_params
        self.num_fields = num_fields
        self.total_arity = num_params + num_fields
        self.tag_kind = tag_kind
        self.prop_field_mask = prop_field_mask
        if tag_kind == CTOR_NAT_ZERO:
            self.zero_field_val = _NAT_ZERO_VAL
            self.singleton_val = _NAT_ZERO_VAL
        elif num_fields == 0:
            v = VCtor0(self)
            self.zero_field_val = v
            self.singleton_val = v if self.total_arity == 0 else None
        else:
            self.zero_field_val = None
            self.singleton_val = None


class CFullCtor(CodeNode):
    """Saturated constructor application storing only its `num_fields` field codes."""

    _attrs_ = ['ctor_node', 'field_codes']
    _immutable_fields_ = ['ctor_node', 'field_codes[*]']

    def __init__(self, ctor_node, field_codes):
        self.tag = TAG_FULL_CTOR
        self.ctor_node = ctor_node
        self.field_codes = field_codes
        m = 0
        for f in field_codes:
            m |= f._bvar_mask
        self._bvar_mask = m


class CNatOp(CodeNode):
    """First-class native binary Nat operation body (`fun a b => op a b`)."""

    _attrs_ = ['op_id']
    _immutable_fields_ = ['op_id']

    def __init__(self, op_id):
        self.tag = TAG_NAT_OP
        self.op_id = op_id
        self._bvar_mask = 3


_NAT_OP_BODIES = [CLam(CLam(CNatOp(op_id))) for op_id in range(15)]


class CDef(CodeNode):
    _attrs_ = [
        'const', 'decl', 'nat_op', 'body', 'is_compiled', 'name_str',
        'self_thunk',
    ]
    _immutable_fields_ = [
        'const', 'decl', 'nat_op', 'body?', 'is_compiled?', 'name_str',
        'self_thunk',
    ]

    def __init__(self, const, decl, nat_op):
        self.tag = TAG_DEF
        self._bvar_mask = 0
        self.const = const
        self.decl = decl
        self.nat_op = nat_op
        if nat_op != OP_NONE:
            self.body = _NAT_OP_BODIES[nat_op]
            self.is_compiled = True
        else:
            self.body = None
            self.is_compiled = False
        self.name_str = const.name.str()
        self.self_thunk = Thunk(self, None)


class CRec(CodeNode):
    _attrs_ = [
        'induct_id', 'skip', 'keep', 'is_nat_rec', 'is_simple_cidx',
        'rules_rhs', 'rules_nfields', 'rules_ctor_ids', 'rules_is_rec',
        'name_str',
    ]
    _immutable_fields_ = [
        'induct_id', 'skip', 'keep', 'is_nat_rec', 'is_simple_cidx',
        'rules_rhs[*]', 'rules_nfields[*]', 'rules_ctor_ids[*]',
        'rules_is_rec[*]', 'name_str',
    ]

    def __init__(self, name_str, induct_id, skip, keep, is_nat_rec,
                 is_simple_cidx, rules_rhs, rules_nfields, rules_ctor_ids,
                 rules_is_rec):
        self.tag = TAG_REC
        self._bvar_mask = 0
        self.induct_id = induct_id
        self.skip = skip
        self.keep = keep
        self.is_nat_rec = is_nat_rec
        self.is_simple_cidx = is_simple_cidx
        self.rules_rhs = rules_rhs
        self.rules_nfields = rules_nfields
        self.rules_ctor_ids = rules_ctor_ids
        self.rules_is_rec = rules_is_rec
        self.name_str = name_str

    @jit.elidable
    def rule_index(self, ctor_node):
        if self.is_simple_cidx and ctor_node.induct_id == self.induct_id:
            cidx = ctor_node.cidx
            if 0 <= cidx < len(self.rules_rhs):
                return cidx
        cid = ctor_node.ctor_id
        ids = self.rules_ctor_ids
        i = 0
        n = len(ids)
        while i < n:
            if ids[i] == cid:
                return i
            i += 1
        return -1


class CQuotLift(CodeNode):
    _attrs_ = []

    def __init__(self):
        self.tag = TAG_QUOT_LIFT


_C_QUOT_LIFT = CQuotLift()


class COpaque(CodeNode):
    _attrs_ = []

    def __init__(self):
        self.tag = TAG_OPAQUE


_C_OPAQUE = COpaque()
_C_ATOM = CVal(_V_ATOM)


_BVAR_CACHE_SIZE = 128
_BVAR_NODES = [CBVar(i) for i in range(_BVAR_CACHE_SIZE)]


def _mk_bvar(idx):
    if 0 <= idx < _BVAR_CACHE_SIZE:
        return _BVAR_NODES[idx]
    return CBVar(idx)


# ---- Native Nat operations -----------------------------------------------

def _to_bigint(v):
    if isinstance(v, VSmallNat):
        return rbigint.fromint(v.n)
    assert isinstance(v, VBigNat)
    return v.big


@jit.dont_look_inside
def _small_gcd(a, b):
    while b != 0:
        a, b = b, a % b
    return a


@jit.dont_look_inside
def _small_pow(base, exp):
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


@jit.dont_look_inside
def _eval_nat_op_big(op_id, v1, v2, cache):
    b1 = _to_bigint(v1)
    b2 = _to_bigint(v2)
    if op_id == OP_BEQ or op_id == OP_BLE:
        cond = b1.eq(b2) if op_id == OP_BEQ else b1.le(b2)
        res = cache.v_true if cond else cache.v_false
        if res is None:
            raise _EvalBail()
        return res
    res = nat_op_bigint(op_id, b1, b2)
    if res is None:
        raise _EvalBail()
    return mk_nat_from_bigint(res)


def _eval_nat_op(op_id, v1, v2, cache):
    if isinstance(v1, VSmallNat) and isinstance(v2, VSmallNat):
        a = v1.n
        b = v2.n
        if op_id == OP_ADD:
            try:
                return mk_small_nat(ovfcheck(a + b))
            except OverflowError:
                pass
        elif op_id == OP_SUB:
            return mk_small_nat(a - b if a >= b else 0)
        elif op_id == OP_MUL:
            try:
                return mk_small_nat(ovfcheck(a * b))
            except OverflowError:
                pass
        elif op_id == OP_POW:
            r = _small_pow(a, b)
            if r >= 0:
                return mk_small_nat(r)
        elif op_id == OP_MOD:
            return mk_small_nat(a if b == 0 else a % b)
        elif op_id == OP_DIV:
            return mk_small_nat(0 if b == 0 else a // b)
        elif op_id == OP_BEQ:
            res = cache.v_true if a == b else cache.v_false
            if res is None:
                raise _EvalBail()
            return res
        elif op_id == OP_BLE:
            res = cache.v_true if a <= b else cache.v_false
            if res is None:
                raise _EvalBail()
            return res
        elif op_id == OP_LAND:
            return mk_small_nat(a & b)
        elif op_id == OP_LOR:
            return mk_small_nat(a | b)
        elif op_id == OP_XOR:
            return mk_small_nat(a ^ b)
        elif op_id == OP_SHR:
            if b >= LONG_BIT:
                return _NAT_ZERO_VAL
            return mk_small_nat(a >> b)
        elif op_id == OP_SHL:
            if a == 0:
                return _NAT_ZERO_VAL
            if b < LONG_BIT - 1 and a <= (sys.maxint >> b):
                return mk_small_nat(a << b)
        elif op_id == OP_GCD:
            return mk_small_nat(_small_gcd(a, b))
    return _eval_nat_op_big(op_id, v1, v2, cache)


def _add_small_int(n, k):
    try:
        return mk_small_nat(ovfcheck(n + k))
    except OverflowError:
        return VBigNat(rbigint.fromint(n).add(rbigint.fromint(k)))


# ---- CodeCache (persistent per Environment) ------------------------------

def _const_eq(a, b):
    return syntactic_eq(a, b)


def _const_hash(a):
    return a.hash()


def _subst_const_levels(const, level_subst):
    if level_subst is None or not const.levels:
        return const
    return const.subst_levels(level_subst)


def _code_has_rec(root):
    stack = [root]
    visited = {}
    while stack:
        n = stack.pop()
        if n is None or n in visited:
            continue
        visited[n] = None
        tag = n.tag
        if tag == TAG_REC:
            return True
        if tag == TAG_APP:
            assert isinstance(n, CApp)
            stack.append(n.fn)
            for a in n.args:
                stack.append(a)
        elif tag == TAG_LAM:
            assert isinstance(n, CLam)
            stack.append(n.body)
        elif tag == TAG_LET:
            assert isinstance(n, CLet)
            stack.append(n.val_code)
            stack.append(n.body)
        elif tag == TAG_PROJ:
            assert isinstance(n, CProj)
            stack.append(n.struct_code)
        elif tag == TAG_FULL_CTOR:
            assert isinstance(n, CFullCtor)
            for a in n.field_codes:
                stack.append(a)
        elif tag == TAG_THUNK:
            assert isinstance(n, CThunk)
            stack.append(n.thunk.code)
    return False


def _rewrite_skip(node, d, is_swap):
    bm = node._bvar_mask
    if (bm & _BVAR_OVERFLOW_BIT) != 0:
        return False
    if d >= 61:
        return True
    if is_swap:
        if d == 60:
            return (bm & (1 << 60)) == 0
        return (bm & (3 << d)) == 0
    return (bm >> d) == 0


def _rewrite_bvars(root, is_swap):
    """Iteratively rewrite free de Bruijn indices in a `CodeNode` DAG:
    - `is_swap=False`: shift down by 1 every free `BVar(idx)` with `idx > d`
      (assumes `BVar(d)` does not occur free).
    - `is_swap=True`: swap free `BVar(d)` and `BVar(d + 1)`.
    """
    if _rewrite_skip(root, 0, is_swap):
        return root
    memos = [{}]
    stack_n = [root]
    stack_d = [0]
    stack_st = [0]
    while stack_n:
        n = stack_n.pop()
        d = stack_d.pop()
        st = stack_st.pop()
        while d >= len(memos):
            memos.append({})
        memo = memos[d]
        if n in memo:
            continue
        if _rewrite_skip(n, d, is_swap):
            memo[n] = n
            continue
        tag = n.tag
        if st == 0:
            if tag == TAG_BVAR:
                assert isinstance(n, CBVar)
                idx = n.idx
                if is_swap:
                    if idx == d:
                        memo[n] = _mk_bvar(d + 1)
                    elif idx == d + 1:
                        memo[n] = _mk_bvar(d)
                    else:
                        memo[n] = n
                else:
                    memo[n] = _mk_bvar(idx - 1) if idx > d else n
            elif tag == TAG_LAM:
                assert isinstance(n, CLam)
                stack_n.append(n)
                stack_d.append(d)
                stack_st.append(1)
                stack_n.append(n.body)
                stack_d.append(d + 1)
                stack_st.append(0)
            elif tag == TAG_APP:
                assert isinstance(n, CApp)
                stack_n.append(n)
                stack_d.append(d)
                stack_st.append(1)
                stack_n.append(n.fn)
                stack_d.append(d)
                stack_st.append(0)
                for a in n.args:
                    stack_n.append(a)
                    stack_d.append(d)
                    stack_st.append(0)
            elif tag == TAG_LET:
                assert isinstance(n, CLet)
                stack_n.append(n)
                stack_d.append(d)
                stack_st.append(1)
                stack_n.append(n.val_code)
                stack_d.append(d)
                stack_st.append(0)
                stack_n.append(n.body)
                stack_d.append(d + 1)
                stack_st.append(0)
            elif tag == TAG_PROJ:
                assert isinstance(n, CProj)
                stack_n.append(n)
                stack_d.append(d)
                stack_st.append(1)
                stack_n.append(n.struct_code)
                stack_d.append(d)
                stack_st.append(0)
            elif tag == TAG_FULL_CTOR:
                assert isinstance(n, CFullCtor)
                stack_n.append(n)
                stack_d.append(d)
                stack_st.append(1)
                for f in n.field_codes:
                    stack_n.append(f)
                    stack_d.append(d)
                    stack_st.append(0)
            else:
                memo[n] = n
        else:
            if tag == TAG_LAM:
                assert isinstance(n, CLam)
                nb = memos[d + 1][n.body]
                memo[n] = n if nb is n.body else CLam(nb)
            elif tag == TAG_APP:
                assert isinstance(n, CApp)
                nfn = memo[n.fn]
                changed = nfn is not n.fn
                old_args = n.args
                m = len(old_args)
                new_args = [None] * m
                i = 0
                while i < m:
                    na = memo[old_args[i]]
                    if na is not old_args[i]:
                        changed = True
                    new_args[i] = na
                    i += 1
                memo[n] = CApp(nfn, new_args) if changed else n
            elif tag == TAG_LET:
                assert isinstance(n, CLet)
                nv = memo[n.val_code]
                nb = memos[d + 1][n.body]
                memo[n] = (
                    n if (nv is n.val_code and nb is n.body) else CLet(nv, nb)
                )
            elif tag == TAG_PROJ:
                assert isinstance(n, CProj)
                ns = memo[n.struct_code]
                memo[n] = (
                    n if ns is n.struct_code
                    else CProj(ns, n.struct_id, n.field_idx)
                )
            elif tag == TAG_FULL_CTOR:
                assert isinstance(n, CFullCtor)
                old_fc = n.field_codes
                m = len(old_fc)
                new_fc = [None] * m
                changed = False
                i = 0
                while i < m:
                    nf = memo[old_fc[i]]
                    if nf is not old_fc[i]:
                        changed = True
                    new_fc[i] = nf
                    i += 1
                memo[n] = (
                    CFullCtor(n.ctor_node, new_fc) if changed else n
                )
            else:
                memo[n] = n
    return memos[0][root]


def _mk_lam(body):
    """Construct `CLam(body)`, floating non-trivial `CLet` bindings that do
    not depend on `BVar(0)` outside the lambda (full laziness)."""
    floated = None
    cur = body
    while isinstance(cur, CLet) and cur.uses_val:
        vc = cur.val_code
        vtag = vc.tag
        if ((vtag == TAG_APP or vtag == TAG_LET or vtag == TAG_PROJ)
                and (vc._bvar_mask & (1 | _BVAR_OVERFLOW_BIT)) == 0):
            if floated is None:
                floated = []
            floated.append(_rewrite_bvars(vc, False))
            cur = _rewrite_bvars(cur.body, True)
        else:
            break
    res = CLam(cur)
    if floated is not None:
        i = len(floated) - 1
        while i >= 0:
            res = CLet(floated[i], res)
            i -= 1
    return res


def _compile_full_ctor(fn_node, cargs, fields_closed):
    nf = fn_node.num_fields
    if nf == 0:
        return CVal(fn_node.zero_field_val)
    np = fn_node.num_params
    pmask = fn_node.prop_field_mask
    field_codes = [None] * nf
    for i in range(nf):
        if i < 61 and (pmask & (1 << i)) != 0:
            field_codes[i] = _C_ATOM
        else:
            field_codes[i] = cargs[np + i]
    if fields_closed:
        if fn_node.tag_kind == CTOR_NAT_SUCC and nf == 1:
            fc0 = field_codes[0]
            if isinstance(fc0, CVal):
                v0 = fc0.val
                if isinstance(v0, VSmallNat) and v0.n < (1 << (LONG_BIT - 4)):
                    return CVal(mk_const_small_nat(v0.n + 1))
        slots = [None] * nf
        for i in range(nf):
            an = field_codes[i]
            if isinstance(an, CVal):
                slots[i] = an.val
            elif isinstance(an, CThunk):
                slots[i] = an.thunk
            elif isinstance(an, CDef):
                slots[i] = an.self_thunk
            elif isinstance(an, CLam):
                cv = an.closed_val
                slots[i] = cv if cv is not None else VClosure(an, None)
            else:
                slots[i] = Thunk(an, None)
        if nf == 1:
            return CVal(VCtor1(fn_node, slots[0]))
        if nf == 2:
            return CVal(VCtor2(fn_node, slots[0], slots[1]))
        return CVal(VCtorN(fn_node, slots))
    return CFullCtor(fn_node, field_codes)


def _wrap_closed(node, is_closed):
    if is_closed:
        return CThunk(Thunk(node, None))
    return node


class CodeCache(object):
    """Persistent immutable `CodeNode` compiler attached to an `Environment`."""

    _attrs_ = [
        'declarations', 'dag', 'prop_masks', '_consts', '_induct_ids', '_ctor_ids', '_str_vals',
        'v_true', 'v_false',
        '_ch_stack_h', '_ch_stack_st', '_ch_rev_args', '_ch_memo',
        '_rec_compiling_depth', '_rec_inserted',
    ]
    _immutable_fields_ = ['declarations', 'dag', 'prop_masks', 'v_true?', 'v_false?']

    def __init__(self, declarations, dag=None, prop_masks=None):
        self.declarations = declarations
        self.dag = dag
        self.prop_masks = prop_masks
        self._consts = r_dict(_const_eq, _const_hash)
        self._induct_ids = {}
        self._ctor_ids = {}
        self._str_vals = {}
        self.v_true = None
        self.v_false = None
        self._ch_stack_h = []
        self._ch_stack_st = []
        self._ch_rev_args = []
        self._ch_memo = {}
        self._rec_compiling_depth = 0
        self._rec_inserted = []

    def litstr_val(self, lit):
        val = self._str_vals.get(lit.val, None)
        if val is None:
            val = VLitStr(lit)
            self._str_vals[lit.val] = val
        return val

    def refresh_bools(self):
        if self.v_true is None:
            node = self.const_node(BOOL_TRUE)
            if isinstance(node, CCtor) and node.singleton_val is not None:
                self.v_true = node.singleton_val
        if self.v_false is None:
            node = self.const_node(BOOL_FALSE)
            if isinstance(node, CCtor) and node.singleton_val is not None:
                self.v_false = node.singleton_val

    def _intern_id(self, table, name):
        idx = table.get(name, -1)
        if idx >= 0:
            return idx
        idx = len(table)
        table[name] = idx
        return idx

    def _ctor_prop_field_mask(self, decl, kind, const):
        """Bitmask of `Prop`-typed fields on a constructor of a non-`Prop`
        inductive (erased to `_V_ATOM` so unforced proof thunks inside `Type`
        values like `Decidable`/`Fin`/`Subtype` cannot pin environments)."""
        nf = kind.num_fields
        if nf <= 0:
            return 0
        ind_decl = find_decl(self.declarations, kind.induct)
        if (ind_decl is None
                or not isinstance(ind_decl.kind, Inductive)
                or len(ind_decl.levels) != len(const.levels)):
            return 0
        m, rlvl = _pm_decl_ret_sort(ind_decl, self.dag)
        if m < 0 or rlvl is None:
            return 0
        ind_lvl = (
            rlvl.subst_levels_lists(ind_decl.levels, const.levels)
            if ind_decl.levels else rlvl
        )
        if not ind_lvl.is_not_zero():
            return 0
        dm = decl._prop_mask
        if dm == 0:
            if self.prop_masks is None:
                return 0
            dm = init_prop_mask(
                decl, self.declarations, self.dag, self.prop_masks,
            )
        pmask = 0
        if dm > 0:
            pmask = dm
        elif dm <= -2:
            if self.prop_masks is None:
                return 0
            pmask = self.prop_masks.get((-dm) - 2).eval(
                decl.levels, const.levels,
            )
        if pmask == 0:
            return 0
        np = kind.num_params
        fmask = 0
        fi = 0
        while fi < nf and fi < 61:
            arg_pos = np + fi
            if arg_pos < 62 and (pmask & (1 << arg_pos)) != 0:
                fmask |= (1 << fi)
            fi += 1
        return fmask

    @jit.dont_look_inside
    def const_node(self, const):
        const = _canonical_const(const)
        node = self._consts.get(const, None)
        if node is not None:
            return node
        name = const.name
        decl = find_decl(self.declarations, name)
        if decl is None:
            # Don't cache absent declarations: streaming parse may declare them later.
            return _C_OPAQUE
        if decl.is_unsafe() or len(decl.levels) != len(const.levels):
            raise _EvalBail()
        kind = decl.kind
        if isinstance(kind, Quotient):
            if kind.kind == Quotient.KIND_LIFT and name.syntactic_eq(_QUOT_LIFT_NAME):
                if len(const.levels) != 2:
                    raise _EvalBail()
                self._consts[const] = _C_QUOT_LIFT
                return _C_QUOT_LIFT
            if kind.kind == Quotient.KIND_CTOR and name.syntactic_eq(_QUOT_MK_NAME):
                if len(const.levels) != 1:
                    raise _EvalBail()
                node = CCtor(
                    cidx=0,
                    ctor_id=self._intern_id(self._ctor_ids, name),
                    induct_id=self._intern_id(self._induct_ids, name),
                    num_params=2,
                    num_fields=1,
                    tag_kind=CTOR_QUOT_MK,
                )
                self._consts[const] = node
                return node
            self._consts[const] = _C_OPAQUE
            return _C_OPAQUE
        if isinstance(kind, Constructor):
            tag_kind = CTOR_NORMAL
            if kind.num_params == 0 and not decl.levels:
                if kind.num_fields == 0:
                    if name.syntactic_eq(BOOL_TRUE.name):
                        tag_kind = CTOR_BOOL_TRUE
                    elif name.syntactic_eq(BOOL_FALSE.name):
                        tag_kind = CTOR_BOOL_FALSE
                    elif name.syntactic_eq(NAT_ZERO.name):
                        tag_kind = CTOR_NAT_ZERO
                elif kind.num_fields == 1 and name.syntactic_eq(_NAT_SUCC_NAME):
                    tag_kind = CTOR_NAT_SUCC
            prop_field_mask = (
                self._ctor_prop_field_mask(decl, kind, const)
                if tag_kind == CTOR_NORMAL else 0
            )
            node = CCtor(
                cidx=kind.cidx,
                ctor_id=self._intern_id(self._ctor_ids, name),
                induct_id=self._intern_id(self._induct_ids, kind.induct),
                num_params=kind.num_params,
                num_fields=kind.num_fields,
                tag_kind=tag_kind,
                prop_field_mask=prop_field_mask,
            )
            self._consts[const] = node
            return node
        if isinstance(kind, Recursor):
            level_subst = None
            if decl.levels:
                level_subst = {}
                for i in range(len(decl.levels)):
                    level_subst[decl.levels[i]] = const.levels[i]
            nrules = len(kind.rules)
            rules_rhs = [None] * nrules
            rules_nfields = [0] * nrules
            rules_ctor_ids = [0] * nrules
            rules_is_rec = [False] * nrules
            ind_id = self._intern_id(self._induct_ids, kind.all[0]) if kind.all else -1
            is_simple = len(kind.all) == 1
            for i in range(nrules):
                r = kind.rules[i]
                cdecl = find_decl(self.declarations, r.ctor_name)
                if cdecl is None:
                    is_simple = False
                else:
                    ckind = cdecl.kind
                    if not isinstance(ckind, Constructor):
                        is_simple = False
                    elif (ckind.cidx != i
                            or self._intern_id(self._induct_ids, ckind.induct) != ind_id):
                        is_simple = False
                rules_ctor_ids[i] = self._intern_id(self._ctor_ids, r.ctor_name)
                rules_nfields[i] = r.num_fields
            keep = kind.num_params + kind.num_motives + kind.num_minors
            is_nat_rec = (
                name.syntactic_eq(_NAT_REC_NAME)
                and keep == 3
                and kind.num_indices == 0
                and len(decl.levels) == 1
                and nrules == 2
                and kind.rules[0].ctor_name.syntactic_eq(NAT_ZERO.name)
                and kind.rules[0].num_fields == 0
                and kind.rules[1].ctor_name.syntactic_eq(_NAT_SUCC_NAME)
                and kind.rules[1].num_fields == 1
            )
            node = CRec(
                name_str=name.str(),
                induct_id=ind_id,
                skip=keep + kind.num_indices,
                keep=keep,
                is_nat_rec=is_nat_rec,
                is_simple_cidx=is_simple,
                rules_rhs=rules_rhs,
                rules_nfields=rules_nfields,
                rules_ctor_ids=rules_ctor_ids,
                rules_is_rec=rules_is_rec,
            )
            # Register before compiling rule RHSs because recursive recursors
            # (Nat.rec, List.rec, ...) reference themselves inside their rules.
            # Track all recursors inserted during this top-level compile so an
            # abort rolls back any mutually-referencing half-built nodes too.
            is_root = self._rec_compiling_depth == 0
            self._rec_compiling_depth += 1
            self._consts[const] = node
            self._rec_inserted.append(const)
            try:
                for i in range(nrules):
                    r = kind.rules[i]
                    r_rhs = r.rhs
                    if r_rhs is None:
                        if self.dag is None or r.rhs_id < 0:
                            raise _EvalBail()
                        r_rhs = self.dag.materialize(r.rhs_id)
                    rhs_node = self.compile_expr(r_rhs, level_subst)
                    rules_rhs[i] = rhs_node
                    rules_is_rec[i] = _code_has_rec(rhs_node)
            except:
                self._rec_compiling_depth -= 1
                if is_root:
                    for key in self._rec_inserted:
                        if key in self._consts:
                            del self._consts[key]
                    del self._rec_inserted[:]
                raise
            self._rec_compiling_depth -= 1
            if is_root:
                del self._rec_inserted[:]
            return node
        if isinstance(kind, Definition):
            if kind.has_delta_reduce_target():
                op_id = nat_op_id(name) if not decl.levels else OP_NONE
                node = CDef(const, decl, op_id)
                self._consts[const] = node
                return node
        self._consts[const] = _C_OPAQUE
        return _C_OPAQUE

    def _compile_leaf(self, e, level_subst):
        cls = e.__class__
        if cls is BVar:
            assert isinstance(e, BVar)
            return _mk_bvar(e.id)
        if cls is LitNat:
            assert isinstance(e, LitNat)
            return CVal(mk_const_nat_from_bigint(e.val))
        if cls is LitStr:
            assert isinstance(e, LitStr)
            return CVal(self.litstr_val(e))
        if cls is Const:
            assert isinstance(e, Const)
            c = _subst_const_levels(e, level_subst)
            node = self.const_node(c)
            if isinstance(node, CCtor) and node.singleton_val is not None:
                return CVal(node.singleton_val)
            return node
        return _C_ATOM

    @jit.dont_look_inside
    def ensure_def_body(self, def_node):
        if def_node.is_compiled:
            return def_node.body
        decl = def_node.decl
        const = def_node.const
        kind = decl.kind
        assert isinstance(kind, Definition)
        target = kind.get_delta_reduce_target(self.dag)
        assert target is not None
        level_subst = None
        if decl.levels:
            if len(decl.levels) != len(const.levels):
                raise _EvalBail()
            level_subst = {}
            for i in range(len(decl.levels)):
                level_subst[decl.levels[i]] = const.levels[i]
        body = self.compile_expr(target, level_subst)
        def_node.body = body
        def_node.is_compiled = True
        return body

    @jit.dont_look_inside
    def compile_expr(self, expr, level_subst):
        """Iteratively compile an `Expr` DAG into immutable `CodeNode`s."""
        memo = expr_id_dict()
        return self._compile_expr_iter(expr, level_subst, memo)

    def _compile_expr_iter(self, root, level_subst, memo):
        # Explicit post-order stack so deep literal Lists / nested apps
        # never blow the C stack.
        # Frames: (expr, state): state 0 = visit, state 1 = finish
        stack_expr = [root]
        stack_state = [0]
        while stack_expr:
            e = stack_expr.pop()
            st = stack_state.pop()
            if e in memo:
                continue
            if st == 0:
                if isinstance(e, App):
                    # Flatten the entire spine iteratively.
                    cur = e
                    rev_args = []
                    while isinstance(cur, App):
                        rev_args.append(cur.arg)
                        cur = cur.fn
                    stack_expr.append(e)
                    stack_state.append(1)
                    if cur not in memo:
                        stack_expr.append(cur)
                        stack_state.append(0)
                    for a in rev_args:
                        if a not in memo:
                            stack_expr.append(a)
                            stack_state.append(0)
                elif isinstance(e, Lambda):
                    stack_expr.append(e)
                    stack_state.append(1)
                    if e.body not in memo:
                        stack_expr.append(e.body)
                        stack_state.append(0)
                elif isinstance(e, Let):
                    stack_expr.append(e)
                    stack_state.append(1)
                    if e.value not in memo:
                        stack_expr.append(e.value)
                        stack_state.append(0)
                    if e.body not in memo:
                        stack_expr.append(e.body)
                        stack_state.append(0)
                elif isinstance(e, Proj):
                    stack_expr.append(e)
                    stack_state.append(1)
                    if e.struct_expr not in memo:
                        stack_expr.append(e.struct_expr)
                        stack_state.append(0)
                else:
                    memo[e] = self._compile_leaf(e, level_subst)
            else:
                if isinstance(e, App):
                    cur = e
                    rev_args = []
                    while isinstance(cur, App):
                        rev_args.append(cur.arg)
                        cur = cur.fn
                    fn_node = memo[cur]
                    n = len(rev_args)
                    cargs = [None] * n
                    for i in range(n):
                        cargs[i] = memo[rev_args[n - 1 - i]]
                    if isinstance(fn_node, CCtor) and n == fn_node.total_arity:
                        fields_closed = True
                        np = fn_node.num_params
                        pmask = fn_node.prop_field_mask
                        for i in range(np, n):
                            fi = i - np
                            if fi < 61 and (pmask & (1 << fi)) != 0:
                                continue
                            ae = rev_args[n - 1 - i]
                            if ae.loose_bvar_range() != 0 or ae.has_fvar():
                                fields_closed = False
                                break
                        memo[e] = _compile_full_ctor(
                            fn_node, cargs, fields_closed,
                        )
                    else:
                        node = CApp(fn_node, cargs)
                        memo[e] = _wrap_closed(
                            node, e.loose_bvar_range() == 0 and not e.has_fvar(),
                        )
                elif isinstance(e, Lambda):
                    memo[e] = _mk_lam(memo[e.body])
                elif isinstance(e, Let):
                    node = CLet(memo[e.value], memo[e.body])
                    memo[e] = _wrap_closed(
                        node, e.loose_bvar_range() == 0 and not e.has_fvar(),
                    )
                elif isinstance(e, Proj):
                    if e.field_index < 0:
                        raise _EvalBail()
                    sid = self._intern_id(self._induct_ids, e.struct_name)
                    node = CProj(memo[e.struct_expr], sid, e.field_index)
                    memo[e] = _wrap_closed(
                        node, e.loose_bvar_range() == 0 and not e.has_fvar(),
                    )
        return memo[root]

    @jit.dont_look_inside
    def compile_expr_id(self, arena, root_id):
        """Iteratively compile an `ExprArena` `ExprId` DAG into `CodeNode`s."""
        memo = self._ch_memo
        stack_h = self._ch_stack_h
        stack_st = self._ch_stack_st
        rev_args = self._ch_rev_args
        stack_h.append(root_id)
        stack_st.append(0)
        try:
            while stack_h:
                h = stack_h.pop()
                st = stack_st.pop()
                if h in memo:
                    continue
                if st == 0:
                    if is_leaf(h):
                        memo[h] = self._compile_leaf(arena.leaf(h), None)
                        continue
                    kind = arena.kind(h)
                    if kind == KIND_APP:
                        cur = h
                        del rev_args[:]
                        while arena.kind(cur) == KIND_APP:
                            rev_args.append(arena.field_b(cur))
                            cur = arena.field_a(cur)
                        stack_h.append(h)
                        stack_st.append(1)
                        if cur not in memo:
                            stack_h.append(cur)
                            stack_st.append(0)
                        for a in rev_args:
                            if a not in memo:
                                stack_h.append(a)
                                stack_st.append(0)
                    elif kind == KIND_LAMBDA:
                        body = arena.field_b(h)
                        stack_h.append(h)
                        stack_st.append(1)
                        if body not in memo:
                            stack_h.append(body)
                            stack_st.append(0)
                    elif kind == KIND_LET:
                        pair = arena.field_b(h)
                        val_h = arena.field_a(pair)
                        body_h = arena.field_b(pair)
                        stack_h.append(h)
                        stack_st.append(1)
                        if val_h not in memo:
                            stack_h.append(val_h)
                            stack_st.append(0)
                        if body_h not in memo:
                            stack_h.append(body_h)
                            stack_st.append(0)
                    elif kind == KIND_PROJ:
                        s_h = arena.field_a(h)
                        stack_h.append(h)
                        stack_st.append(1)
                        if s_h not in memo:
                            stack_h.append(s_h)
                            stack_st.append(0)
                    else:
                        memo[h] = _C_ATOM
                else:
                    kind = arena.kind(h)
                    closed = (
                        h != root_id
                        and arena.loose_bvar_range(h) == 0
                        and not arena.has_fvar(h)
                    )
                    if kind == KIND_APP:
                        cur = h
                        del rev_args[:]
                        while arena.kind(cur) == KIND_APP:
                            rev_args.append(arena.field_b(cur))
                            cur = arena.field_a(cur)
                        fn_node = memo[cur]
                        n = len(rev_args)
                        cargs = [None] * n
                        for i in range(n):
                            cargs[i] = memo[rev_args[n - 1 - i]]
                        if isinstance(fn_node, CCtor) and n == fn_node.total_arity:
                            fields_closed = True
                            np = fn_node.num_params
                            pmask = fn_node.prop_field_mask
                            for i in range(np, n):
                                fi = i - np
                                if fi < 61 and (pmask & (1 << fi)) != 0:
                                    continue
                                ah = rev_args[n - 1 - i]
                                if (arena.loose_bvar_range(ah) != 0
                                        or arena.has_fvar(ah)):
                                    fields_closed = False
                                    break
                            memo[h] = _compile_full_ctor(
                                fn_node, cargs, fields_closed,
                            )
                        else:
                            memo[h] = _wrap_closed(CApp(fn_node, cargs), closed)
                    elif kind == KIND_LAMBDA:
                        memo[h] = _mk_lam(memo[arena.field_b(h)])
                    elif kind == KIND_LET:
                        pair = arena.field_b(h)
                        node = CLet(
                            memo[arena.field_a(pair)], memo[arena.field_b(pair)],
                        )
                        memo[h] = _wrap_closed(node, closed)
                    elif kind == KIND_PROJ:
                        fidx = arena.proj_index(h)
                        if fidx < 0:
                            raise _EvalBail()
                        sid = self._intern_id(self._induct_ids, arena.name_of(h))
                        node = CProj(memo[arena.field_a(h)], sid, fidx)
                        memo[h] = _wrap_closed(node, closed)
            return memo[root_id]
        finally:
            if len(memo) > 2048:
                self._ch_memo = {}
            else:
                memo.clear()
            del stack_h[:]
            del stack_st[:]
            del rev_args[:]
