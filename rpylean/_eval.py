"""
A call-by-need abstract machine (Krivine / CEK) over persistent immutable
code nodes, designed for RPython's meta-tracing JIT.

Every Lean expression evaluated here is compiled once into an immutable
`CodeNode` graph (persistent across declarations in an `Environment`).
The JIT's green variables are `(rec_edge, code)` — the Lean expression's own
program counter — so hot recursive Lean definitions (`Nat.rec`, `List.rec`,
`brecOn`, `match_1`, `decide +kernel` evaluators) are traced with AST
dispatch, delta lookups, and recursor rule dispatch constant-folded away,
and transient closures / argument nodes / continuations virtualized.

`can_enter_jit` fires only on true recursive recursor back-edges (`Nat.rec`
on `n > 0` and recursive `CRec` rules, landed on the caller's minor premise),
and ordinary declarations never enter this machine unless they compare a
closed compound term against a `Bool` or `Nat` scalar, so non-looping type
checking pays negligible JIT bookkeeping overhead.
"""

import sys

from rpython.rlib import jit
from rpython.rlib.objectmodel import always_inline, r_dict
from rpython.rlib.rarithmetic import LONG_BIT, ovfcheck
from rpython.rlib.rbigint import rbigint

from rpylean._lookup import find_decl
from rpylean.objects import (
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
    Lambda,
    Let,
    LitNat,
    LitStr,
    Proj,
    Quotient,
    Recursor,
    _BOOL_FALSE,
    _BOOL_TRUE,
    _CANON_BIT,
    _NAT_REC_NAME,
    _NAT_SUCC_NAME,
    _mk_litnat,
    nat_op_bigint,
    nat_op_id,
    syntactic_eq,
)


def _expr_is(a, b):
    return a is b


def _expr_id_hash(a):
    return a.hash()


# ---- Bail signal ---------------------------------------------------------

class _EvalBail(Exception):
    """Raised when evaluation encounters a stuck neutral, K-like recursor on
    a non-constructor, or unsupported construct; the caller falls back to
    `Machine`'s general reduction/def_eq."""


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
_BIG_ZERO = rbigint.fromint(0)
_BIG_ONE = rbigint.fromint(1)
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
        'total_arity', 'tag_kind', 'zero_field_val', 'singleton_val',
    ]
    _immutable_fields_ = [
        'cidx', 'ctor_id', 'induct_id', 'num_params', 'num_fields',
        'total_arity', 'tag_kind', 'zero_field_val', 'singleton_val',
    ]

    def __init__(self, cidx, ctor_id, induct_id, num_params, num_fields,
                 tag_kind):
        self.tag = TAG_CTOR
        self._bvar_mask = 0
        self.cidx = cidx
        self.ctor_id = ctor_id
        self.induct_id = induct_id
        self.num_params = num_params
        self.num_fields = num_fields
        self.total_arity = num_params + num_fields
        self.tag_kind = tag_kind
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


def _canonical_const(const):
    if (const._packed & _CANON_BIT) != 0:
        return const
    levels = const.levels
    changed = False
    normalized = []
    for level in levels:
        n = level.normalize()
        if n is not level:
            changed = True
        normalized.append(n)
    if not changed:
        return const
    return const.name.const(normalized)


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


def _compile_full_ctor(fn_node, cargs, fields_closed):
    nf = fn_node.num_fields
    if nf == 0:
        return CVal(fn_node.zero_field_val)
    np = fn_node.num_params
    field_codes = [None] * nf
    for i in range(nf):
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
        'declarations', '_consts', '_induct_ids', '_ctor_ids', '_str_vals',
        'v_true', 'v_false',
        '_ch_stack_h', '_ch_stack_st', '_ch_rev_args', '_ch_memo',
        '_rec_compiling_depth', '_rec_inserted',
    ]
    _immutable_fields_ = ['declarations', 'v_true?', 'v_false?']

    def __init__(self, declarations):
        self.declarations = declarations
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

    def _refresh_bools(self):
        if self.v_true is None:
            node = self.const_node(_BOOL_TRUE)
            if isinstance(node, CCtor) and node.singleton_val is not None:
                self.v_true = node.singleton_val
        if self.v_false is None:
            node = self.const_node(_BOOL_FALSE)
            if isinstance(node, CCtor) and node.singleton_val is not None:
                self.v_false = node.singleton_val

    def _intern_id(self, table, name):
        idx = table.get(name, -1)
        if idx >= 0:
            return idx
        idx = len(table)
        table[name] = idx
        return idx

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
        if len(decl.levels) != len(const.levels):
            raise _EvalBail()
        kind = decl.kind
        if isinstance(kind, Quotient):
            if kind.kind == Quotient.KIND_LIFT and name.syntactic_eq(App._QUOT_LIFT):
                if len(const.levels) != 2:
                    raise _EvalBail()
                self._consts[const] = _C_QUOT_LIFT
                return _C_QUOT_LIFT
            if kind.kind == Quotient.KIND_CTOR and name.syntactic_eq(App._QUOT_MK):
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
                    if name.syntactic_eq(_BOOL_TRUE.name):
                        tag_kind = CTOR_BOOL_TRUE
                    elif name.syntactic_eq(_BOOL_FALSE.name):
                        tag_kind = CTOR_BOOL_FALSE
                    elif name.syntactic_eq(NAT_ZERO.name):
                        tag_kind = CTOR_NAT_ZERO
                elif kind.num_fields == 1 and name.syntactic_eq(_NAT_SUCC_NAME):
                    tag_kind = CTOR_NAT_SUCC
            node = CCtor(
                cidx=kind.cidx,
                ctor_id=self._intern_id(self._ctor_ids, name),
                induct_id=self._intern_id(self._induct_ids, kind.induct),
                num_params=kind.num_params,
                num_fields=kind.num_fields,
                tag_kind=tag_kind,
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
                    rhs_node = self.compile_expr(r.rhs, level_subst)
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
            target = kind.get_delta_reduce_target()
            if target is not None:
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
        target = kind.get_delta_reduce_target()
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
        memo = r_dict(_expr_is, _expr_id_hash)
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
                cls = e.__class__
                if cls is App:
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
                elif cls is Lambda:
                    assert isinstance(e, Lambda)
                    stack_expr.append(e)
                    stack_state.append(1)
                    if e.body not in memo:
                        stack_expr.append(e.body)
                        stack_state.append(0)
                elif cls is Let:
                    assert isinstance(e, Let)
                    stack_expr.append(e)
                    stack_state.append(1)
                    if e.value not in memo:
                        stack_expr.append(e.value)
                        stack_state.append(0)
                    if e.body not in memo:
                        stack_expr.append(e.body)
                        stack_state.append(0)
                elif cls is Proj:
                    assert isinstance(e, Proj)
                    stack_expr.append(e)
                    stack_state.append(1)
                    if e.struct_expr not in memo:
                        stack_expr.append(e.struct_expr)
                        stack_state.append(0)
                else:
                    memo[e] = self._compile_leaf(e, level_subst)
            else:
                cls = e.__class__
                if cls is App:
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
                        for i in range(np, n):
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
                elif cls is Lambda:
                    assert isinstance(e, Lambda)
                    memo[e] = CLam(memo[e.body])
                elif cls is Let:
                    assert isinstance(e, Let)
                    node = CLet(memo[e.value], memo[e.body])
                    memo[e] = _wrap_closed(
                        node, e.loose_bvar_range() == 0 and not e.has_fvar(),
                    )
                elif cls is Proj:
                    assert isinstance(e, Proj)
                    if e.field_index < 0:
                        raise _EvalBail()
                    sid = self._intern_id(self._induct_ids, e.struct_name)
                    node = CProj(memo[e.struct_expr], sid, e.field_index)
                    memo[e] = _wrap_closed(
                        node, e.loose_bvar_range() == 0 and not e.has_fvar(),
                    )
        return memo[root]

    @jit.dont_look_inside
    def compile_handle(self, store, root_h):
        """Iteratively compile a `TermStore` handle DAG into `CodeNode`s."""
        from rpylean._machine._ll import (
            KIND_APP, KIND_LAMBDA, KIND_LET, KIND_PROJ, is_leaf,
        )
        memo = self._ch_memo
        stack_h = self._ch_stack_h
        stack_st = self._ch_stack_st
        rev_args = self._ch_rev_args
        stack_h.append(root_h)
        stack_st.append(0)
        try:
            while stack_h:
                h = stack_h.pop()
                st = stack_st.pop()
                if h in memo:
                    continue
                if st == 0:
                    if is_leaf(h):
                        memo[h] = self._compile_leaf(store.leaf(h), None)
                        continue
                    kind = store.kind(h)
                    if kind == KIND_APP:
                        cur = h
                        del rev_args[:]
                        while store.kind(cur) == KIND_APP:
                            rev_args.append(store.field_b(cur))
                            cur = store.field_a(cur)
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
                        body = store.field_b(h)
                        stack_h.append(h)
                        stack_st.append(1)
                        if body not in memo:
                            stack_h.append(body)
                            stack_st.append(0)
                    elif kind == KIND_LET:
                        pair = store.field_b(h)
                        val_h = store.field_a(pair)
                        body_h = store.field_b(pair)
                        stack_h.append(h)
                        stack_st.append(1)
                        if val_h not in memo:
                            stack_h.append(val_h)
                            stack_st.append(0)
                        if body_h not in memo:
                            stack_h.append(body_h)
                            stack_st.append(0)
                    elif kind == KIND_PROJ:
                        s_h = store.field_a(h)
                        stack_h.append(h)
                        stack_st.append(1)
                        if s_h not in memo:
                            stack_h.append(s_h)
                            stack_st.append(0)
                    else:
                        memo[h] = _C_ATOM
                else:
                    kind = store.kind(h)
                    closed = (
                        h != root_h
                        and store.loose_bvar_range(h) == 0
                        and not store.has_fvar(h)
                    )
                    if kind == KIND_APP:
                        cur = h
                        del rev_args[:]
                        while store.kind(cur) == KIND_APP:
                            rev_args.append(store.field_b(cur))
                            cur = store.field_a(cur)
                        fn_node = memo[cur]
                        n = len(rev_args)
                        cargs = [None] * n
                        for i in range(n):
                            cargs[i] = memo[rev_args[n - 1 - i]]
                        if isinstance(fn_node, CCtor) and n == fn_node.total_arity:
                            fields_closed = True
                            np = fn_node.num_params
                            for i in range(np, n):
                                ah = rev_args[n - 1 - i]
                                if (store.loose_bvar_range(ah) != 0
                                        or store.has_fvar(ah)):
                                    fields_closed = False
                                    break
                            memo[h] = _compile_full_ctor(
                                fn_node, cargs, fields_closed,
                            )
                        else:
                            memo[h] = _wrap_closed(CApp(fn_node, cargs), closed)
                    elif kind == KIND_LAMBDA:
                        memo[h] = CLam(memo[store.field_b(h)])
                    elif kind == KIND_LET:
                        pair = store.field_b(h)
                        node = CLet(
                            memo[store.field_a(pair)], memo[store.field_b(pair)],
                        )
                        memo[h] = _wrap_closed(node, closed)
                    elif kind == KIND_PROJ:
                        fidx = store.proj_index(h)
                        if fidx < 0:
                            raise _EvalBail()
                        sid = self._intern_id(self._induct_ids, store.name_of(h))
                        node = CProj(memo[store.field_a(h)], sid, fidx)
                        memo[h] = _wrap_closed(node, closed)
            return memo[root_h]
        finally:
            if len(memo) > 2048:
                self._ch_memo = {}
            else:
                memo.clear()
            del stack_h[:]
            del stack_st[:]
            del rev_args[:]


# ---- The meta-traced call-by-need abstract machine -----------------------

def _printable_location(rec_edge, code):
    tag = code.tag
    if tag == TAG_DEF:
        assert isinstance(code, CDef)
        return "def:%s" % code.name_str
    if tag == TAG_REC:
        assert isinstance(code, CRec)
        return "rec:%s" % code.name_str
    if tag == TAG_LAM:
        return "lam"
    if tag == TAG_APP:
        return "app"
    if tag == TAG_BVAR:
        return "bvar"
    if tag == TAG_PROJ:
        return "proj"
    if tag == TAG_LET:
        return "let"
    if tag == TAG_CTOR:
        return "ctor"
    if tag == TAG_FULL_CTOR:
        return "full_ctor"
    if tag == TAG_NAT_OP:
        return "nat_op"
    if tag == TAG_THUNK:
        return "thunk"
    return "eval:%d" % tag


_JIT_MIN_CALL_STEPS = 3000

eval_jitdriver = jit.JitDriver(
    greens=['rec_edge', 'code'],
    reds=['steps', 'env', 'args', 'cont', 'cache', 'tc'],
    name='lean_eval',
    get_printable_location=_printable_location,
)


def configure_jit_defaults():
    """Tune RPython JIT parameters for Lean kernel evaluation workloads.

    Combined with per-CodeNode hot promotion (`_JIT_MIN_CALL_STEPS`), only
    loops proven hot inside a single long evaluation call enter the JIT.
    Disabling `function_threshold` avoids compiling cold entry bridges, while
    moderate loop/bridge thresholds give fast warmup on proven-hot loops.
    Users can still override any parameter via `--jit ...`.
    """
    jit.set_param(eval_jitdriver, 'threshold', 1500)
    jit.set_param(eval_jitdriver, 'function_threshold', -1)
    jit.set_param(eval_jitdriver, 'trace_eagerness', 1000)


@jit.dont_look_inside
def _check_limits(tc):
    if tc.has_limits:
        tc.tick_wall_time()


@jit.dont_look_inside
def _expand_litstr(val, cache, tc):
    exp = val.expanded
    if exp is not None:
        return exp
    code = cache.compile_expr(val.lit.build_str_expr(), None)
    exp = eval_whnf(code, cache, tc)
    val.expanded = exp
    return exp


def _arg_to_slot(arg_code, env):
    tag = arg_code.tag
    if tag == TAG_VAL:
        assert isinstance(arg_code, CVal)
        return arg_code.val
    if tag == TAG_BVAR:
        assert isinstance(arg_code, CBVar)
        return lookup_env(env, arg_code.idx)
    if tag == TAG_THUNK:
        assert isinstance(arg_code, CThunk)
        th = arg_code.thunk
        cached = th.val
        if cached is not None:
            return cached
        return th
    if tag == TAG_DEF:
        assert isinstance(arg_code, CDef)
        th = arg_code.self_thunk
        cached = th.val
        if cached is not None:
            return cached
        return th
    if tag == TAG_LAM:
        assert isinstance(arg_code, CLam)
        cv = arg_code.closed_val
        if cv is not None:
            return cv
        return VClosure(arg_code, env)
    if tag == TAG_CTOR:
        assert isinstance(arg_code, CCtor)
        if arg_code.singleton_val is not None:
            return arg_code.singleton_val
    return Thunk(arg_code, env)


@jit.unroll_safe
def _push_spine(cargs, env, args):
    i = len(cargs) - 1
    while i >= 0:
        args = ArgNode(_arg_to_slot(cargs[i], env), args)
        i -= 1
    return args


@jit.unroll_safe
def _push_spine_from(cargs, start, env, args):
    i = len(cargs) - 1
    while i >= start:
        args = ArgNode(_arg_to_slot(cargs[i], env), args)
        i -= 1
    return args


@jit.unroll_safe
def _eval_prefix(cargs, skip, env):
    prefix = [None] * skip
    i = 0
    while i < skip:
        prefix[i] = _arg_to_slot(cargs[i], env)
        i += 1
    return prefix


_UNUSED_SLOT = _V_ATOM


@always_inline
def _bind_unused(base, body):
    if base is not None or body._bvar_mask != 0:
        return extend_env(base, _UNUSED_SLOT)
    return None


@always_inline
def _bind_lam_slot(lam, env, slot):
    base = None if lam.closed_val is not None else env
    if lam.uses_arg:
        return extend_env(base, slot)
    return _bind_unused(base, lam.body)


@jit.unroll_safe
def _apply_cargs_to_lam(cur, cargs, call_env, target_env, args):
    """Bind leading `CLam` parameters directly from `cargs` without allocating
    throwaway `ArgNode`s (and skipping `_arg_to_slot` for unused binders);
    push any remaining trailing arguments onto `args`."""
    n = len(cargs)
    i = 0
    while i < n and cur.tag == TAG_LAM:
        assert isinstance(cur, CLam)
        base = None if cur.closed_val is not None else target_env
        if cur.uses_arg:
            target_env = extend_env(base, _arg_to_slot(cargs[i], call_env))
        else:
            target_env = _bind_unused(base, cur.body)
        cur = cur.body
        i += 1
    if i < n:
        args = _push_spine_from(cargs, i, call_env, args)
    return cur, target_env, args


@jit.unroll_safe
def _bind_rec_rule(rhs, prefix, keep, val, nfields, trailing):
    """Bind a recursor rule's leading `CLam`s directly from `prefix[0..keep)`
    and `val`'s constructor fields without allocating intermediate `ArgNode`s."""
    new_env = None
    i = 0
    while i < keep and rhs.tag == TAG_LAM:
        assert isinstance(rhs, CLam)
        new_env = _bind_lam_slot(rhs, new_env, prefix[i])
        rhs = rhs.body
        i += 1
    if i < keep:
        new_args = trailing
        if isinstance(val, VCtor1):
            new_args = ArgNode(val.f0, new_args)
        elif isinstance(val, VCtor2):
            new_args = ArgNode(val.f0, ArgNode(val.f1, new_args))
        elif isinstance(val, VCtorN):
            new_args = _push_ctor_fields(val.fields, nfields, new_args)
        j = keep - 1
        while j >= i:
            new_args = ArgNode(prefix[j], new_args)
            j -= 1
        return rhs, new_env, new_args
    if isinstance(val, VCtor0):
        return rhs, new_env, trailing
    if isinstance(val, VCtor1):
        if rhs.tag == TAG_LAM:
            assert isinstance(rhs, CLam)
            new_env = _bind_lam_slot(rhs, new_env, val.f0)
            return rhs.body, new_env, trailing
        return rhs, new_env, ArgNode(val.f0, trailing)
    if isinstance(val, VCtor2):
        if rhs.tag == TAG_LAM:
            assert isinstance(rhs, CLam)
            new_env = _bind_lam_slot(rhs, new_env, val.f0)
            rhs = rhs.body
            if rhs.tag == TAG_LAM:
                assert isinstance(rhs, CLam)
                new_env = _bind_lam_slot(rhs, new_env, val.f1)
                return rhs.body, new_env, trailing
            return rhs, new_env, ArgNode(val.f1, trailing)
        return rhs, new_env, ArgNode(val.f0, ArgNode(val.f1, trailing))
    assert isinstance(val, VCtorN)
    fields = val.fields
    fi = 0
    while fi < nfields and rhs.tag == TAG_LAM:
        assert isinstance(rhs, CLam)
        new_env = _bind_lam_slot(rhs, new_env, fields[fi])
        rhs = rhs.body
        fi += 1
    new_args = trailing
    if fi < nfields:
        j = nfields - 1
        while j >= fi:
            new_args = ArgNode(fields[j], new_args)
            j -= 1
    return rhs, new_env, new_args


@jit.unroll_safe
def _eval_ctor_fields(fc, env):
    nf = len(fc)
    out = [None] * nf
    i = 0
    while i < nf:
        out[i] = _arg_to_slot(fc[i], env)
        i += 1
    return out


@jit.unroll_safe
def _pop_prefix(args, skip):
    prefix = [None] * skip
    i = 0
    while i < skip:
        if args is None:
            raise _EvalBail()
        prefix[i] = args.slot
        args = args.tail
        i += 1
    return prefix, args


@jit.unroll_safe
def _pop_prefix_keep(args, skip, keep):
    prefix = [None] * keep
    i = 0
    while i < keep:
        if args is None:
            raise _EvalBail()
        prefix[i] = args.slot
        args = args.tail
        i += 1
    while i < skip:
        if args is None:
            raise _EvalBail()
        args = args.tail
        i += 1
    return prefix, args


@jit.unroll_safe
def _push_ctor_fields(fields, count, args):
    i = count - 1
    while i >= 0:
        args = ArgNode(fields[i], args)
        i -= 1
    return args


@jit.unroll_safe
def _pop_ctor_args(args, arity):
    n = 0
    cur = args
    while n < arity and cur is not None:
        n += 1
        cur = cur.tail
    collected = [None] * n
    i = 0
    while i < n:
        collected[i] = args.slot
        args = args.tail
        i += 1
    return collected, args


@jit.unroll_safe
def _mk_vctor_from_all_args(ctor_node, all_args):
    nf = ctor_node.num_fields
    if nf == 0:
        return ctor_node.zero_field_val
    np = ctor_node.num_params
    if nf == 1:
        return VCtor1(ctor_node, all_args[np])
    if nf == 2:
        return VCtor2(ctor_node, all_args[np], all_args[np + 1])
    fields = [None] * nf
    i = 0
    while i < nf:
        fields[i] = all_args[np + i]
        i += 1
    return VCtorN(ctor_node, fields)


def _collect_partial_ctor(existing, args):
    extra = 0
    cur = args
    while cur is not None:
        extra += 1
        cur = cur.tail
    n_exist = len(existing)
    out = [None] * (n_exist + extra)
    i = 0
    while i < n_exist:
        out[i] = existing[i]
        i += 1
    while args is not None:
        out[i] = args.slot
        args = args.tail
        i += 1
    return out


def eval_whnf(root_code, cache, tc):
    """Evaluate closed `root_code` to WHNF `Val`, or raise `_EvalBail`."""
    code = root_code
    rec_edge = False
    env = None
    args = None
    cont = None
    steps = 0

    while True:
        eval_jitdriver.jit_merge_point(
            code=code, rec_edge=rec_edge,
            steps=steps, env=env, args=args, cont=cont,
            cache=cache, tc=tc,
        )

        is_backedge = False
        slot = None
        tag = code.tag

        if tag == TAG_APP:
            assert isinstance(code, CApp)
            fn = code.fn
            cargs = code.args
            fn_tag = fn.tag
            if fn_tag == TAG_DEF:
                assert isinstance(fn, CDef)
                op_id = fn.nat_op
                if op_id != OP_NONE and len(cargs) == 2:
                    rec_edge = False
                    arg1 = _arg_to_slot(cargs[0], env)
                    arg2 = _arg_to_slot(cargs[1], env)
                    cont = KNatOp1(op_id, arg2, args, cont)
                    args = None
                    env = None
                    slot = arg1
                elif fn.is_compiled and not rec_edge:
                    if not jit.we_are_jitted() and tc.has_limits:
                        steps += 1
                        if (steps & 16383) == 0:
                            _check_limits(tc)
                    body = fn.body
                    if body.tag == TAG_LAM:
                        code, env, args = _apply_cargs_to_lam(
                            body, cargs, env, None, args,
                        )
                    else:
                        args = _push_spine(cargs, env, args)
                        code = body
                        env = None
                    continue
                else:
                    args = _push_spine(cargs, env, args)
                    code = fn
                    continue
            elif fn_tag == TAG_LAM:
                assert isinstance(fn, CLam)
                code, env, args = _apply_cargs_to_lam(
                    fn, cargs, env, env, args,
                )
                continue
            elif fn_tag == TAG_BVAR and not rec_edge:
                assert isinstance(fn, CBVar)
                fslot = lookup_env(env, fn.idx)
                if isinstance(fslot, VClosure):
                    lam = jit.promote(fslot.lam_node)
                    code, env, args = _apply_cargs_to_lam(
                        lam, cargs, env, fslot.env, args,
                    )
                    continue
                args = _push_spine(cargs, env, args)
                rec_edge = False
                env = None
                slot = fslot
            elif fn_tag == TAG_REC:
                assert isinstance(fn, CRec)
                skip = fn.skip
                if len(cargs) > skip:
                    rec_edge = False
                    prefix = _eval_prefix(cargs, fn.keep, env)
                    major = _arg_to_slot(cargs[skip], env)
                    if len(cargs) > skip + 1:
                        args = _push_spine_from(cargs, skip + 1, env, args)
                    cont = KRecMajor(fn, prefix, args, cont)
                    args = None
                    env = None
                    slot = major
                else:
                    args = _push_spine(cargs, env, args)
                    code = fn
                    continue
            else:
                args = _push_spine(cargs, env, args)
                code = fn
                continue

        elif tag == TAG_LAM:
            assert isinstance(code, CLam)
            if args is not None:
                env = _bind_lam_slot(code, env, args.slot)
                args = args.tail
                code = code.body
                continue
            rec_edge = False
            cv = code.closed_val
            if cv is not None:
                slot = cv
            else:
                slot = VClosure(code, env)
            env = None

        elif tag == TAG_BVAR:
            assert isinstance(code, CBVar)
            slot = lookup_env(env, code.idx)
            env = None

        elif tag == TAG_THUNK:
            assert isinstance(code, CThunk)
            slot = code.thunk
            env = None

        elif tag == TAG_VAL:
            assert isinstance(code, CVal)
            rec_edge = False
            slot = code.val
            env = None

        elif tag == TAG_FULL_CTOR:
            assert isinstance(code, CFullCtor)
            if args is not None:
                raise _EvalBail()
            rec_edge = False
            fc = code.field_codes
            nf = len(fc)
            if nf == 1:
                slot = VCtor1(code.ctor_node, _arg_to_slot(fc[0], env))
            elif nf == 2:
                slot = VCtor2(
                    code.ctor_node,
                    _arg_to_slot(fc[0], env),
                    _arg_to_slot(fc[1], env),
                )
            else:
                slot = VCtorN(code.ctor_node, _eval_ctor_fields(fc, env))
            env = None

        elif tag == TAG_DEF:
            assert isinstance(code, CDef)
            op_id = code.nat_op
            if op_id != OP_NONE and args is not None and args.tail is not None:
                rec_edge = False
                arg1 = args.slot
                arg2 = args.tail.slot
                rest = args.tail.tail
                cont = KNatOp1(op_id, arg2, rest, cont)
                args = None
                env = None
                slot = arg1
            else:
                if code.is_compiled:
                    body = code.body
                else:
                    body = cache.ensure_def_body(code)
                code = body
                env = None
                if rec_edge:
                    rec_edge = False
                    is_backedge = True
                else:
                    if not jit.we_are_jitted() and tc.has_limits:
                        steps += 1
                        if (steps & 16383) == 0:
                            _check_limits(tc)
                    continue

        elif tag == TAG_NAT_OP:
            assert isinstance(code, CNatOp)
            if env is None or env.prev is None:
                raise _EvalBail()
            rec_edge = False
            arg2 = env.slot
            arg1 = env.prev.slot
            cont = KNatOp1(code.op_id, arg2, args, cont)
            args = None
            env = None
            slot = arg1

        elif tag == TAG_REC:
            assert isinstance(code, CRec)
            rec_edge = False
            prefix, rem = _pop_prefix_keep(args, code.skip, code.keep)
            if rem is None:
                raise _EvalBail()
            major = rem.slot
            trailing = rem.tail
            cont = KRecMajor(code, prefix, trailing, cont)
            args = None
            env = None
            slot = major

        elif tag == TAG_CTOR:
            assert isinstance(code, CCtor)
            rec_edge = False
            if code.singleton_val is not None:
                slot = code.singleton_val
                env = None
            else:
                collected, rem = _pop_ctor_args(args, code.total_arity)
                if rem is not None:
                    raise _EvalBail()
                if len(collected) == code.total_arity:
                    slot = _mk_vctor_from_all_args(code, collected)
                else:
                    slot = VPartialCtor(code, collected)
                args = None
                env = None

        elif tag == TAG_LET:
            assert isinstance(code, CLet)
            if code.uses_val:
                val_slot = _arg_to_slot(code.val_code, env)
                env = extend_env(env, val_slot)
            else:
                env = _bind_unused(env, code.body)
            code = code.body
            continue

        elif tag == TAG_PROJ:
            assert isinstance(code, CProj)
            cont = KProj(code.struct_id, code.field_idx, args, cont)
            args = None
            code = code.struct_code
            continue

        elif tag == TAG_QUOT_LIFT:
            rec_edge = False
            prefix, rem = _pop_prefix(args, 6)
            fn_slot = prefix[3]
            major = prefix[5]
            cont = KQuotLift(fn_slot, rem, cont)
            args = None
            env = None
            slot = major

        else:
            # TAG_OPAQUE or unknown
            raise _EvalBail()

        # ---- Inner force / apply loop: resolve `slot` -> WHNF `val` ----
        if not is_backedge:
            assert slot is not None
            while True:
                if isinstance(slot, Val):
                    val = slot
                else:
                    assert isinstance(slot, Thunk)
                    cached = slot.val
                    if cached is not None:
                        val = cached
                    elif isinstance(slot, RecNatThunk):
                        cont = KUpdate(slot, args, cont)
                        args = ArgNode(
                            slot.motive,
                            ArgNode(
                                slot.zero_case,
                                ArgNode(
                                    slot.succ_case,
                                    ArgNode(slot.pred_slot, None),
                                ),
                            ),
                        )
                        code = jit.promote(slot.code)
                        env = None
                        rec_edge = False
                        break
                    else:
                        cont = KUpdate(slot, args, cont)
                        args = None
                        code = jit.promote(slot.code)
                        env = slot.env
                        if rec_edge:
                            rec_edge = False
                            is_backedge = True
                        break

                if args is not None:
                    if isinstance(val, VClosure):
                        if not jit.we_are_jitted() and tc.has_limits:
                            steps += 1
                            if (steps & 16383) == 0:
                                _check_limits(tc)
                        lam = jit.promote(val.lam_node)
                        env = _bind_lam_slot(lam, val.env, args.slot)
                        args = args.tail
                        code = lam.body
                        if rec_edge:
                            rec_edge = False
                            is_backedge = True
                        break
                    if isinstance(val, VPartialCtor):
                        ctor_node = jit.promote(val.ctor_node)
                        new_args = _collect_partial_ctor(val.collected, args)
                        if len(new_args) > ctor_node.total_arity:
                            raise _EvalBail()
                        if len(new_args) == ctor_node.total_arity:
                            val = _mk_vctor_from_all_args(ctor_node, new_args)
                        else:
                            val = VPartialCtor(ctor_node, new_args)
                        args = None
                        rec_edge = False
                    else:
                        raise _EvalBail()

                if cont is None:
                    return val

                if isinstance(cont, KUpdate):
                    cont.thunk.val = val
                    args = cont.args
                    cont = cont.next
                    slot = val
                    continue

                if isinstance(cont, KRecMajor):
                    rec_node = jit.promote(cont.rec_node)
                    prefix = cont.prefix
                    trailing = cont.args
                    next_cont = cont.next

                    if isinstance(val, VLitStr):
                        exp = val.expanded
                        if exp is None:
                            exp = _expand_litstr(val, cache, tc)
                        val = exp

                    if rec_node.is_nat_rec:
                        if isinstance(val, VSmallNat):
                            n = val.n
                            if n == 0:
                                cont = next_cont
                                args = trailing
                                rec_edge = False
                                slot = prefix[1]
                                continue
                            pred = mk_small_nat(n - 1)
                        elif isinstance(val, VBigNat):
                            if val.big.eq(_BIG_ZERO):
                                cont = next_cont
                                args = trailing
                                rec_edge = False
                                slot = prefix[1]
                                continue
                            pred = mk_nat_from_bigint(val.big.sub(_BIG_ONE))
                        elif isinstance(val, VCtor1):
                            cnode = jit.promote(val.ctor_node)
                            if cnode.tag_kind == CTOR_NAT_SUCC:
                                pred = val.f0
                            else:
                                raise _EvalBail()
                        else:
                            raise _EvalBail()

                        target = prefix[2]
                        cont = next_cont
                        if isinstance(target, VClosure):
                            lam = jit.promote(target.lam_node)
                            env = _bind_lam_slot(lam, target.env, pred)
                            body = lam.body
                            if body.tag == TAG_LAM:
                                assert isinstance(body, CLam)
                                base2 = None if body.closed_val is not None else env
                                if body.uses_arg:
                                    ih = RecNatThunk(
                                        rec_node, prefix[0], prefix[1], target, pred,
                                    )
                                    env = extend_env(base2, ih)
                                else:
                                    env = _bind_unused(base2, body.body)
                                code = body.body
                                args = trailing
                            else:
                                ih = RecNatThunk(
                                    rec_node, prefix[0], prefix[1], target, pred,
                                )
                                code = body
                                args = ArgNode(ih, trailing)
                            rec_edge = False
                            is_backedge = True
                            break
                        ih = RecNatThunk(
                            rec_node, prefix[0], prefix[1], target, pred,
                        )
                        args = ArgNode(pred, ArgNode(ih, trailing))
                        rec_edge = True
                        slot = target
                        continue

                    if isinstance(val, VCtor):
                        cnode = jit.promote(val.ctor_node)
                        ridx = rec_node.rule_index(cnode)
                        if ridx < 0:
                            raise _EvalBail()
                        rhs = rec_node.rules_rhs[ridx]
                        nfields = rec_node.rules_nfields[ridx]
                        if isinstance(val, VCtor0):
                            if nfields != 0:
                                raise _EvalBail()
                        elif isinstance(val, VCtor1):
                            if nfields != 1:
                                raise _EvalBail()
                        elif isinstance(val, VCtor2):
                            if nfields != 2:
                                raise _EvalBail()
                        elif isinstance(val, VCtorN):
                            if nfields != len(val.fields):
                                raise _EvalBail()
                        else:
                            raise _EvalBail()
                        code, env, args = _bind_rec_rule(
                            rhs, prefix, rec_node.keep, val, nfields, trailing,
                        )
                        cont = next_cont
                        rec_edge = rec_node.rules_is_rec[ridx]
                        break

                    raise _EvalBail()

                if isinstance(cont, KProj):
                    fidx = jit.promote(cont.field_idx)
                    sid = jit.promote(cont.struct_id)
                    if isinstance(val, VLitStr):
                        exp = val.expanded
                        if exp is None:
                            exp = _expand_litstr(val, cache, tc)
                        val = exp
                    if not isinstance(val, VCtor):
                        raise _EvalBail()
                    cnode = jit.promote(val.ctor_node)
                    if cnode.tag_kind == CTOR_QUOT_MK or cnode.induct_id != sid:
                        raise _EvalBail()
                    if isinstance(val, VCtor1):
                        if fidx != 0:
                            raise _EvalBail()
                        slot = val.f0
                    elif isinstance(val, VCtor2):
                        if fidx == 0:
                            slot = val.f0
                        elif fidx == 1:
                            slot = val.f1
                        else:
                            raise _EvalBail()
                    elif isinstance(val, VCtorN):
                        if fidx < 0 or fidx >= len(val.fields):
                            raise _EvalBail()
                        slot = val.fields[fidx]
                    else:
                        raise _EvalBail()
                    args = cont.args
                    cont = cont.next
                    continue

                if isinstance(cont, KNatOp1):
                    if isinstance(val, VCtor1):
                        cnode = jit.promote(val.ctor_node)
                        if cnode.tag_kind == CTOR_NAT_SUCC:
                            slot = val.f0
                            cont = KNatSucc(1, cont)
                            continue
                        raise _EvalBail()
                    if not (isinstance(val, VSmallNat) or isinstance(val, VBigNat)):
                        raise _EvalBail()
                    slot = cont.arg2
                    cont = KNatOp2(cont.op_id, val, cont.args, cont.next)
                    continue

                if isinstance(cont, KNatOp2):
                    if isinstance(val, VCtor1):
                        cnode = jit.promote(val.ctor_node)
                        if cnode.tag_kind == CTOR_NAT_SUCC:
                            slot = val.f0
                            cont = KNatSucc(1, cont)
                            continue
                        raise _EvalBail()
                    if not (isinstance(val, VSmallNat) or isinstance(val, VBigNat)):
                        raise _EvalBail()
                    op_id = jit.promote(cont.op_id)
                    val = _eval_nat_op(op_id, cont.v1, val, cache)
                    args = cont.args
                    cont = cont.next
                    slot = val
                    continue

                if isinstance(cont, KNatSucc):
                    if isinstance(val, VCtor1):
                        cnode = jit.promote(val.ctor_node)
                        if cnode.tag_kind == CTOR_NAT_SUCC:
                            slot = val.f0
                            cont = KNatSucc(cont.succs + 1, cont.next)
                            continue
                        raise _EvalBail()
                    if isinstance(val, VSmallNat):
                        val = _add_small_int(val.n, cont.succs)
                        cont = cont.next
                        slot = val
                        continue
                    if isinstance(val, VBigNat):
                        val = VBigNat(val.big.add(rbigint.fromint(cont.succs)))
                        cont = cont.next
                        slot = val
                        continue
                    raise _EvalBail()

                if isinstance(cont, KQuotLift):
                    if isinstance(val, VCtor1):
                        cnode = jit.promote(val.ctor_node)
                        if cnode.tag_kind == CTOR_QUOT_MK:
                            slot = cont.fn_slot
                            args = ArgNode(val.f0, cont.args)
                            cont = cont.next
                            continue
                    raise _EvalBail()

                raise _EvalBail()

        if is_backedge:
            steps += 1
            if (steps & 16383) == 0:
                _check_limits(tc)
            if not code.jit_hot:
                if steps < _JIT_MIN_CALL_STEPS:
                    continue
                code.jit_hot = True
            eval_jitdriver.can_enter_jit(
                code=code, rec_edge=rec_edge,
                steps=steps, env=env, args=args, cont=cont,
                cache=cache, tc=tc,
            )


# ---- Entry point from Machine --------------------------------------------

def _force_nat_succs(val, cache, tc):
    """Peel a chain of `Nat.succ` constructor wrappers into a Nat scalar."""
    succs = 0
    cur = val
    while isinstance(cur, VCtor1) and cur.ctor_node.tag_kind == CTOR_NAT_SUCC:
        succs += 1
        slot = cur.f0
        if isinstance(slot, Val):
            cur = slot
        else:
            assert isinstance(slot, Thunk)
            cached = slot.val
            if cached is not None:
                cur = cached
            else:
                cur = eval_whnf(CThunk(slot), cache, tc)
    if isinstance(cur, VSmallNat):
        return _add_small_int(cur.n, succs)
    if isinstance(cur, VBigNat):
        return VBigNat(cur.big.add(rbigint.fromint(succs)))
    return None


def eval_closed_scalar(machine, h):
    """
    Evaluate a closed term handle ``h`` to a Bool or Nat scalar handle in
    ``machine.store``, or return 0 if evaluation bails or yields a non-scalar.
    """
    env = machine.tc.env
    cache = env._code_cache
    if cache is None:
        cache = CodeCache(env.declarations)
        env._code_cache = cache
    cache._refresh_bools()
    try:
        root = cache.compile_handle(machine.store, h)
        val = eval_whnf(root, cache, machine.tc)
        if isinstance(val, VCtor1) and val.ctor_node.tag_kind == CTOR_NAT_SUCC:
            val = _force_nat_succs(val, cache, machine.tc)
            if val is None:
                return 0
    except _EvalBail:
        return 0
    if isinstance(val, VSmallNat):
        return machine.store.leaf_for(_mk_litnat(rbigint.fromint(val.n)))
    if isinstance(val, VBigNat):
        return machine.store.leaf_for(_mk_litnat(val.big))
    if isinstance(val, VCtor):
        tk = val.ctor_node.tag_kind
        if tk == CTOR_BOOL_TRUE:
            return machine.h_true
        if tk == CTOR_BOOL_FALSE:
            return machine.h_false
    return 0
