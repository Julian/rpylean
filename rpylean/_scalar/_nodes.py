"""
Persistent immutable CodeNode representation, runtime values, environments,
continuations, and native Nat arithmetic helpers for `rpylean._scalar._vm`.
"""

import sys

from rpython.rlib import jit
from rpython.rlib.objectmodel import always_inline
from rpython.rlib.rarithmetic import LONG_BIT, ovfcheck
from rpython.rlib.rbigint import rbigint

from rpylean._objects._exprs import _BIG_ZERO, _mk_litnat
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
    nat_op_bigint,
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
TAG_INDUCT = 14
TAG_BREC_ON = 15


# ---- Runtime slots (Values and Thunks) -----------------------------------

class Slot(object):
    """Either an already-evaluated WHNF `Val` or a call-by-need `Thunk`."""

    _attrs_ = []


class Val(Slot):
    """A value in weak head normal form."""

    _attrs_ = []

    def to_arena_handle(self, checker):
        return 0


class VSmallNat(Val):
    """A non-negative Nat fitting in a signed machine word."""

    _attrs_ = ['n']
    _immutable_fields_ = ['n']

    def __init__(self, n):
        self.n = n

    def to_arena_handle(self, checker):
        return checker.arena.leaf_for(_mk_litnat(rbigint.fromint(self.n)))


_MAX_SMALL_NAT = rbigint.fromint((1 << (LONG_BIT - 3)) - 1)
_SMALL_NATS = [VSmallNat(i) for i in range(256)]
_NAT_ZERO_VAL = _SMALL_NATS[0]


def mk_small_nat(n):
    if not jit.we_are_jitted() and 0 <= n < 256:
        return _SMALL_NATS[n]
    return VSmallNat(n)


class VBigNat(Val):
    """A Nat too large for a signed machine word."""

    _attrs_ = ['big']
    _immutable_fields_ = ['big']

    def __init__(self, big):
        self.big = big

    def to_arena_handle(self, checker):
        return checker.arena.leaf_for(_mk_litnat(self.big))


def mk_nat_from_bigint(big):
    if big.le(_MAX_SMALL_NAT) and big.ge(_BIG_ZERO):
        return mk_small_nat(big.toint())
    return VBigNat(big)


class VCtor(Val):
    """A saturated constructor application storing only its `num_fields` fields."""

    _attrs_ = ['ctor_node']
    _immutable_fields_ = ['ctor_node']

    def __init__(self, ctor_node):
        self.ctor_node = ctor_node

    def to_arena_handle(self, checker):
        tk = self.ctor_node.tag_kind
        if tk == CTOR_BOOL_TRUE:
            return checker.h_true
        if tk == CTOR_BOOL_FALSE:
            return checker.h_false
        return 0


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


class _ClosureMemoState(object):
    """Base for `VFinClosure.memo`: `None` (uncalled; 1-shot & tail-recursive
    closures stay zero-allocation and TCO-safe), `_VCLOSURE_SEEN` (called once;
    2nd call probes via cold `_probe_fin_memo_*`), `_VCLOSURE_SEEN2` (2nd call
    saw an unforced thunk; one retry before giving up), `_VCLOSURE_NOMEMO`
    (reused non-`Fin` or large-`Fin` closure; bypasses probing), or
    `VClosureMemo` (reused `Fin`-indexed closure with a 16-slot cache table)."""

    _attrs_ = []


_VCLOSURE_SEEN = _ClosureMemoState()
_VCLOSURE_SEEN2 = _ClosureMemoState()
_VCLOSURE_NOMEMO = _ClosureMemoState()


class VClosureMemo(_ClosureMemoState):
    """Lazy 16-slot memo table attached to a reused `Fin`-indexed `VFinClosure`."""

    _attrs_ = ['ctor_node', 'vals']
    _immutable_fields_ = ['ctor_node', 'vals']

    def __init__(self, ctor_node, vals):
        self.ctor_node = ctor_node
        self.vals = vals


class VClosure(Val):
    """An unapplied lambda closed over its environment."""

    _attrs_ = ['lam_node', 'env']
    _immutable_fields_ = ['lam_node', 'env']

    def __init__(self, lam_node, env):
        self.lam_node = lam_node
        self.env = env


class VFinClosure(VClosure):
    """Open `VClosure` whose `CLam` has `memo_fin = True`; carries a lazy
    memo state (`None`, `_VCLOSURE_SEEN*`, `_VCLOSURE_NOMEMO`, or `VClosureMemo`)
    so plain `VClosure`s stay 2 fields and emit zero memo ops in JIT traces."""

    _attrs_ = ['memo']

    def __init__(self, lam_node, env):
        self.lam_node = lam_node
        self.env = env
        self.memo = None


class VAtom(Val):
    """An inert non-reducible value (erased Prop field, open ForAll, etc.)."""

    _attrs_ = []


_V_ATOM = VAtom()


class VClosedAtom(Val):
    """Unique identity token for a closed `Sort` or `ForAll` node. Two
    `VClosedAtom`s are equal iff pointer-identical (`a is b`), which holds
    only when both originated from the same closed syntactic node."""

    _attrs_ = []


class VInduct0(Val):
    """An unapplied rigid `Inductive` type constructor (singleton per `CInduct`)."""

    _attrs_ = ['ind_node']
    _immutable_fields_ = ['ind_node']

    def __init__(self, ind_node):
        self.ind_node = ind_node


class VInductN(Val):
    """An applied rigid `Inductive` type constructor `I a_0 ... a_{k-1}`."""

    _attrs_ = ['ind_node', 'ind_args']
    _immutable_fields_ = ['ind_node', 'ind_args[*]']

    def __init__(self, ind_node, ind_args):
        self.ind_node = ind_node
        self.ind_args = ind_args


class VPartialApp(Val):
    """An under-applied `CCtor`, `CRec`, or `CQuotLift` waiting for more arguments."""

    _attrs_ = ['code', 'collected']
    _immutable_fields_ = ['code', 'collected[*]']

    def __init__(self, code, collected):
        self.code = code
        self.collected = collected


class VLitByteArray(Val):
    """A byte-array literal, lazily expanded to its field 0 (`ByteArray.data`)
    `Array.mk UInt8 [...]` constructor value on projection."""

    _attrs_ = ['lit', 'expanded']
    _immutable_fields_ = ['lit']

    def __init__(self, lit):
        self.lit = lit
        self.expanded = None


class VLitStr(Val):
    """A string literal whose field 0 (`String.toByteArray`) projects in O(1)
    to its interned `VLitByteArray`."""

    _attrs_ = ['lit', 'ba_val']
    _immutable_fields_ = ['lit', 'ba_val']

    def __init__(self, lit, ba_val):
        self.lit = lit
        self.ba_val = ba_val


class VBrecBelow(Val):
    """Virtualized `below` pair for a verified linear `T.brecOn` step.

    `KProj(pprod_id, 0)` dispatches `brec_node` directly on `fn_val` and
    `major_slot` without materializing `PProd.mk`, `Thunk`, `KUpdate`, or
    `RecThunk`."""

    _attrs_ = ['brec_node', 'fn_val', 'fn_ho', 'major_slot']
    _immutable_fields_ = ['brec_node', 'fn_val', 'fn_ho', 'major_slot']

    def __init__(self, brec_node, fn_val, fn_ho, major_slot):
        self.brec_node = brec_node
        self.fn_val = fn_val
        self.fn_ho = fn_ho
        self.major_slot = major_slot


class Thunk(Slot):
    """A call-by-need suspension, updated in place when first forced."""

    _attrs_ = ['val', 'code', 'env']
    _immutable_fields_ = ['code']

    def __init__(self, code, env):
        self.val = None
        self.code = code
        self.env = env


class RecThunk(Thunk):
    """Suspended canonical recursor call `rec prefix... major_slot`."""

    _attrs_ = ['prefix', 'major_slot']
    _immutable_fields_ = ['prefix[*]', 'major_slot']

    def __init__(self, rec_node, prefix, major_slot):
        self.val = None
        self.code = rec_node
        self.env = None
        self.prefix = prefix
        self.major_slot = major_slot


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


class KMemoUpdate(Cont):
    _attrs_ = ['memo', 'key', 'args']
    _immutable_fields_ = ['memo', 'key', 'args']

    def __init__(self, memo, key, args, next):
        self.memo = memo
        self.key = key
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


class KBrecMajor(Cont):
    _attrs_ = ['brec_node', 'fn_val', 'fn_ho', 'args', 'is_step']
    _immutable_fields_ = ['brec_node', 'fn_val', 'fn_ho', 'args', 'is_step']

    def __init__(self, brec_node, fn_val, fn_ho, args, next, is_step=False):
        self.brec_node = brec_node
        self.fn_val = fn_val
        self.fn_ho = fn_ho
        self.args = args
        self.is_step = is_step
        self.next = next


class KApplyStrict(Cont):
    """Apply a proven head-strict `VClosure` to an eagerly evaluated argument
    `Val`, avoiding `Thunk` + `Env` + `KUpdate` allocation."""

    _attrs_ = ['fn_val', 'args']
    _immutable_fields_ = ['fn_val', 'args']

    def __init__(self, fn_val, args, next):
        self.fn_val = fn_val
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


class KEqRecA(Cont):
    _attrs_ = ['rec_node', 'refl_slot', 'b_slot', 'major_slot', 'args', 'depth']
    _immutable_fields_ = [
        'rec_node', 'refl_slot', 'b_slot', 'major_slot', 'args', 'depth',
    ]

    def __init__(self, rec_node, refl_slot, b_slot, major_slot, args, depth, next):
        self.rec_node = rec_node
        self.refl_slot = refl_slot
        self.b_slot = b_slot
        self.major_slot = major_slot
        self.args = args
        self.depth = depth
        self.next = next


class KEqRecB(Cont):
    _attrs_ = ['rec_node', 'v1', 'refl_slot', 'major_slot', 'args', 'depth']
    _immutable_fields_ = [
        'rec_node', 'v1', 'refl_slot', 'major_slot', 'args', 'depth',
    ]

    def __init__(self, rec_node, v1, refl_slot, major_slot, args, depth, next):
        self.rec_node = rec_node
        self.v1 = v1
        self.refl_slot = refl_slot
        self.major_slot = major_slot
        self.args = args
        self.depth = depth
        self.next = next


# ---- Immutable CodeNode graph --------------------------------------------

#: Sticky bit in `CodeNode._bvar_mask` indicating a free `BVar(idx)` with
#: `idx >= 61` (conservative: treated as potentially referencing any binder).
_BVAR_OVERFLOW_BIT = 1 << 61


def _bvar_uses_zero(bm):
    return (bm & (1 | _BVAR_OVERFLOW_BIT)) != 0


def _shift_bvar_mask(bm):
    return (bm >> 1) | (bm & _BVAR_OVERFLOW_BIT)


class CodeNode(object):
    _attrs_ = ['tag', 'jit_hot', '_bvar_mask']
    _immutable_fields_ = ['tag', '_bvar_mask']
    jit_hot = False
    _bvar_mask = 0

    def as_closed_slot(self):
        return Thunk(self, None)

    def get_singleton_val(self):
        return None


class CVal(CodeNode):
    _attrs_ = ['val']
    _immutable_fields_ = ['val']

    def __init__(self, val):
        self.tag = TAG_VAL
        self._bvar_mask = 0
        self.val = val

    def as_closed_slot(self):
        return self.val


class CThunk(CodeNode):
    """A closed expression pre-wrapped in a single shared call-by-need Thunk."""

    _attrs_ = ['thunk']
    _immutable_fields_ = ['thunk']

    def __init__(self, thunk):
        self.tag = TAG_THUNK
        self._bvar_mask = 0
        self.thunk = thunk

    def as_closed_slot(self):
        return self.thunk


class CBVar(CodeNode):
    _attrs_ = ['idx']
    _immutable_fields_ = ['idx']

    def __init__(self, idx):
        self.tag = TAG_BVAR
        self.idx = idx
        self._bvar_mask = (1 << idx) if idx < 61 else _BVAR_OVERFLOW_BIT


FIN_NEVER = 0
FIN_POLY = 1
FIN_DIRECT = 2


class CLam(CodeNode):
    _attrs_ = [
        'body', 'closed_val', 'uses_arg', 'memo_eligible', 'memo_fin',
        'lam_hot', 'brec_pprod_id', 'brec_linear_extra', 'strict_mode',
    ]
    _immutable_fields_ = [
        'body', 'closed_val', 'uses_arg', 'memo_eligible', 'memo_fin?', 'lam_hot?',
    ]

    def __init__(self, body, fin_kind=FIN_NEVER):
        self.tag = TAG_LAM
        self.body = body
        self.lam_hot = False
        self.brec_pprod_id = -1
        self.brec_linear_extra = -2
        self.strict_mode = -2
        bm = body._bvar_mask
        uses = _bvar_uses_zero(bm)
        self.uses_arg = uses
        self.memo_eligible = uses and fin_kind != FIN_NEVER
        self.memo_fin = uses and fin_kind == FIN_DIRECT
        out_mask = _shift_bvar_mask(bm)
        self._bvar_mask = out_mask
        self.closed_val = VClosure(self, None) if out_mask == 0 else None

    def as_closed_slot(self):
        cv = self.closed_val
        return cv if cv is not None else VClosure(self, None)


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
        self.uses_val = _bvar_uses_zero(bm)
        self._bvar_mask = val_code._bvar_mask | _shift_bvar_mask(bm)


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

    def get_singleton_val(self):
        return self.singleton_val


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


_NAT_OP_BODIES = [None] + [CLam(CLam(CNatOp(op_id))) for op_id in range(1, 15)]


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

    def as_closed_slot(self):
        return self.self_thunk


class CRecPlan(object):
    """Immutable direct-dispatch plan for a canonical recursor rule.

    Each entry `e` in `entries` is either `>= 0` (constructor field `e`) or
    `< 0` (recursive call `RecThunk(rec_node, prefix, field[-(e + 1)])`).
    """

    _attrs_ = ['minor_idx', 'entries']
    _immutable_fields_ = ['minor_idx', 'entries[*]']

    def __init__(self, minor_idx, entries):
        self.minor_idx = minor_idx
        self.entries = entries


class CRec(CodeNode):
    _attrs_ = [
        'induct_id', 'skip', 'keep', 'is_nat_rec', 'is_eq_rec',
        'is_simple_cidx', 'rules_rhs', 'rules_nfields', 'rules_ctor_ids',
        'rules_is_rec', 'rules_plans', 'name_str',
    ]
    _immutable_fields_ = [
        'induct_id', 'skip', 'keep', 'is_nat_rec', 'is_eq_rec',
        'is_simple_cidx', 'rules_rhs[*]', 'rules_nfields[*]',
        'rules_ctor_ids[*]', 'rules_is_rec[*]', 'rules_plans[*]', 'name_str',
    ]

    def __init__(self, name_str, induct_id, skip, keep, is_nat_rec,
                 is_simple_cidx, rules_rhs, rules_nfields, rules_ctor_ids,
                 rules_is_rec, rules_plans, is_eq_rec=False):
        self.tag = TAG_REC
        self._bvar_mask = 0
        self.induct_id = induct_id
        self.skip = skip
        self.keep = keep
        self.is_nat_rec = is_nat_rec
        self.is_eq_rec = is_eq_rec
        self.is_simple_cidx = is_simple_cidx
        self.rules_rhs = rules_rhs
        self.rules_nfields = rules_nfields
        self.rules_ctor_ids = rules_ctor_ids
        self.rules_is_rec = rules_is_rec
        self.rules_plans = rules_plans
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


class CBrecOn(CodeNode):
    """Structurally verified `T.brecOn` body for linear deforestation, with
    exact fallback to `fallback_body` (`T.brecOn.go`) for course-of-values,
    non-linear, or under-applied callers."""

    _attrs_ = [
        'rec_node', 'pprod_id', 'punit_val', 'num_args',
        'rules_rec_field', 'fallback_body',
    ]
    _immutable_fields_ = [
        'rec_node', 'pprod_id', 'punit_val', 'num_args',
        'rules_rec_field[*]', 'fallback_body',
    ]

    def __init__(self, rec_node, pprod_id, punit_val, num_args,
                 rules_rec_field, fallback_body):
        self.tag = TAG_BREC_ON
        self._bvar_mask = 0
        self.rec_node = rec_node
        self.pprod_id = pprod_id
        self.punit_val = punit_val
        self.num_args = num_args
        self.rules_rec_field = rules_rec_field
        self.fallback_body = fallback_body


class CInduct(CodeNode):
    """Rigid `Inductive` type constructor constant (unique per `(name, levels)`)."""

    _attrs_ = ['name_str', 'zero_val']
    _immutable_fields_ = ['name_str', 'zero_val']

    def __init__(self, name_str):
        self.tag = TAG_INDUCT
        self._bvar_mask = 0
        self.name_str = name_str
        self.zero_val = VInduct0(self)

    def get_singleton_val(self):
        return self.zero_val

    def as_closed_slot(self):
        return self.zero_val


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


@always_inline
def _nat_bool(cond, cache):
    res = cache.v_true if cond else cache.v_false
    if res is None:
        raise _EvalBail()
    return res


@jit.dont_look_inside
def _eval_nat_op_big(op_id, v1, v2, cache):
    b1 = _to_bigint(v1)
    b2 = _to_bigint(v2)
    if op_id == OP_BEQ or op_id == OP_BLE:
        return _nat_bool(b1.eq(b2) if op_id == OP_BEQ else b1.le(b2), cache)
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
            return _nat_bool(a == b, cache)
        elif op_id == OP_BLE:
            return _nat_bool(a <= b, cache)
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
