"""
Convert Lean runtime objects (returned by `FFI.import_modules` /
`FFI.find_constant`) into rpylean's `objects` types.

Layout assumptions are validated at startup: `FFI._layout_self_test`
probes runtime-object shapes (header, ctor, string, array) and
`FFI._deep_self_test` probes loaded-env shapes (ConstantInfo,
forallE). Anything inconsistent there fails loudly; everything below
relies on those invariants holding.

# Ctor tags

    Lean.Name      0=anonymous   1=str(parent, suffix)  2=num(parent, idx)
                   See `Init.Prelude` (`inductive Name`).

    Lean.Level     0=zero        1=succ(l)              2=max(l, l)
                   3=imax(l, l)  4=param(name)          5=mvar -- unused
                   See `Lean/Level.lean`.

    Lean.Expr      0=bvar(Nat)   1=fvar      2=mvar      3=sort(level)
                   4=const(name, levels)     5=app(fn, arg)
                   6=lam(name, ty, body)     7=forallE(name, ty, body)
                   8=letE(name, ty, val, body)           9=lit(Literal)
                   10=mdata(data, expr)     11=proj(name, idx, struct)
                   See `Lean/Expr.lean` (`inductive Expr`). fvar/mvar
                   don't occur in declaration bodies and are treated
                   as walker errors.

    Lean.ConstantInfo
                   0=axiomInfo   1=defnInfo  2=thmInfo   3=opaqueInfo
                   4=quotInfo    5=inductInfo 6=ctorInfo 7=recInfo
                   See `Lean/Declaration.lean`. Each variant wraps a
                   single `*Val` at field 0.

    Lean.ReducibilityHints
                   0=opaque      1=abbrev    2=regular(_: UInt32)
                   The regular's UInt32 lives at *scalar* offset 0
                   (no `data` prefix on non-Expr ctors); see
                   `_read_hints`.

# Field positions

Every `*Val` has `toConstantVal` at field 0 — Lean's `extends` is
*not* flattened in compiled C. `ConstantVal`'s field order is
`[name, levelParams, type]`. Per-variant additional fields:

    AxiomVal       [toConstantVal] + scalar byte isUnsafe
    DefinitionVal  [toConstantVal, value, hints, all] + scalar byte safety
    TheoremVal     [toConstantVal, value, all]
    OpaqueVal      [toConstantVal, value, all] + scalar byte isUnsafe
    QuotVal        [toConstantVal] + scalar byte kind
    InductiveVal   [toConstantVal, numParams, numIndices, all, ctors,
                    numNested] + scalar bytes isRec/isUnsafe/isReflexive
    ConstructorVal [toConstantVal, induct, cidx, numParams, numFields]
                   + scalar byte isUnsafe
    RecursorVal    [toConstantVal, all, numParams, numIndices, numMotives,
                    numMinors, rules] + scalar bytes k/isUnsafe

`Lean.Expr` ctors with binder info / nondep flags interleave a
`data : Data` 64-bit hash *before* any user-level scalar fields. So
forallE/lam's scalar area is `[data:8 bytes, binderInfo:1 byte]`
and letE's is `[data:8 bytes, nondep:1 byte]`. The `data` doesn't
matter for walking but it shifts the offset to the byte we do read.

`Nat` is small-encoded as a scalar when it fits in a word; larger
Nats use `LeanMPZ`, which we decode by reading the GMP `mpz_t`
limbs directly out of the heap object — see `_read_mpz`.
"""
from __future__ import print_function

from rpython.rlib.objectmodel import specialize
from rpython.rlib.rarithmetic import intmask
from rpython.rlib.rbigint import rbigint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean.ffi import _lltypes as _lean
from rpylean._objects._dag import (
    DAG_FORALL,
    DAG_LAM,
    DAG_SHARED_BIT,
)
from rpylean._objects._decls import _freeze_level_names
from rpylean._objects._exprs import (
    _BINDER_DEFAULT,
    _BINDER_IMPLICIT,
    _BINDER_INSTANCE,
    _BINDER_STRICT_IMPLICIT,
    _mk_litnat,
    _mk_litstr,
)
from rpylean.objects import (
    HINT_ABBREV,
    HINT_OPAQUE,
    SAFETY_PARTIAL,
    SAFETY_SAFE,
    SAFETY_UNSAFE,
    Name,
    LEVEL_ZERO,
    RecRule,
    level_imax,
    level_max,
)


# Pointer-keyed hash-cons caches for the Lean `lean_object *`
# Expr/Level/Name subtrees. Lean's runtime shares Expr/Level structure
# across occurrences via pointer equality, but recursive walking builds
# a fresh rpylean object at every visit; without dedup, every downstream
# consumer's output is exponential in the source tree's sharing factor.
#
# Each `FFI` session owns a `_WalkState` instance whose cache is valid
# for as long as the underlying `lean_object` pointers are: from
# `FFI.import_modules` / `FFI.elaborate_source` through `FFI.release`.
# `FFI` resets its `_WalkState` automatically on session entry/exit and
# whenever a new environment is loaded.

def _ptr_key(o):
    return rffi.cast(lltype.Signed, o)


def _mpz_limbs_to_bigint(limbs, start, end):
    """Convert little-endian 64-bit GMP limbs ``[start, end)`` into an
    `rbigint` via divide-and-conquer (``O(n log n)`` shifts/adds)."""
    count = end - start
    if count <= 0:
        return rbigint.fromint(0)
    if count == 1:
        limb = limbs[start]
        lo = intmask(rffi.cast(rffi.UINT, limb))
        hi = intmask(rffi.cast(rffi.UINT, rffi.cast(rffi.ULONG, limb) >> 32))
        if hi == 0:
            return rbigint.fromint(lo)
        return rbigint.fromint(hi).lshift(32).add(rbigint.fromint(lo))
    mid = start + (count >> 1)
    low = _mpz_limbs_to_bigint(limbs, start, mid)
    high = _mpz_limbs_to_bigint(limbs, mid, end)
    return high.lshift((mid - start) << 6).add(low)


def read_nat_int(o):
    """Decode a small Lean.Nat into a machine int without allocating an rbigint."""
    if _lean.is_scalar(o):
        return intmask(_lean.unbox(o))
    try:
        return _read_mpz(o).toint()
    except OverflowError:
        raise _lean.FFIError("read_nat_int: Nat overflows machine int")


def read_nat(o):
    """Decode a Lean.Nat (scalar small or LeanMPZ heap) into an rbigint."""
    if _lean.is_scalar(o):
        return rbigint.fromint(intmask(_lean.unbox(o)))
    # Big nat: decode the GMP `mpz_t` payload directly. We can't go
    # through Lean's `Nat.reprFast` because it dereferences the
    # statically-allocated `Nat.reprArray`, which isn't reliably
    # set up when we call into the runtime from FFI (the access
    # SIGBUSes on macOS arm64 even with `lean_io_mark_end_initialization`
    # done).
    return _read_mpz(o)


def _read_mpz(o):
    # `mpz_object`: lean_object header (8 bytes), then `mpz` wrapping
    # `mpz_t` = `__mpz_struct[1]`:
    #   int _mp_alloc;   // 4 bytes
    #   int _mp_size;    // 4 bytes, signed: |size| = #limbs, sign = sign
    #   mp_limb_t *_mp_d;  // 8 bytes pointer; each limb is 8 bytes on
    #                         a 64-bit target
    base = rffi.cast(rffi.CCHARP, o)
    size_p = rffi.cast(rffi.INTP,
                       rffi.ptradd(base, _lean.OBJ_HDR_SIZE + 4))
    n_limbs = intmask(size_p[0])
    if n_limbs == 0:
        return rbigint.fromint(0)
    if n_limbs < 0:
        # `Nat` is non-negative; a negative mpz would be a kernel bug.
        raise _lean.FFIError("read_nat: negative LeanMPZ")
    limbs_pp = rffi.cast(rffi.CArrayPtr(rffi.ULONGP),
                         rffi.ptradd(base, _lean.OBJ_HDR_SIZE + 8))
    return _mpz_limbs_to_bigint(limbs_pp[0], 0, n_limbs)


# `List α` walkers, specialised per element type and per call location.
# Without `@specialize.call_location`, RPython unifies the return type
# across callers — which makes the resulting list's element type wider
# than each caller actually needs, breaking downstream specialization.

@specialize.call_location()
def _read_name_list(walk, o):
    out = []
    while not _lean.is_scalar(o) and _lean.ptr_tag(o) == 1:
        out.append(walk.read_name(_lean.ctor_get(o, 0)))
        o = _lean.ctor_get(o, 1)
    return out


@specialize.call_location()
def _read_level_list(walk, o):
    out = []
    while not _lean.is_scalar(o) and _lean.ptr_tag(o) == 1:
        out.append(walk.read_level(_lean.ctor_get(o, 0)))
        o = _lean.ctor_get(o, 1)
    return out


def _binder_style(scalar_byte):
    # BinderInfo: 0=default 1=implicit 2=strictImplicit 3=instImplicit.
    if scalar_byte == 1:
        return _BINDER_IMPLICIT
    if scalar_byte == 2:
        return _BINDER_STRICT_IMPLICIT
    if scalar_byte == 3:
        return _BINDER_INSTANCE
    return _BINDER_DEFAULT


def _alloc_dag_slot(dag):
    nid = dag._intern_next
    dag._intern_next = nid + 1
    return nid


def _read_hints(o):
    """Lean.ReducibilityHints -> rpylean's int-encoded hint."""
    if _lean.is_scalar(o):
        # 0=opaque, 1=abbrev are nullary ctors -> boxed scalars.
        u = _lean.unbox(o)
        if u == 0:
            return HINT_OPAQUE
        if u == 1:
            return HINT_ABBREV
        return HINT_OPAQUE
    if _lean.ptr_tag(o) != 2:
        raise _lean.FFIError("_read_hints: unexpected tag=%d" % _lean.ptr_tag(o))
    # tag 2 = regular(_ : UInt32). The UInt32 lives in the ctor's scalar
    # area at offset 0 (no obj fields, no `data` prefix on non-Expr ctors).
    return _lean.ctor_get_uint32(o, 0, 0)


#: `DefinitionSafety` by constructor tag: unsafe, safe, partial.
_SAFETY_FROM_LEAN = [SAFETY_UNSAFE, SAFETY_SAFE, SAFETY_PARTIAL]


class _WalkState(object):
    """Session-scoped pointer-keyed hash-cons state for walking Lean objects."""

    _attrs_ = ['dag', 'expr_ids', 'levels', 'names']

    def __init__(self):
        self.dag = None
        self.expr_ids = {}  # int (ptr addr) -> FlatDAG node id
        self.levels = {}    # int (ptr addr) -> Level
        self.names = {}     # int (ptr addr) -> Name

    def reset(self):
        self.dag = None
        self.expr_ids.clear()
        self.levels.clear()
        self.names.clear()

    def bind_dag(self, dag):
        if self.dag is not dag:
            self.expr_ids.clear()
            self.dag = dag

    def read_name(self, o):
        if _lean.is_scalar(o):
            return Name.ANONYMOUS
        key = _ptr_key(o)
        cached = self.names.get(key, None)
        if cached is not None:
            return cached
        result = self._read_name_uncached(o)
        self.names[key] = result
        return result

    def _read_name_uncached(self, o):
        tag = _lean.ptr_tag(o)
        if tag == 1:  # str
            parent = self.read_name(_lean.ctor_get(o, 0))
            suffix = _lean.string_cstr(_lean.ctor_get(o, 1))
            return parent.child(suffix)
        if tag == 2:  # num
            parent = self.read_name(_lean.ctor_get(o, 0))
            idx = read_nat(_lean.ctor_get(o, 1))
            return parent.num_child(idx)
        raise _lean.FFIError("read_name: unexpected tag=%d" % tag)

    def read_level(self, o):
        if _lean.is_scalar(o):
            # Level.zero is the only scalar we expect.
            return LEVEL_ZERO
        key = _ptr_key(o)
        cached = self.levels.get(key, None)
        if cached is not None:
            return cached
        result = self._read_level_uncached(o)
        self.levels[key] = result
        return result

    def _read_level_uncached(self, o):
        tag = _lean.ptr_tag(o)
        if tag == 0:
            return LEVEL_ZERO
        if tag == 1:  # succ
            return self.read_level(_lean.ctor_get(o, 0)).succ()
        if tag == 2:  # max (preserve raw shape for export fidelity)
            return level_max(
                self.read_level(_lean.ctor_get(o, 0)),
                self.read_level(_lean.ctor_get(o, 1)),
            )
        if tag == 3:  # imax (preserve raw shape for export fidelity)
            return level_imax(
                self.read_level(_lean.ctor_get(o, 0)),
                self.read_level(_lean.ctor_get(o, 1)),
            )
        if tag == 4:  # param
            return self.read_name(_lean.ctor_get(o, 0)).as_level_param()
        if tag == 5:  # mvar
            raise _lean.FFIError("read_level: unexpected Level.mvar in kernel term")
        raise _lean.FFIError("read_level: unexpected tag=%d" % tag)

    def read_expr_to_dag(self, o, dag):
        self.bind_dag(dag)
        return self._read_expr_to_dag(o, dag)

    def _read_expr_to_dag(self, o, dag):
        if _lean.is_scalar(o):
            raise _lean.FFIError("read_expr: unexpected scalar")
        key = _ptr_key(o)
        cached = self.expr_ids.get(key, -1)
        if cached >= 0:
            return cached
        nid = self._read_expr_to_dag_uncached(o, dag)
        self.expr_ids[key] = nid
        return nid

    def _read_expr_to_dag_uncached(self, o, dag):
        tag = _lean.ptr_tag(o)
        if tag == 0:  # bvar(deBruijnIndex)
            bidx = read_nat_int(_lean.ctor_get(o, 0))
            nid = _alloc_dag_slot(dag)
            dag.set_bvar(nid, bidx, DAG_SHARED_BIT)
            return nid
        if tag == 1:  # fvar
            raise _lean.FFIError("read_expr: unexpected Expr.fvar in kernel term")
        if tag == 2:  # mvar
            raise _lean.FFIError("read_expr: unexpected Expr.mvar in kernel term")
        if tag == 3:  # sort(u)
            lvl = self.read_level(_lean.ctor_get(o, 0))
            lidx = dag._intern_level(lvl)
            nid = _alloc_dag_slot(dag)
            dag.set_sort(nid, lidx, lvl.has_param, DAG_SHARED_BIT)
            return nid
        if tag == 4:  # const(name, us : List Level)
            nidx = dag._intern_name(self.read_name(_lean.ctor_get(o, 0)))
            lvls = _read_level_list(self, _lean.ctor_get(o, 1))
            nl = len(lvls)
            nid = _alloc_dag_slot(dag)
            if nl == 0:
                dag.set_const0(nid, nidx, DAG_SHARED_BIT)
            elif nl == 1:
                l0 = lvls[0]
                dag.set_const1(
                    nid, nidx, dag._intern_level(l0), l0.has_param, DAG_SHARED_BIT,
                )
            else:
                lidxs = [0] * nl
                has_lp = False
                for i in range(nl):
                    lv = lvls[i]
                    if lv.has_param:
                        has_lp = True
                    lidxs[i] = dag._intern_level(lv)
                dag.set_const_many(nid, nidx, lidxs, has_lp, DAG_SHARED_BIT)
            return nid
        if tag == 5:  # app(fn, arg)
            fn_id = self._read_expr_to_dag(_lean.ctor_get(o, 0), dag)
            arg_id = self._read_expr_to_dag(_lean.ctor_get(o, 1), dag)
            nid = _alloc_dag_slot(dag)
            dag.set_app(nid, fn_id, arg_id, DAG_SHARED_BIT)
            return nid
        if tag == 6 or tag == 7:  # lam / forallE
            bnidx = (
                dag._intern_name(self.read_name(_lean.ctor_get(o, 0)))
                if dag.binder_names else 0
            )
            tid = self._read_expr_to_dag(_lean.ctor_get(o, 1), dag)
            bid = self._read_expr_to_dag(_lean.ctor_get(o, 2), dag)
            style = _binder_style(_lean.ctor_get_byte(o, 3, 8))
            nid = _alloc_dag_slot(dag)
            dag.set_binder(
                nid, DAG_LAM if tag == 6 else DAG_FORALL,
                style, bnidx, tid, bid, DAG_SHARED_BIT,
            )
            return nid
        if tag == 8:  # letE(name, type, value, body, nondep)
            bnidx = (
                dag._intern_name(self.read_name(_lean.ctor_get(o, 0)))
                if dag.binder_names else 0
            )
            tid = self._read_expr_to_dag(_lean.ctor_get(o, 1), dag)
            vid = self._read_expr_to_dag(_lean.ctor_get(o, 2), dag)
            bid = self._read_expr_to_dag(_lean.ctor_get(o, 3), dag)
            nid = _alloc_dag_slot(dag)
            dag.set_let(nid, bnidx, tid, vid, bid, DAG_SHARED_BIT)
            return nid
        if tag == 9:  # lit(Literal)
            lit = _lean.ctor_get(o, 0)
            ltag = _lean.ptr_tag(lit)
            if ltag == 0:  # natVal
                lit_obj = _mk_litnat(read_nat(_lean.ctor_get(lit, 0)))
            elif ltag == 1:  # strVal
                lit_obj = _mk_litstr(_lean.string_cstr(_lean.ctor_get(lit, 0)))
            else:
                raise _lean.FFIError("read_expr: unexpected literal tag=%d" % ltag)
            nid = _alloc_dag_slot(dag)
            dag.set_lit(nid, lit_obj, DAG_SHARED_BIT)
            return nid
        if tag == 10:  # mdata: drop the metadata, walk the inner expr
            return self._read_expr_to_dag(_lean.ctor_get(o, 1), dag)
        if tag == 11:  # proj(typeName, idx, struct)
            snidx = dag._intern_name(self.read_name(_lean.ctor_get(o, 0)))
            idx = read_nat_int(_lean.ctor_get(o, 1))
            sid = self._read_expr_to_dag(_lean.ctor_get(o, 2), dag)
            nid = _alloc_dag_slot(dag)
            dag.set_proj(nid, snidx, idx, sid, DAG_SHARED_BIT)
            return nid
        raise _lean.FFIError("read_expr: unexpected tag=%d" % tag)

    def _read_constant_val(self, cval, dag):
        """Read a `ConstantVal`'s {name, levelParams, type_id} fields."""
        name = self.read_name(_lean.ctor_get(cval, 0))
        levels = _freeze_level_names(_read_name_list(self, _lean.ctor_get(cval, 1)))
        type_id = self._read_expr_to_dag(_lean.ctor_get(cval, 2), dag)
        return name, levels, type_id

    def read_constant_info(self, ci, dag):
        """Convert a `Lean.ConstantInfo` runtime object into a `Declaration`,
        interning expressions directly into ``dag``."""
        self.bind_dag(dag)
        tag = _lean.ptr_tag(ci)
        val = _lean.ctor_get(ci, 0)
        cval = _lean.ctor_get(val, 0)
        name, levels, type_id = self._read_constant_val(cval, dag)

        if tag == 0:  # axiomInfo
            is_unsafe = _lean.ctor_get_byte(val, 1, 0) != 0
            return name.axiom(
                type=None, levels=levels, is_unsafe=is_unsafe, type_id=type_id,
            )
        if tag == 1:  # defnInfo
            value_id = self._read_expr_to_dag(_lean.ctor_get(val, 1), dag)
            hint = _read_hints(_lean.ctor_get(val, 2))
            all_names = _read_name_list(self, _lean.ctor_get(val, 3))
            safety_byte = _lean.ctor_get_byte(val, 4, 0)
            if safety_byte < 0 or safety_byte >= len(_SAFETY_FROM_LEAN):
                raise _lean.FFIError(
                    "read_constant_info: unexpected safety byte=%d" % safety_byte
                )
            safety = _SAFETY_FROM_LEAN[safety_byte]
            return name.definition(
                type=None, value=None, hint=hint, levels=levels,
                safety=safety, all=all_names if len(all_names) > 1 else None,
                value_id=value_id, type_id=type_id,
            )
        if tag == 2:  # thmInfo — always safe.
            value_id = self._read_expr_to_dag(_lean.ctor_get(val, 1), dag)
            return name.theorem(
                type=None, value=None, levels=levels,
                value_id=value_id, type_id=type_id,
            )
        if tag == 3:  # opaqueInfo
            value_id = self._read_expr_to_dag(_lean.ctor_get(val, 1), dag)
            is_unsafe = _lean.ctor_get_byte(val, 3, 0) != 0
            return name.opaque(
                type=None, value=None, levels=levels, is_unsafe=is_unsafe,
                value_id=value_id, type_id=type_id,
            )
        if tag == 4:  # quotInfo
            kind = _lean.ctor_get_byte(val, 1, 0)
            return name.quotient(
                type=None, kind=kind, levels=levels,
                type_id=type_id,
            )
        if tag == 5:  # inductInfo
            all_names = _read_name_list(self, _lean.ctor_get(val, 3))
            ctor_names = _read_name_list(self, _lean.ctor_get(val, 4))
            num_params = read_nat_int(_lean.ctor_get(val, 1))
            num_indices = read_nat_int(_lean.ctor_get(val, 2))
            num_nested = read_nat_int(_lean.ctor_get(val, 5))
            is_rec = _lean.ctor_get_byte(val, 6, 0) != 0
            is_unsafe = _lean.ctor_get_byte(val, 6, 1) != 0
            is_reflexive = _lean.ctor_get_byte(val, 6, 2) != 0
            return name.inductive(
                type=None,
                all=all_names if all_names else None,
                num_params=num_params,
                num_indices=num_indices,
                num_nested=num_nested,
                is_recursive=is_rec,
                is_reflexive=is_reflexive,
                ctor_names=ctor_names,
                levels=levels,
                is_unsafe=is_unsafe,
                type_id=type_id,
            )
        if tag == 6:  # ctorInfo
            induct = self.read_name(_lean.ctor_get(val, 1))
            cidx = read_nat_int(_lean.ctor_get(val, 2))
            num_params = read_nat_int(_lean.ctor_get(val, 3))
            num_fields = read_nat_int(_lean.ctor_get(val, 4))
            is_unsafe = _lean.ctor_get_byte(val, 5, 0) != 0
            return name.constructor(
                type=None,
                num_params=num_params,
                num_fields=num_fields,
                cidx=cidx,
                levels=levels,
                is_unsafe=is_unsafe,
                induct=induct,
                type_id=type_id,
            )
        if tag == 7:  # recInfo
            all_names = _read_name_list(self, _lean.ctor_get(val, 1))
            num_params = read_nat_int(_lean.ctor_get(val, 2))
            num_indices = read_nat_int(_lean.ctor_get(val, 3))
            num_motives = read_nat_int(_lean.ctor_get(val, 4))
            num_minors = read_nat_int(_lean.ctor_get(val, 5))
            rules_obj = _lean.ctor_get(val, 6)
            rules = []
            while not _lean.is_scalar(rules_obj) and _lean.ptr_tag(rules_obj) == 1:
                rule = _lean.ctor_get(rules_obj, 0)
                rules.append(RecRule(
                    ctor_name=self.read_name(_lean.ctor_get(rule, 0)),
                    num_fields=read_nat_int(_lean.ctor_get(rule, 1)),
                    rhs=None,
                    rhs_id=self._read_expr_to_dag(_lean.ctor_get(rule, 2), dag),
                ))
                rules_obj = _lean.ctor_get(rules_obj, 1)
            k = _lean.ctor_get_byte(val, 7, 0) != 0
            is_unsafe = _lean.ctor_get_byte(val, 7, 1) != 0
            return name.recursor(
                type=None,
                all=all_names if all_names else None,
                rules=rules,
                k=k,
                num_params=num_params,
                num_indices=num_indices,
                num_motives=num_motives,
                num_minors=num_minors,
                levels=levels,
                is_unsafe=is_unsafe,
                type_id=type_id,
            )
        raise _lean.FFIError("read_constant_info: unexpected tag=%d" % tag)


def read_name(o, walk=None):
    """Convert a `Lean.Name` runtime object into an rpylean `Name`."""
    if walk is None:
        walk = _WalkState()
    return walk.read_name(o)


def read_constant_info(ci, dag, walk=None):
    """
    Convert a `Lean.ConstantInfo` runtime object into a `Declaration`,
    interning expressions directly into ``dag`` without allocating
    intermediate `Expr` ASTs.
    """
    if walk is None:
        walk = _WalkState()
    return walk.read_constant_info(ci, dag)


# ---- Lean environment container walkers (ConstMap / ConstTrie / PHashMap) -


def _thunk_get(thunk_get_core, thunk):
    """Force a Lean `Thunk` if needed and return its borrowed value."""
    val = _lean.thunk_get_val(thunk)
    if not val:
        val = thunk_get_core(thunk)
    return val


def is_empty_imported_consts(kenv, thunk_get_core):
    """Return True iff ``kenv.constants.map₁`` has no imported constants."""
    cmap = _lean.ctor_get(kenv, 0)
    imported = _lean.ctor_get(cmap, 0)
    tree = _lean.ctor_get(imported, 1)
    if _lean.is_scalar(tree):
        return True
    tag = _lean.ptr_tag(tree)
    if tag == 0:  # mod(modIdx, ConstTrie)
        ct = _lean.ctor_get(tree, 1)
        return (
            _lean.ptr_tag(ct) == 1
            and _lean.array_size(_lean.ctor_get(ct, 1)) == 0
        )
    if tag == 1:  # merged(key, entry?, children)
        return (
            _lean.obj_tag(_lean.ctor_get(tree, 1)) == 0
            and _lean.array_size(_lean.ctor_get(tree, 2)) == 0
        )
    if tag == 2:  # lazy(key, entry?, Thunk children)
        if _lean.obj_tag(_lean.ctor_get(tree, 1)) != 0:
            return False
        children = _thunk_get(thunk_get_core, _lean.ctor_get(tree, 2))
        return _lean.array_size(children) == 0
    return False


def _walk_const_trie(root, callback):
    """Walk a `Lean.ConstTrie ConstantInfo`, returning True if stopped early."""
    stack = [root]
    while stack:
        node = stack.pop()
        tag = _lean.ptr_tag(node)
        if tag == 0:  # leaf(key, val)
            if callback.on_constant(_lean.ctor_get(node, 0),
                                    _lean.ctor_get(node, 1)):
                return True
        elif tag == 1:  # inner(key, children)
            children = _lean.ctor_get(node, 1)
            for i in range(_lean.array_size(children) - 1, -1, -1):
                stack.append(_lean.array_get(children, i))
        elif tag == 2:  # node(key, val, children)
            if callback.on_constant(_lean.ctor_get(node, 0),
                                    _lean.ctor_get(node, 1)):
                return True
            children = _lean.ctor_get(node, 2)
            for i in range(_lean.array_size(children) - 1, -1, -1):
                stack.append(_lean.array_get(children, i))
        else:
            raise _lean.FFIError("unexpected ConstTrie tag=%d" % tag)
    return False


def _walk_imported_consts(imported, thunk_get_core, callback):
    """Walk a `Lean.ImportedConsts ConstantInfo`, returning True if stopped early."""
    # ImportedConsts: [0]=cache?, [1]=tree : ImportedTree ConstantInfo
    stack = [_lean.ctor_get(imported, 1)]
    while stack:
        node = stack.pop()
        tag = _lean.ptr_tag(node)
        if tag == 0:  # mod(modIdx, tree)
            if _walk_const_trie(_lean.ctor_get(node, 1), callback):
                return True
        elif tag == 1 or tag == 2:  # merged / lazy
            entry_opt = _lean.ctor_get(node, 1)
            if _lean.obj_tag(entry_opt) != 0:
                # Option.some (val, modIdx)
                pair = _lean.ctor_get(entry_opt, 0)
                if callback.on_constant(_lean.ctor_get(node, 0),
                                        _lean.ctor_get(pair, 0)):
                    return True
            children = _lean.ctor_get(node, 2)
            if tag == 2:  # lazy: Thunk (Array (ImportedTree α))
                children = _thunk_get(thunk_get_core, children)
            for i in range(_lean.array_size(children) - 1, -1, -1):
                stack.append(_lean.array_get(children, i))
        else:
            raise _lean.FFIError("unexpected ImportedTree tag=%d" % tag)
    return False


def _walk_phashmap(phm, callback):
    """Walk a `Lean.PHashMap Name ConstantInfo`, returning True if stopped early."""
    # PHashMap is a 1-field structure unboxed directly to its root Node.
    stack = [phm]
    while stack:
        node = stack.pop()
        tag = _lean.ptr_tag(node)
        if tag == 0:  # Node.entries(es)
            es = _lean.ctor_get(node, 0)
            n = _lean.array_size(es)
            for i in range(n):
                e = _lean.array_get(es, i)
                if _lean.is_scalar(e):
                    continue  # Entry.null
                etag = _lean.ptr_tag(e)
                if etag == 0:  # Entry.entry(key, val)
                    if callback.on_constant(_lean.ctor_get(e, 0),
                                            _lean.ctor_get(e, 1)):
                        return True
                elif etag == 1:  # Entry.ref(subnode)
                    stack.append(_lean.ctor_get(e, 0))
                else:
                    raise _lean.FFIError("unexpected PHashMap.Entry tag=%d" % etag)
        elif tag == 1:  # Node.collision(ks, vs)
            ks = _lean.ctor_get(node, 0)
            vs = _lean.ctor_get(node, 1)
            n = _lean.array_size(ks)
            for i in range(n):
                if callback.on_constant(_lean.array_get(ks, i),
                                        _lean.array_get(vs, i)):
                    return True
        else:
            raise _lean.FFIError("unexpected PHashMap.Node tag=%d" % tag)
    return False


def walk_each_constant(env, thunk_get_core, callback):
    """Walk every (Name, ConstantInfo) pair in `env` (`Kernel.Environment`) —
    imported constants (`map₁`) followed by locally declared constants
    (`map₂`) — returning True iff stopped early."""
    # `Kernel.Environment` slot 0 is `constants : ConstMap` (borrowed).
    cmap = _lean.ctor_get(env, 0)
    if _walk_imported_consts(_lean.ctor_get(cmap, 0), thunk_get_core, callback):
        return True
    return _walk_phashmap(_lean.ctor_get(cmap, 1), callback)


def walk_each_local_constant(env, callback):
    """Walk only locally declared (Name, ConstantInfo) pairs (`map₂`) in
    `env` (`Kernel.Environment`), returning True iff stopped early."""
    cmap = _lean.ctor_get(env, 0)
    return _walk_phashmap(_lean.ctor_get(cmap, 1), callback)
