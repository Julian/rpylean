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
    FlatDAG,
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
# Expr/Level subtrees. Lean's runtime shares Expr/Level structure
# across occurrences via pointer equality, but the recursive walkers
# below build a fresh rpylean object at every visit; without dedup,
# every downstream consumer's output is exponential in the source
# tree's sharing factor.
#
# The cache is valid for as long as the underlying lean_object pointers
# are: from `FFI.import_modules` through `FFI.release(env_obj)`. `FFI`
# calls `reset_walk_caches()` automatically at session entry. Held
# on a small singleton because RPython forbids rebinding module
# globals at runtime — `.clear()` on dict attributes is fine.

class _WalkState(object):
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


_WALK = _WalkState()


def reset_walk_caches():
    """Clear the pointer-keyed Expr/Level dedup caches.

    Call this when a new FFI session begins (the previous env's
    pointers are no longer valid and their addresses may be reused)
    or to bound memory growth between independent walks."""
    _WALK.reset()


def _ptr_key(o):
    return rffi.cast(lltype.Signed, o)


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
    limbs = limbs_pp[0]
    # Accumulate most-significant first: result = sum(limb[i] << 64*i).
    # We split each 64-bit limb into two 32-bit halves so rbigint
    # stays on its native 31-bit digit machinery without unsigned
    # 64-bit gymnastics.
    result = rbigint.fromint(0)
    for i in range(n_limbs - 1, -1, -1):
        limb = limbs[i]
        # Split into hi/lo 32-bit halves.
        lo = intmask(rffi.cast(rffi.UINT, limb))
        hi = intmask(rffi.cast(rffi.UINT,
                               rffi.cast(rffi.ULONG, limb) >> 32))
        result = result.lshift(32).add(rbigint.fromint(hi))
        result = result.lshift(32).add(rbigint.fromint(lo))
    return result


def read_name(o):
    if _lean.is_scalar(o):
        return Name.ANONYMOUS
    key = _ptr_key(o)
    cached = _WALK.names.get(key, None)
    if cached is not None:
        return cached
    result = _read_name_uncached(o)
    _WALK.names[key] = result
    return result


def _read_name_uncached(o):
    tag = _lean.ptr_tag(o)
    if tag == 1:  # str
        parent = read_name(_lean.ctor_get(o, 0))
        suffix = _lean.string_cstr(_lean.ctor_get(o, 1))
        return parent.child(suffix)
    if tag == 2:  # num
        parent = read_name(_lean.ctor_get(o, 0))
        idx = read_nat(_lean.ctor_get(o, 1))
        return parent.num_child(idx)
    raise _lean.FFIError("read_name: unexpected tag=%d" % tag)


def read_level(o):
    if _lean.is_scalar(o):
        # Level.zero is the only scalar we expect.
        return LEVEL_ZERO
    key = _ptr_key(o)
    cached = _WALK.levels.get(key, None)
    if cached is not None:
        return cached
    result = _read_level_uncached(o)
    _WALK.levels[key] = result
    return result


def _read_level_uncached(o):
    tag = _lean.ptr_tag(o)
    if tag == 0:
        return LEVEL_ZERO
    if tag == 1:  # succ
        return read_level(_lean.ctor_get(o, 0)).succ()
    if tag == 2:  # max (preserve raw shape for export fidelity)
        return level_max(
            read_level(_lean.ctor_get(o, 0)),
            read_level(_lean.ctor_get(o, 1)),
        )
    if tag == 3:  # imax (preserve raw shape for export fidelity)
        return level_imax(
            read_level(_lean.ctor_get(o, 0)),
            read_level(_lean.ctor_get(o, 1)),
        )
    if tag == 4:  # param
        return read_name(_lean.ctor_get(o, 0)).as_level_param()
    if tag == 5:  # mvar
        raise _lean.FFIError("read_level: unexpected Level.mvar in kernel term")
    raise _lean.FFIError("read_level: unexpected tag=%d" % tag)


# `List α` walkers, specialised per element type and per call location.
# Without `@specialize.call_location`, RPython unifies the return type
# across callers — which makes the resulting list's element type wider
# than each caller actually needs, breaking downstream specialization.

@specialize.call_location()
def _read_name_list(o):
    out = []
    while not _lean.is_scalar(o) and _lean.ptr_tag(o) == 1:
        out.append(read_name(_lean.ctor_get(o, 0)))
        o = _lean.ctor_get(o, 1)
    return out


@specialize.call_location()
def _read_level_list(o):
    out = []
    while not _lean.is_scalar(o) and _lean.ptr_tag(o) == 1:
        out.append(read_level(_lean.ctor_get(o, 0)))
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


def read_expr_to_dag(o, dag):
    if _lean.is_scalar(o):
        raise _lean.FFIError("read_expr: unexpected scalar")
    _WALK.bind_dag(dag)
    key = _ptr_key(o)
    cached = _WALK.expr_ids.get(key, -1)
    if cached >= 0:
        return cached
    nid = _read_expr_to_dag_uncached(o, dag)
    _WALK.expr_ids[key] = nid
    return nid


def _alloc_dag_slot(dag):
    nid = dag._intern_next
    dag._intern_next = nid + 1
    return nid


def _read_expr_to_dag_uncached(o, dag):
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
        lvl = read_level(_lean.ctor_get(o, 0))
        lidx = dag._intern_level(lvl)
        nid = _alloc_dag_slot(dag)
        dag.set_sort(nid, lidx, lvl.has_param, DAG_SHARED_BIT)
        return nid
    if tag == 4:  # const(name, us : List Level)
        nidx = dag._intern_name(read_name(_lean.ctor_get(o, 0)))
        lvls = _read_level_list(_lean.ctor_get(o, 1))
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
        fn_id = read_expr_to_dag(_lean.ctor_get(o, 0), dag)
        arg_id = read_expr_to_dag(_lean.ctor_get(o, 1), dag)
        nid = _alloc_dag_slot(dag)
        dag.set_app(nid, fn_id, arg_id, DAG_SHARED_BIT)
        return nid
    if tag == 6 or tag == 7:  # lam / forallE
        bnidx = (
            dag._intern_name(read_name(_lean.ctor_get(o, 0)))
            if dag.binder_names else 0
        )
        tid = read_expr_to_dag(_lean.ctor_get(o, 1), dag)
        bid = read_expr_to_dag(_lean.ctor_get(o, 2), dag)
        style = _binder_style(_lean.ctor_get_byte(o, 3, 8))
        nid = _alloc_dag_slot(dag)
        dag.set_binder(
            nid, DAG_LAM if tag == 6 else DAG_FORALL,
            style, bnidx, tid, bid, DAG_SHARED_BIT,
        )
        return nid
    if tag == 8:  # letE(name, type, value, body, nondep)
        bnidx = (
            dag._intern_name(read_name(_lean.ctor_get(o, 0)))
            if dag.binder_names else 0
        )
        tid = read_expr_to_dag(_lean.ctor_get(o, 1), dag)
        vid = read_expr_to_dag(_lean.ctor_get(o, 2), dag)
        bid = read_expr_to_dag(_lean.ctor_get(o, 3), dag)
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
        return read_expr_to_dag(_lean.ctor_get(o, 1), dag)
    if tag == 11:  # proj(typeName, idx, struct)
        snidx = dag._intern_name(read_name(_lean.ctor_get(o, 0)))
        idx = read_nat_int(_lean.ctor_get(o, 1))
        sid = read_expr_to_dag(_lean.ctor_get(o, 2), dag)
        nid = _alloc_dag_slot(dag)
        dag.set_proj(nid, snidx, idx, sid, DAG_SHARED_BIT)
        return nid
    raise _lean.FFIError("read_expr: unexpected tag=%d" % tag)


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


def _read_constant_val(cval, dag):
    """Read a `ConstantVal`'s {name, levelParams, type_id} fields."""
    name = read_name(_lean.ctor_get(cval, 0))
    levels = _freeze_level_names(_read_name_list(_lean.ctor_get(cval, 1)))
    type_id = read_expr_to_dag(_lean.ctor_get(cval, 2), dag)
    return name, levels, type_id


#: `DefinitionSafety` by constructor tag: unsafe, safe, partial.
_SAFETY_FROM_LEAN = [SAFETY_UNSAFE, SAFETY_SAFE, SAFETY_PARTIAL]


def read_constant_info(ci, dag=None, materialize=True):
    """
    Convert a `Lean.ConstantInfo` runtime object into a `Declaration`.

    When ``dag`` is given, expressions are interned directly into ``dag``
    without allocating intermediate `Expr` ASTs; if ``materialize`` is False,
    the returned `Declaration` keeps `type=None`/`value=None` with `FlatDAG`
    IDs for zero-AST checking.
    """
    owns_dag = dag is None
    if owns_dag:
        dag = FlatDAG.new_interning(64)
        dag.enable_binder_names()
        materialize = True
    try:
        decl = _read_constant_info_dag(ci, dag)
        if materialize:
            decl = decl.materialize(dag)
        return decl
    finally:
        if owns_dag:
            _WALK.bind_dag(None)
            dag.free()


def _read_constant_info_dag(ci, dag):
    tag = _lean.ptr_tag(ci)
    val = _lean.ctor_get(ci, 0)
    cval = _lean.ctor_get(val, 0)
    name, levels, type_id = _read_constant_val(cval, dag)

    if tag == 0:  # axiomInfo
        is_unsafe = _lean.ctor_get_byte(val, 1, 0) != 0
        return name.axiom(
            type=None, levels=levels, is_unsafe=is_unsafe, type_id=type_id,
        )
    if tag == 1:  # defnInfo
        value_id = read_expr_to_dag(_lean.ctor_get(val, 1), dag)
        hint = _read_hints(_lean.ctor_get(val, 2))
        all_names = _read_name_list(_lean.ctor_get(val, 3))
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
        value_id = read_expr_to_dag(_lean.ctor_get(val, 1), dag)
        return name.theorem(
            type=None, value=None, levels=levels,
            value_id=value_id, type_id=type_id,
        )
    if tag == 3:  # opaqueInfo
        value_id = read_expr_to_dag(_lean.ctor_get(val, 1), dag)
        is_unsafe = _lean.ctor_get_byte(val, 3, 0) != 0
        return name.opaque(
            type=None, value=None, levels=levels, is_unsafe=is_unsafe,
            value_id=value_id, type_id=type_id,
        )
    if tag == 4:  # quotInfo
        kind = _lean.ctor_get_byte(val, 1, 0)
        return name.quotient(
            type=dag.materialize(type_id), kind=kind, levels=levels,
            type_id=type_id,
        )
    if tag == 5:  # inductInfo
        all_names = _read_name_list(_lean.ctor_get(val, 3))
        ctor_names = _read_name_list(_lean.ctor_get(val, 4))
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
        induct = read_name(_lean.ctor_get(val, 1))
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
        all_names = _read_name_list(_lean.ctor_get(val, 1))
        num_params = read_nat_int(_lean.ctor_get(val, 2))
        num_indices = read_nat_int(_lean.ctor_get(val, 3))
        num_motives = read_nat_int(_lean.ctor_get(val, 4))
        num_minors = read_nat_int(_lean.ctor_get(val, 5))
        rules_obj = _lean.ctor_get(val, 6)
        rules = []
        while not _lean.is_scalar(rules_obj) and _lean.ptr_tag(rules_obj) == 1:
            rule = _lean.ctor_get(rules_obj, 0)
            rules.append(RecRule(
                ctor_name=read_name(_lean.ctor_get(rule, 0)),
                num_fields=read_nat_int(_lean.ctor_get(rule, 1)),
                rhs=None,
                rhs_id=read_expr_to_dag(_lean.ctor_get(rule, 2), dag),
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
