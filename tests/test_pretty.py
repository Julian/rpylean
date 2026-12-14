"""
Pretty printing of Lean objects.
"""

from textwrap import dedent

import pytest

from rpylean._display import _format
from rpylean._display._pretty import (
    binder_tokens,
    decl_tokens,
    expr_tokens,
    name_with_levels_format,
    pretty,
    tokens as render_tokens,
)
from rpylean._display._pretty_analysis import (
    _dag_shifted_syntactic_eq,
    dag_has_bvar_lt,
)
from rpylean._display._tokens import (
    DECL_NAME,
    FORMAT_PLAIN,
    KEYWORD,
    LITERAL,
    OPERATOR,
    PLAIN,
    PUNCT,
    SORT,
)
from rpylean.objects import (
    LEVEL_ONE,
    LEVEL_ZERO,
    NAT,
    NAT_ZERO,
    PROP,
    TYPE,
    Name,
    BVar,
    FlatDAG,
    LevelSucc,
    LitNat,
    LitStr,
    arrow,
    forall,
    fun,
    names,
)


u = Name.simple("u").level()
v = Name.simple("v").level()

a, f, x, y = names("a", "f", "x", "y")
b0, b1, b2 = BVar(0), BVar(1), BVar(2)


class TestName(object):
    @pytest.mark.parametrize(
        "parts, expected",
        [
            (["foo"], "foo"),
            (["Lean", "Meta", "whnf"], "Lean.Meta.whnf"),
            (["Foo", "bar.baz"], "Foo.«bar.baz»"),
            (["_uniq", 231], "_uniq.231"),
            ([], "[anonymous]"),
            (["t'"], "t'"),
            (["foo bar"], "«foo bar»"),
            (["foo-bar"], "«foo-bar»"),
            (["foo@bar"], "«foo@bar»"),
            (["foo#bar"], "«foo#bar»"),
            (["foo bar", "baz"], "«foo bar».baz"),
        ],
        ids=[
            "simple",
            "multipart_hierarchical",
            "with_atomic_part",
            "with_number",
            "anonymous",
            "apostrophe",
            "with_space",
            "with_dash",
            "with_at",
            "with_hash",
            "multipart_with_space",
        ],
    )
    def test_str(self, parts, expected):
        name = Name.of(parts)
        assert pretty(name) == expected

    def test_tokens(self):
        assert render_tokens(Name.simple("foo")) == [DECL_NAME.emit("foo")]

    def test_tokens_erases_simple_macro_scope(self):
        # Hygienic encoding: trailing scope index is a `Name.num`.
        name = Name.of(["a", "_@", "_internal", "_hyg", 0])
        assert pretty(name) == "a"

    def test_tokens_erases_complex_macro_scope(self):
        name = Name.of(
            ["inst", "_@", "Init", "Prelude", 3805852345, "_hygCtx", "_hyg", 9],
        )
        assert pretty(name) == "inst"


def name_with_levels(name, levels):
    tokens, _ = _format.render(name_with_levels_format(name, levels), 80)
    return FORMAT_PLAIN(tokens)


def expr_has_bvar_lt(e, k, depth):
    """Test helper: whether AST ``e`` contains a BVar in ``[depth, depth + k)``."""
    tmp = FlatDAG.new_interning(64)
    try:
        nid = tmp.intern_expr(e, allow_fvar=True)
        return dag_has_bvar_lt(tmp, nid, k, depth)
    finally:
        tmp.free()


def _shifted_syntactic_eq(e1, shift, e2, depth):
    """Test helper: shifted syntactic equality on AST `Expr`s."""
    tmp = FlatDAG.new_interning(64)
    tmp.enable_binder_names()
    try:
        n1 = tmp.intern_expr(e1, allow_fvar=True)
        n2 = tmp.intern_expr(e2, allow_fvar=True)
        return _dag_shifted_syntactic_eq(tmp, n1, shift, n2, depth)
    finally:
        tmp.free()


class TestNameWithLevels(object):
    def test_one_level(self):
        assert name_with_levels(x, [u]) == "x.{u}"

    def test_multiple_levels(self):
        assert name_with_levels(y, [u, v]) == "y.{u, v}"

    def test_no_levels(self):
        assert name_with_levels(a, []) == "a"


@pytest.mark.parametrize(
    "level, expected",
    [
        (LEVEL_ZERO, "Prop"),
        (LEVEL_ZERO.succ(), "Type"),
        (LEVEL_ZERO.succ().succ(), "Type 1"),
        (u, "Sort u"),
        (u.succ(), "Type u"),
        (u.succ().succ().succ(), "Type (u + 2)"),
        (LEVEL_ZERO.succ().max(u), "Sort (max 1 u)"),
        (u.max(LEVEL_ZERO.succ()), "Sort (max u 1)"),
        (u.max(v), "Sort (max u v)"),
        (u.max(u), "Sort u"),
        (u.max(u.succ()), "Type u"),
        (u.succ().succ().max(u.succ()), "Type (u + 1)"),
        (u.succ().max(u), "Type u"),
        (u.succ().max(v.succ()), "Type (max u v)"),
        (u.succ().max(v), "Sort (max (u + 1) v)"),
        (u.imax(v), "Sort (imax u v)"),
        (u.imax(LEVEL_ZERO), "Prop"),
        (LEVEL_ZERO.succ().imax(u), "Sort u"),
    ],
    ids=[
        "prop",
        "type",
        "type1",
        "param_u",
        "param_u_succ",
        "param_u+3",
        "max_1_u",
        "max_u_1",
        "max_u_v",
        "max_u_u",
        "max_u_u+1",
        "max_u+1_u",
        "max_u+2_u+1",
        "max_u+1_v+1",
        "max_u+1_v",
        "imax",
        "imax_0",
        "imax_1_u",
    ],
)
def test_sort(level, expected):
    assert pretty(level.sort()) == expected


def test_sort_tokens():
    assert render_tokens(TYPE) == [SORT.emit("Type")]


class TestLet(object):
    def test_basic(self):
        # The binder type is hidden (Lean's `pp.letVarTypes=false` default).
        let = a.let(type=NAT, value=NAT_ZERO, body=NAT_ZERO)
        assert pretty(let) == "let a := Nat.zero\nNat.zero"


Nat = Name.simple("Nat").axiom(type=TYPE)
Ord = Name.simple("Ord").axiom(type=forall(Name.ANONYMOUS.binder(type=TYPE))(TYPE))
i, h, p, q, P, alpha = names("i", "h", "p", "q", "P", "α")
constants = {
    Name.simple("Nat"): Nat,
    Name.simple("Ord"): Ord,
    i: i.axiom(type=NAT),
    p: p.axiom(type=PROP),
    q: q.axiom(type=PROP),
    P: P.axiom(type=forall(P.binder(type=NAT))(PROP)),
    alpha: alpha.axiom(type=forall(Name.ANONYMOUS.binder(type=NAT))(TYPE)),
}


@pytest.mark.parametrize(
    "binder, body, expected",
    [
        (
            i.binder(type=NAT),
            NAT,
            "Nat → Nat",
        ),
        (
            i.implicit_binder(type=NAT),
            NAT,
            "{i : Nat} → Nat",
        ),
        (
            h.binder(type=p.const()),
            q.const(),
            "p → q",
        ),
        (
            i.binder(type=NAT),
            p.const(),
            "∀ (i : Nat), p",
        ),
        (
            i.implicit_binder(type=NAT),
            alpha.app(b0),
            "{i : Nat} → α i",
        ),
        (
            i.binder(type=NAT),
            alpha.app(b0),
            "(i : Nat) → α i",
        ),
        (
            i.implicit_binder(type=NAT),
            alpha.app(b0),
            "{i : Nat} → α i",
        ),
        (
            i.binder(type=NAT),
            P.app(b0),
            "∀ (i : Nat), P i",
        ),
        (
            i.implicit_binder(type=NAT),
            P.app(b0),
            "∀ {i : Nat}, P i",
        ),
        (
            i.implicit_binder(type=NAT),
            p.const(),
            "∀ {i : Nat}, p",
        ),
        (
            i.binder(type=forall(h.binder(type=NAT))(NAT)),
            NAT,
            "(Nat → Nat) → Nat",
        ),
        (
            Name.of(["x"]).binder(type=LEVEL_ZERO.sort()),
            LEVEL_ZERO.sort(),
            "Prop → Prop",
        ),
        (
            Name.of(["a", "_@", "_internal", "_hyg", 1]).binder(type=PROP),
            PROP,
            "Prop → Prop",
        ),
        (
            Name.of(["inst", "_@", "_internal", "_hyg", 1]).instance_binder(
                type=Name.simple("Ord").app(NAT),
            ),
            NAT,
            "[Ord Nat] → Nat",
        ),
        (
            Name.of(["a", "_@", "_internal", "_hyg", 1]).binder(type=PROP),
            b0,
            "∀ (a : Prop), a",
        ),
        (
            p.binder(type=PROP),
            b0,
            "∀ (p : Prop), p",
        ),
    ],
    ids=[
        "(i : Nat) → Nat",
        "{i : Nat} → Nat",
        "(h : p) → q",
        "(i : Nat) → p",
        "{i : Nat} → α i",
        "(i : Nat) → α i",  # dependent type, so show the real binder
        "{i : Nat} → α i",
        "(i : Nat) → P i",
        "{i : Nat} → P i",
        "{i : Nat} → p",
        "(Nat → Nat) → Nat",
        "Prop_via_syntactic_eq",
        "hygienic_nondependent",
        "hygienic_instance_nondependent",
        "hygienic_dependent",
        "∀ (p : Prop), p",
    ],
)
def test_forall(binder, body, expected):
    assert pretty(forall(binder)(body), constants=constants) == expected


def test_forall_binder_type_reduces_to_prop():
    """
    Forall with binder type that reduces to Prop uses ∀ notation.

    When the binder type is an application like `id_prop Prop` (which reduces
    to Prop), the forall is printed with ∀ rather than →.
    """
    id_prop_name = Name.simple("id_prop")
    id_prop_decl = id_prop_name.definition(
        type=arrow(PROP, PROP),
        value=fun(p.binder(type=PROP))(b0),
    )
    local_constants = {id_prop_name: id_prop_decl}
    # ∀ (p : id_prop Prop), p
    expr = forall(p.binder(type=id_prop_name.app(PROP)))(b0)
    assert pretty(expr, local_constants) == "∀ (p : id_prop Prop), p"


def test_forall_binder_type_multi_arg_reduces_to_prop():
    """
    Forall with binder type that is a multi-arg application reducing to Prop uses ∀.

    When the binder type is `id Type Prop` (two explicit args, reduces to Prop),
    the forall is still printed with ∀ rather than →.
    """
    # id2 : (α : Type) → α → α  (simplified non-polymorphic id with two binders)
    id2_name = Name.simple("id2")
    id2_decl = id2_name.definition(
        type=forall(alpha.binder(type=TYPE), p.binder(type=b0))(b0),
        value=fun(alpha.binder(type=TYPE), p.binder(type=b0))(b0),
    )
    local_constants = {id2_name: id2_decl}
    # ∀ (p : id2 Type Prop), p  -- binder type = id2 applied to two args
    binder_type = id2_name.app(TYPE, PROP)
    expr = forall(p.binder(type=binder_type))(b0)
    assert pretty(expr, local_constants) == "∀ (p : id2 Type Prop), p"


def test_forall_fvar_binder_type_prop():
    """
    Forall with a Prop-typed FVar binder uses → not ∀.

    `∀ (p : Prop), p → p` — the inner `p → p` must use → not ∀,
    because the binder type is `p` which is a Prop (not a type-level thing).
    """
    # ∀ (p : Prop), p → p
    # inner: forall(h : BVar(0))(BVar(1)) -- h : p, body is outer p
    expr = forall(p.binder(type=PROP))(forall(h.binder(type=b0))(b1))
    assert pretty(expr) == "∀ (p : Prop), p → p"


def test_forall_arrow_uses_operator_token():
    """Arrow in a function type is tagged as an operator, not punctuation."""
    # Type → Type
    expr = arrow(TYPE, TYPE)
    tokens = render_tokens(expr)
    arrows = [(tag, text) for tag, text in tokens if "→" in text]
    assert arrows == [OPERATOR.emit(" →")]


def test_forall_prop_body_is_prop():
    """
    Forall whose body is itself a forall over a Prop-typed variable uses ∀.

    `∀ (p : id_prop Prop), p → p` — the outer forall must use ∀ notation
    because the body `p → p` is a Prop (a proposition).
    """
    id_prop_name = Name.simple("id_prop")
    id_prop_decl = id_prop_name.definition(
        type=arrow(PROP, PROP),
        value=fun(p.binder(type=PROP))(b0),
    )
    local_constants = {id_prop_name: id_prop_decl}
    # ∀ (p : id_prop Prop), p → p
    # inner forall: (h : p) → p, i.e. forall(h : BVar(0))(BVar(1))
    inner = forall(h.binder(type=b0))(b1)
    expr = forall(p.binder(type=id_prop_name.app(PROP)))(inner)
    assert pretty(expr, local_constants) == "∀ (p : id_prop Prop), p → p"


def test_forall_binder_type_with_nested_lambda_preserves_scope():
    """A lambda inside a forall binder's type must not clobber outer bvar scope."""
    R = Name.simple("R")
    Acc = Name.simple("Acc")
    Rel = Name.simple("Rel")
    x1, x2 = names("x1", "x2")
    local_constants = {
        Name.simple("Nat"): Nat,
        R: R.axiom(type=arrow(NAT, NAT, PROP)),
        Acc: Acc.axiom(type=arrow(arrow(NAT, NAT, PROP), TYPE)),
        Rel: Rel.axiom(type=arrow(Acc.app(fun(x1.binder(type=NAT), x2.binder(type=NAT))(R.app(b1, b0))), PROP)),
    }
    dom = Acc.app(fun(x1.binder(type=NAT), x2.binder(type=NAT))(R.app(b1, b0)))
    expr = forall(a.binder(type=dom))(Rel.app(b0))
    assert pretty(expr, local_constants) == "∀ (a : Acc fun x1 x2 ↦ R x1 x2), Rel a"


def test_forall_prop_body_with_universe_polymorphic_id():
    """
    Forall over a universe-polymorphic id application reducing to Prop uses ∀.

    Mirrors `forallSortWhnf` in Lean where the binder type is `id.{2} Type Prop`
    which delta-reduces to `Prop`. The outer forall must use ∀ notation, not →.
    """
    u_name = Name.simple("u")
    u_level = u_name.level()
    u_succ = LevelSucc(u_level)
    # id : {α : Sort u} → α → α  (with universe param u)
    id_name = Name.simple("id")
    sort_u = u_level.sort()
    id_type = forall(a.implicit_binder(type=sort_u))(forall(h.binder(type=b0))(b1))
    id_value = fun(a.implicit_binder(type=sort_u))(fun(h.binder(type=b0))(b0))
    id_decl = id_name.definition(type=id_type, value=id_value, levels=[u_name])
    local_constants = {id_name: id_decl}
    # id.{u+1} (Sort u) Prop  delta-reduces to Prop
    binder_type = id_name.const(levels=[u_succ]).app(sort_u, PROP)
    inner = forall(h.binder(type=b0))(b1)
    expr = forall(p.binder(type=binder_type))(inner)
    assert pretty(expr, local_constants) == "∀ (p : id Prop), p → p"


class TestAppImplicitSuppression(object):
    def test_implicit_arg_suppressed(self):
        """
        Application suppresses implicit arguments.

        `id.{2} Type Prop` pretty-prints as `id Prop` because `Type` is the
        implicit `α` argument and is hidden by default.
        """
        id_name = Name.simple("id")
        u_name = Name.simple("u")
        sort_u = u_name.level().sort()
        id_type = forall(a.implicit_binder(type=sort_u))(forall(h.binder(type=b0))(b1))
        id_decl = id_name.definition(
            type=id_type,
            value=fun(a.implicit_binder(type=sort_u))(fun(h.binder(type=b0))(b0)),
            levels=[u_name],
        )
        level_2 = LEVEL_ONE.succ()
        expr = id_name.const(levels=[level_2]).app(TYPE, PROP)
        assert pretty(expr, {id_name: id_decl}) == "id Prop"


class TestConst(object):
    # Universe levels are hidden on constant *references*, matching Lean's
    # `pp.universes=false` default. (Declaration headers still show their
    # level params; see `TestNameWithLevels` for `name_with_levels`.)
    def test_multiple_levels(self):
        foo = Name.simple("foo").const(levels=[u, v])
        assert pretty(foo) == "foo"

    def test_one_level(self):
        List = Name.simple("List").const(levels=[u])
        assert pretty(List) == "List"

    def test_no_levels(self):
        foo = Name.simple("foo").const()
        assert pretty(foo) == "foo"

    def test_level_zero(self):
        ofNat = Name.simple("ofNat").const(levels=[LEVEL_ZERO])
        assert pretty(ofNat) == "ofNat"

    def test_tokens(self):
        assert render_tokens(Name.simple("foo").const()) == [DECL_NAME.emit("foo")]

    def test_tokens_with_levels(self):
        foo = Name.simple("foo").const(levels=[u, v])
        assert render_tokens(foo) == [DECL_NAME.emit("foo")]

    def test_tokens_with_level_zero(self):
        ofNat = Name.simple("ofNat").const(levels=[LEVEL_ZERO])
        assert render_tokens(ofNat) == [DECL_NAME.emit("ofNat")]


class TestInductive(object):
    def test_multiple_constructors(self):
        name = Name.simple("Foo")
        Foo = name.inductive(
            type=PROP,
            constructors=[
                name.child("bar").constructor(type=name.const()),
                name.child("baz").constructor(type=name.const()),
                # TODO: test constructors with params
            ],
        )
        assert pretty(Foo) == dedent(
            """
            inductive Foo : Prop
            | bar
            | baz
            """,
        ).strip("\n")

    def test_one_constructor(self):
        name = Name.simple("Foo")
        Foo = name.inductive(
            type=PROP,
            constructors=[name.child("bar").constructor(type=name.const())],
        )
        assert pretty(Foo) == dedent(
            """
            inductive Foo : Prop
            | bar
            """,
        ).strip("\n")

    def test_no_constructors(self):
        Empty = Name.simple("Empty").inductive(type=TYPE)
        assert pretty(Empty) == "inductive Empty : Type"


class TestConstructor(object):
    def test_no_params(self):
        True_ = Name.simple("True")
        intro = True_.child("intro").constructor(type=True_.const())
        assert pretty(intro) == "constructor True.intro : True"


class TestRecursor(object):
    def test_no_rules(self):
        Empty = Name.simple("Empty")
        t = Name.simple("t")
        motive = Name.simple("motive")
        rec = Empty.child("rec").recursor(
            type=forall(
                motive.binder(
                    type=forall(t.binder(type=Empty.const()))(u.sort()),
                ),
                t.binder(type=Empty.const()),
            )(b1.app(b0)),
            levels=[u.name],
        )

        assert pretty(
            rec, {Name.simple("Empty"): Name.simple("Empty").axiom(type=TYPE)},
        ) == (
            "recursor Empty.rec.{u} : "
            "(motive : Empty → Sort u) → (t : Empty) → motive t"
        )


class TestTheorem(object):
    def test_delaborate(self):
        # FIXME: this theorem is not a Prop, but that's too annoying now
        # Like `def`, Lean breaks after `:=` onto an indented line.
        theorem = Name.simple("foo").theorem(type=NAT, value=NAT_ZERO)
        assert pretty(theorem) == dedent(
            """\
            theorem foo : Nat :=
              Nat.zero
            """,
        ).rstrip("\n")

    def test_assign_uses_operator_token(self):
        theorem = Name.simple("foo").theorem(type=NAT, value=NAT_ZERO)
        tokens = render_tokens(theorem)
        assigns = [(tag, text) for tag, text in tokens if ":=" in text]
        assert assigns == [OPERATOR.emit(" :=")]


class TestAxiom(object):
    def test_delaborate(self):
        axiom = Name.simple("sorryAx").axiom(type=NAT)
        assert pretty(axiom) == "axiom sorryAx : Nat"

    def test_tokens(self):
        axiom = Name.simple("sorryAx").axiom(type=PROP)
        assert render_tokens(axiom) == [
            KEYWORD.emit("axiom"),
            PLAIN.emit(" "),
            DECL_NAME.emit("sorryAx"),
            PUNCT.emit(" : "),
            SORT.emit("Prop"),
        ]


class TestProj(object):
    Foo = Name.simple("Foo")
    mk = Foo.child("mk")
    ctor_type = forall(
        a.binder(type=NAT),
        x.binder(type=NAT),
        y.binder(type=NAT),
    )(Foo.const())
    mk_decl = mk.constructor(type=ctor_type)
    constants = {
        Foo: Foo.structure(type=TYPE, constructor=mk_decl),
        mk: mk_decl,
    }

    def test_fst(self):
        proj = self.Foo.proj(0, self.mk.app(NAT_ZERO, NAT_ZERO))
        assert pretty(proj, self.constants) == "(Foo.mk Nat.zero Nat.zero).a"

    def test_third(self):
        proj = self.Foo.proj(2, self.mk.app(NAT_ZERO, NAT_ZERO, NAT_ZERO))
        assert (
            pretty(proj, self.constants)
            == "(Foo.mk Nat.zero Nat.zero Nat.zero).y"
        )

    def test_simple_const_no_parens(self):
        origin = Name.simple("origin").const()
        constants = dict(self.constants)
        constants[Name.simple("origin")] = Name.simple("origin").definition(
            type=self.Foo.const(),
            value=self.mk.app(NAT_ZERO, NAT_ZERO, NAT_ZERO),
        )
        proj = self.Foo.proj(0, origin)
        assert pretty(proj, constants) == "origin.a"

    def test_parameterized_structure_skips_params(self):
        """
        Field name lookup skips structure parameters.

            structure Box (α : Type) where
              unbox : α

        Box.mk has binders [α, unbox]; num_params = 1. Projecting field 0
        must render as ``.unbox`` (the field), not ``.α`` (the parameter).
        """
        Box = Name.simple("Box")
        Box_mk = Box.child("mk")
        unbox = Name.simple("unbox")
        mk_decl = Box_mk.constructor(
            type=forall(a.binder(type=TYPE), unbox.binder(type=b0))(Box.const().app(b1)),
            num_params=1,
        )
        Box_decl = Box.structure(
            type=arrow(TYPE, TYPE),
            constructor=mk_decl,
        )
        constants = {Box: Box_decl, Box_mk: mk_decl}

        proj = Box.proj(0, Box_mk.app(NAT, NAT_ZERO))
        assert pretty(proj, constants) == "(Box.mk Nat Nat.zero).unbox"


def test_litnat():
    nat = LitNat.long(1000000000000000)
    assert render_tokens(nat) == [LITERAL.emit("1000000000000000")]


def test_litstr():
    hi = LitStr("hi")
    assert render_tokens(hi) == [LITERAL.emit('"hi"')]


@pytest.mark.parametrize(
    "input_str,expected",
    [
        ('with"quotes"', '"with\\"quotes\\""'),
        ("with\nnewlines", '"with\\nnewlines"'),
        ("with\ttabs", '"with\\ttabs"'),
    ],
    ids=[
        "escapes_quotes",
        "escapes_newlines",
        "escapes_tabs",
    ],
)
def test_litstr_escapes(input_str, expected):
    assert pretty(LitStr(input_str)) == expected


class TestLambda(object):
    @pytest.mark.parametrize(
        "binder, expected",
        [
            (a.binder, "fun a ↦ Nat.zero"),
            (a.implicit_binder, "fun {a} ↦ Nat.zero"),
            (a.instance_binder, "fun [Nat] ↦ Nat.zero"),
            (a.strict_implicit_binder, "fun ⦃a⦄ ↦ Nat.zero"),
        ],
    )
    def test_simple(self, binder, expected):
        assert pretty(fun(binder(type=NAT))(NAT_ZERO)) == expected

    def test_hygienic_binder_name_erased(self):
        lam = fun(Name.of(["a", "_@", "_internal", "_hyg", 1]).binder(type=NAT))(b0)
        assert pretty(lam) == "fun a ↦ a"

    def test_mapsto_uses_operator_token(self):
        lam = fun(x.binder(type=NAT))(NAT_ZERO)
        tokens = render_tokens(lam)
        arrows = [(tag, text) for tag, text in tokens if "↦" in text]
        assert arrows == [OPERATOR.emit(" ↦")]

    def test_nested_default(self):
        nested = fun(
            x.binder(type=NAT),
            y.binder(type=NAT),
        )(f.app(b1, b0))
        assert pretty(nested) == "fun x y ↦ f x y"

    def test_nested_implicit(self):
        nested = fun(
            x.implicit_binder(type=NAT),
            y.implicit_binder(type=NAT),
        )(f.app(b1, b0))
        assert pretty(nested) == "fun {x y} ↦ f x y"

    def test_nested_instance(self):
        nested = fun(
            x.instance_binder(type=NAT),
            y.instance_binder(type=NAT),
        )(f.app(b1, b0))
        assert pretty(nested) == "fun [x : Nat] [y : Nat] ↦ f x y"

    def test_mixed_default_implicit(self):
        nested = fun(
            x.binder(type=NAT),
            y.implicit_binder(type=NAT),
        )(f.app(b1, b0))
        assert pretty(nested) == "fun x {y} ↦ f x y"

    def test_mixed_implicit_default(self):
        nested = fun(
            x.implicit_binder(type=NAT),
            y.binder(type=NAT),
        )(f.app(b1, b0))
        assert pretty(nested) == "fun {x} y ↦ f x y"

    def test_more_nested(self):
        nested = fun(
            x.binder(type=NAT),
            y.binder(type=NAT),
            a.binder(type=NAT),
        )(f.app(f.app(b2, b1), b0))
        assert pretty(nested) == "fun x y a ↦ f (f x y) a"

    def test_more_nested_mixed(self):
        nested = fun(
            x.binder(type=NAT),
            y.implicit_binder(type=NAT),
            a.instance_binder(type=NAT),
            f.binder(type=NAT),
        )(b0)
        assert pretty(nested) == "fun x {y} [Nat] f ↦ f"

    def test_nested_non_lambda_body(self):
        # The `let`'s mandatory newline forces the enclosing `fun` group open.
        let = y.let(type=NAT, value=NAT_ZERO, body=b0)
        nested = fun(x.binder(type=NAT))(let)
        assert pretty(nested) == dedent(
            """\
            fun x ↦
              let y := Nat.zero
              y
            """,
        ).rstrip("\n")

    def test_definition(self):
        # Lean's `declValSimple` always breaks after `:=` (a hard newline),
        # placing the value on its own line indented by 2.
        f = Name.simple("f").definition(
            type=arrow(NAT, NAT),
            value=fun(a.binder(type=NAT))(b0),
        )
        assert pretty(f, {Name.simple("Nat"): Nat}) == dedent(
            """\
            def f : Nat → Nat :=
              fun a ↦ a
            """,
        ).rstrip("\n")

    def test_let(self):
        f = Name.simple("f").definition(
            type=NAT,
            value=a.let(type=NAT, value=NAT_ZERO, body=NAT_ZERO),
        )
        assert pretty(f) == dedent(
            """\
            def f : Nat :=
              let a := Nat.zero
              Nat.zero
            """,
        ).rstrip("\n")

    def test_let_inside_lambda(self):
        f = Name.simple("f").definition(
            type=arrow(NAT, NAT),
            value=fun(a.binder(type=NAT))(x.let(type=NAT, value=NAT_ZERO, body=b1)),
        )
        assert pretty(f, {Name.simple("Nat"): Nat}) == dedent(
            """\
            def f : Nat → Nat :=
              fun a ↦
                let x := Nat.zero
                a
            """,
        ).rstrip("\n")


class TestRenderWidth(object):
    def test_width_controls_wrapping(self):
        # A pi type long enough to wrap at a narrow width but not a wide one.
        expr = NAT
        for _ in range(8):
            expr = arrow(NAT, expr)

        narrow = pretty(expr, width=20)
        wide = pretty(expr)

        assert "\n" in narrow
        assert "\n" not in wide


class TestLeanLayoutFidelity(object):
    """
    Layouts checked against Lean 4.30's own pretty printer (`ppExpr` rendered
    at explicit widths). The one intentional deviation is rpylean's `↦`/`:`
    notation where Lean prints `=>`/`:`; the wrapping *structure* matches.
    """

    def test_application_fill_wraps(self):
        # Lean packs as many args per line as fit (`fill`), continuation
        # indented by 2 — not one-arg-per-line.
        app = f.const()
        for _ in range(8):
            app = app.app(a.const())
        # Wide enough: stays on one line (17 columns).
        assert pretty(app, width=20) == "f a a a a a a a a"
        # Narrower: packs five args, then wraps the rest indented by 2.
        assert pretty(app, width=12) == "f a a a a a\n  a a a"

    def test_nested_application_paren_args_wrap(self):
        gg = Name.simple("gg").const()
        hh = Name.simple("hh").const()
        ff = Name.simple("ff").const()
        aaa = Name.simple("aaa").const()
        expr = ff.app(gg.app(aaa)).app(hh.app(aaa).app(aaa)).app(gg.app(aaa))
        assert pretty(expr, width=18) == dedent(
            """\
            ff (gg aaa)
              (hh aaa aaa)
              (gg aaa)"""
        )

    def test_pi_type_progressive_nesting(self):
        pi = NAT
        for _ in range(8):
            pi = arrow(NAT, pi)
        assert pretty(pi, width=20) == dedent(
            """\
            Nat →
              Nat →
                Nat →
                  Nat →
                    Nat →
                      Nat →
                        Nat →
                          Nat →
                            Nat"""
        )

    def test_trailing_lambda_splices_into_application(self):
        # Matching Lean's `ppAllowUngrouped` on `fun`: a trailing lambda is
        # unparenthesized and spliced into the application's fill, so the head
        # stays with the binders and only the lambda body breaks.
        hof = Name.simple("hof").const()
        x, y, z, w_ = names("x", "y", "z", "w")
        lam = fun(
            x.binder(type=NAT), y.binder(type=NAT),
            z.binder(type=NAT), w_.binder(type=NAT),
        )(a.const())
        expr = hof.app(lam)
        # Head + binders stay together; only the body breaks (indent 2).
        assert pretty(expr, width=18) == "hof fun x y z w ↦\n  a"
        # Narrower: head breaks, binders fill-wrap (indent 4), body indent 2.
        assert pretty(expr, width=12) == dedent(
            """\
            hof
              fun x y z
                w ↦
              a"""
        )

    def _forall_RaaaC(self):
        # ∀ over a chain of binders ending in `R aaa` (R : Nat → Prop).
        R = Name.simple("R")
        Rd = R.axiom(type=arrow(NAT, PROP))
        return R, {R: Rd}

    def test_forall_merges_same_type_binders(self):
        R, C = self._forall_RaaaC()
        aaa, bbb, ccc = names("aaa", "bbb", "ccc")
        body = R.const().app(BVar(2))
        e = forall(aaa.binder(type=NAT))(
            forall(bbb.binder(type=NAT))(
                forall(ccc.implicit_binder(type=NAT))(body),
            ),
        )
        # Same-type explicit binders merge; the implicit forms its own group;
        # all live under a single `∀`.
        assert pretty(e, C, width=100) == "∀ (aaa bbb : Nat) {ccc : Nat}, R aaa"

    def test_forall_breaks_body_keeping_binders(self):
        R, C = self._forall_RaaaC()
        aaa, bbb, ccc = names("aaa", "bbb", "ccc")
        body = R.const().app(BVar(2))
        e = forall(aaa.binder(type=NAT))(
            forall(bbb.binder(type=NAT))(
                forall(ccc.implicit_binder(type=NAT))(body),
            ),
        )
        # Binders stay together; only the body breaks after the comma.
        assert pretty(e, C, width=30) == dedent(
            """\
            ∀ (aaa bbb : Nat) {ccc : Nat},
              R aaa"""
        )

    def test_forall_packs_binder_groups(self):
        # Distinct-type binder groups pack as many per line as fit (a `fill`,
        # not one-per-line), and the body joins the last binder line — exactly
        # as Lean lays it out.
        R = Name.simple("R")
        Bool_ = Name.simple("Bool")
        C = {
            R: R.axiom(type=arrow(NAT, PROP)),
            Bool_: Bool_.axiom(type=TYPE),
        }
        aa, bb, cc, dd = names("aa", "bb", "cc", "dd")
        Bool = Bool_.const()
        body = R.const().app(BVar(3))
        e = forall(aa.binder(type=NAT))(
            forall(bb.binder(type=Bool))(
                forall(cc.binder(type=NAT))(
                    forall(dd.binder(type=Bool))(body),
                ),
            ),
        )
        assert pretty(e, C, width=30) == dedent(
            """\
            ∀ (aa : Nat) (bb : Bool)
              (cc : Nat) (dd : Bool), R aa"""
        )

    def test_forall_wide_binder_wraps_internally(self):
        # A binder wider than the line: `∀` drops to its own line, the binder
        # group wraps after the `:`, exactly as Lean lays it out.
        R, C = self._forall_RaaaC()
        aaa = names("aaa")[0]
        body = R.const().app(BVar(0))
        e = forall(aaa.binder(type=NAT))(
            forall(aaa.binder(type=NAT))(
                forall(aaa.binder(type=NAT))(
                    forall(aaa.binder(type=NAT))(body),
                ),
            ),
        )
        assert pretty(e, C, width=22) == dedent(
            """\
            ∀
              (aaa aaa aaa aaa :
                Nat),
              R aaa"""
        )


class TestApp(object):
    def test_simple(self):
        app = f.app(a.const())
        assert pretty(app) == "f a"

    def test_nested_application_left_associative(self):
        app = f.app(a.const()).app(x.const())
        assert pretty(app) == "f a x"

    def test_application_with_parentheses_needed(self):
        g = Name.simple("g").const()
        outer = f.app(g.app(a.const()))
        assert pretty(outer) == "f (g a)"

    def test_lambda_app(self):
        id = fun(x.binder(type=NAT))(b0)
        app = id.app(a.const())
        assert pretty(app) == "(fun x ↦ x) a"

    def test_app_lambda(self):
        id = fun(x.binder(type=NAT))(b0)
        app = f.app(id)
        assert pretty(app) == "f fun x ↦ x"

    def test_lambda_lambda_app(self):
        fun_fn = fun(f.binder(type=NAT), x.binder(type=NAT))(b0)
        fun_arg = fun(y.binder(type=NAT))(b0)
        app = fun_fn.app(fun_arg, NAT_ZERO)
        assert pretty(app) == "(fun f x ↦ x) (fun y ↦ y) Nat.zero"

    def test_app_multiple_lambda(self):
        fun1 = fun(x.binder(type=NAT))(b0)
        fun2 = fun(y.binder(type=NAT))(b0)
        fun3 = fun(a.binder(type=NAT))(b0)
        app = f.app(fun1, fun2, fun3)
        assert pretty(app) == "f (fun x ↦ x) (fun y ↦ y) fun a ↦ a"

    def test_app_forall(self):
        expr_arrow = arrow(NAT, NAT)
        app = f.app(expr_arrow)
        assert pretty(app, {Name.simple("Nat"): Nat}) == "f (Nat → Nat)"


class TestBVar(object):
    def test_str_matches_lean_format(self):
        assert BVar(0).str() == "#0"

    def test_str_higher_index(self):
        assert BVar(42).str() == "#42"

    def test_tokens_match_str(self):
        assert pretty(BVar(3)) == "#3"


class TestDiagnosticRenderBudget(object):
    def test_giant_dag_diagnostic_is_truncated(self):
        """Rendering an error over a huge shared DAG terminates.

        `tokens()` un-shares the DAG, so without the render budget a
        doubling tree of depth 50 would walk 2^50 nodes.
        """
        from rpylean.environment import Environment
        from rpylean.exceptions import TypeMismatch

        axiom = a.axiom(type=NAT)
        expr = axiom.const()
        for _ in range(50):
            expr = expr.app(expr)
        env = Environment.having([axiom])
        error = TypeMismatch(
            env.declarations, expr, expected_type=NAT, inferred_type=NAT,
        )
        assert "diagnostic truncated" in FORMAT_PLAIN(error.tokens())

    def test_small_diagnostics_render_in_full(self):
        from rpylean.environment import Environment
        from rpylean.exceptions import TypeMismatch

        axiom = a.axiom(type=NAT)
        expr = axiom.const().app(axiom.const())
        env = Environment.having([axiom])
        error = TypeMismatch(
            env.declarations, expr, expected_type=NAT, inferred_type=NAT,
        )
        rendered = FORMAT_PLAIN(error.tokens())
        assert "a a" in rendered
        assert "truncated" not in rendered


class TestWaveB2PrettyFixes(object):
    def test_nat_arrow_prop_renders_as_arrow(self):
        expr = forall(i.binder(type=NAT))(PROP)
        assert pretty(expr, constants) == "Nat → Prop"

    def test_const_level_subst_in_is_prop_type(self):
        u_name = Name.simple("u")
        foo_name = Name.simple("Foo")
        foo_decl = foo_name.axiom(type=u_name.level().sort(), levels=[u_name])
        local = {Name.simple("Nat"): Nat, foo_name: foo_decl}
        expr_prop = forall(i.binder(type=NAT))(foo_name.const([LEVEL_ZERO]))
        expr_type = forall(i.binder(type=NAT))(foo_name.const([LEVEL_ONE]))
        assert pretty(expr_prop, local) == "∀ (i : Nat), Foo"
        assert pretty(expr_type, local) == "Nat → Foo"

    def test_let_erases_macro_scopes(self):
        hyg = Name.of(["a", "_@", "_internal", "_hyg", 0])
        let = hyg.let(type=NAT, value=NAT_ZERO, body=b0)
        assert pretty(let) == "let a := Nat.zero\na"

    def test_format_decl_handles_dropped_theorem_and_opaque(self):
        thm = Name.simple("t").theorem(type=PROP, value=PROP)
        thm.drop_checked_value()
        assert thm.kind.get_value() is None
        assert pretty(thm) == "theorem t : Prop"

        op = Name.simple("o").opaque(type=NAT, value=NAT_ZERO)
        op.drop_checked_value()
        assert op.kind.get_value() is None
        assert pretty(op) == "def o : Nat"

    def test_mark_top_level_expr_and_binder(self):
        from rpylean._display._tokens import NO_SPAN

        sh = [NO_SPAN]
        expr = a.const()
        toks = expr_tokens(expr, mark=expr, span_holder=sh)
        assert sh[0] != NO_SPAN
        assert FORMAT_PLAIN(toks[sh[0][0]:sh[0][1]]) == "a"

        sh2 = [NO_SPAN]
        b = x.binder(type=NAT)
        toks2 = binder_tokens(b, mark=b, span_holder=sh2)
        assert sh2[0] != NO_SPAN
        assert FORMAT_PLAIN(toks2[sh2[0][0]:sh2[0][1]]) == "(x : Nat)"

        # Cross-type marking: Expr inside binder_tokens and Binder inside expr/decl_tokens.
        sh3 = [NO_SPAN]
        toks3 = binder_tokens(b, mark=NAT, span_holder=sh3)
        assert sh3[0] != NO_SPAN
        assert FORMAT_PLAIN(toks3[sh3[0][0]:sh3[0][1]]) == "Nat"

        fa = forall(b)(f.app(b0))
        sh4 = [NO_SPAN]
        toks4 = expr_tokens(fa, mark=b, span_holder=sh4)
        assert sh4[0] != NO_SPAN
        assert FORMAT_PLAIN(toks4[sh4[0][0]:sh4[0][1]]) == "(x : Nat)"

        d = a.axiom(type=fa)
        sh5 = [NO_SPAN]
        toks5 = decl_tokens(d, mark=b, span_holder=sh5)
        assert sh5[0] != NO_SPAN
        assert FORMAT_PLAIN(toks5[sh5[0][0]:sh5[0][1]]) == "(x : Nat)"

    def test_default_constants_on_token_helpers(self):
        decl = a.axiom(type=NAT)
        assert FORMAT_PLAIN(decl_tokens(decl)) == "axiom a : Nat"
        assert FORMAT_PLAIN(expr_tokens(NAT)) == "Nat"
        assert FORMAT_PLAIN(binder_tokens(x.binder(type=NAT))) == "(x : Nat)"
        assert pretty(decl) == "axiom a : Nat"

    def test_mark_trailing_lambda_and_explicit_mask_head(self):
        from rpylean._display._tokens import NO_SPAN

        id_name = Name.simple("id")
        u_name = Name.simple("u")
        sort_u = u_name.level().sort()
        id_type = forall(a.implicit_binder(type=sort_u))(forall(h.binder(type=b0))(b1))
        id_decl = id_name.definition(
            type=id_type,
            value=fun(a.implicit_binder(type=sort_u))(fun(h.binder(type=b0))(b0)),
            levels=[u_name],
        )
        head = id_name.const(levels=[LEVEL_ONE])
        lam = fun(x.binder(type=NAT))(b0)
        expr = head.app(arrow(NAT, NAT), lam)
        local = {id_name: id_decl}

        sh_head = [NO_SPAN]
        toks_h = expr_tokens(expr, local, mark=head, span_holder=sh_head)
        assert sh_head[0] != NO_SPAN
        assert FORMAT_PLAIN(toks_h[sh_head[0][0]:sh_head[0][1]]) == "id"

        sh_lam = [NO_SPAN]
        toks_l = expr_tokens(expr, local, mark=lam, span_holder=sh_lam)
        assert sh_lam[0] != NO_SPAN
        assert "fun x ↦ x" in FORMAT_PLAIN(toks_l[sh_lam[0][0]:sh_lam[0][1]])

    def test_dag_bvar_and_shifted_eq_terminate(self):
        e = BVar(1)
        for _ in range(50):
            e = e.app(e)
        assert not expr_has_bvar_lt(e, 1, 0)
        assert expr_has_bvar_lt(e, 1, 1)

        e2 = BVar(2)
        for _ in range(50):
            e2 = e2.app(e2)
        assert _shifted_syntactic_eq(e, 1, e2, 0)

    def test_pretty_width_restores_on_exception(self):
        original = _format.get_render_width()
        with pytest.raises(TypeError):
            pretty(object(), width=25)
        assert _format.get_render_width() == original

    def test_direct_flat_dag_formatting_without_ast(self):
        from rpylean.objects import Declaration, Definition

        p_name = Name.simple("P")
        x_name = Name.simple("x")
        id_name = Name.simple("idProp")
        dag = FlatDAG(8, [Name.ANONYMOUS, p_name, x_name], [LEVEL_ZERO])
        try:
            dag.enable_binder_names()
            dag.set_sort(0, 0, False)
            dag.set_bvar(1, 0)
            dag.set_bvar(2, 1)
            dag.set_binder(3, FlatDAG.TAG_FORALL, 0, 2, 1, 2)
            dag.set_binder(4, FlatDAG.TAG_FORALL, 0, 1, 0, 3)
            dag.set_binder(5, FlatDAG.TAG_LAM, 0, 2, 1, 1)
            dag.set_binder(6, FlatDAG.TAG_LAM, 0, 1, 0, 5)
            # Declaration with AST fields unset (type=None, value=None): must
            # format directly from `dag` using its preserved binder names.
            decl = Declaration(
                name=id_name,
                type=None,
                kind=Definition(None, -1, value_id=6),
                levels=[],
                type_id=4,
            )
            assert FORMAT_PLAIN(decl_tokens(decl, dag=dag)) == (
                "def idProp : ∀ (P : Prop), P → P :=\n  fun P x ↦ x"
            )
            assert FORMAT_PLAIN(expr_tokens(None, dag=dag, nid=4)) == (
                "∀ (P : Prop), P → P"
            )
            # Partially-interned Definition (type_id >= 0, value_id == -1,
            # AST value present) falls back safely instead of indexing -1.
            partial_decl = Declaration(
                name=id_name,
                type=NAT,
                kind=Definition(NAT_ZERO, -1, value_id=-1),
                levels=[],
                type_id=0,
            )
            assert FORMAT_PLAIN(decl_tokens(partial_decl, dag=dag)) == (
                "def idProp : Nat :=\n  Nat.zero"
            )
        finally:
            dag.free()
