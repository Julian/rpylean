from textwrap import dedent

import pytest

from rpylean._display._tokens import FORMAT_PLAIN, MESSAGE
from rpylean._display._tracer import StreamTracer
from rpylean._env._lookup import get_resolver
from rpylean.environment import CheckResult, Environment, Resolver, using_resolver
from rpylean.exceptions import (
    AlreadyDeclared,
    ConstructorFieldCountMismatch,
    DuplicateLevels,
    IncorrectLevelCount,
    InvalidConstructorResult,
    InvalidDeclaration,
    InvalidInductive,
    InvalidQuotient,
    InvalidRecursorRule,
    NonPositiveOccurrence,
    NotAFunction,
    NotAProp,
    NotASort,
    NotYetDeclared,
    TypeMismatch,
    UnknownDeclaration,
    UnsafeReference,
)
from rpylean.objects import (
    BOOL,
    BOOL_FALSE,
    BOOL_TRUE,
    LEVEL_ONE,
    LEVEL_ZERO,
    NAT,
    NAT_ADD,
    NAT_BEQ,
    NAT_SUCC,
    NAT_ZERO,
    PROP,
    SAFETY_PARTIAL,
    SAFETY_UNSAFE,
    STRING,
    TYPE,
    BVar,
    LevelParam,
    LitNat,
    LitStr,
    Name,
    Quotient,
    RecRule,
    Sort,
    arrow,
    forall,
    fun,
    names,
    syntactic_eq,
)

a, x, y, f, T = names("a", "x", "y", "f", "T")
b0, b1 = BVar(0), BVar(1)


class TestTypeCheck(object):
    def test_valid_def(self):
        """
        Prop : Type
        """
        valid = Name.ANONYMOUS.definition(type=TYPE, value=PROP)
        assert list(Environment.EMPTY.type_check([valid])) == []

    def test_invalid_def(self):
        """
        Type is not a Prop.
        """

        invalid = Name.ANONYMOUS.definition(type=PROP, value=TYPE)

        error = Environment.EMPTY.check_decl(invalid)
        assert error is not None

        assert error.expected_type == PROP

    def test_theorem_type_must_be_prop(self):
        """
        The type of a theorem must itself be a proposition (Sort 0).
        """
        non_prop_value = forall(x.binder(type=PROP))(BVar(0))
        invalid = Name.simple("nonPropThm").theorem(type=PROP, value=non_prop_value)

        error = Environment.EMPTY.check_decl(invalid)

        assert isinstance(error, NotAProp)

    def test_definition_type_must_be_sort(self):
        """
        A definition's type must be a Sort (Type or Prop), not a function type.
        """
        constType = Name.simple("constType")
        constType_decl = constType.definition(
            type=arrow(TYPE, TYPE),
            value=fun(x.binder(type=TYPE))(b0),
        )
        env = Environment.having([constType_decl])

        nonTypeType = Name.simple("nonTypeType").definition(
            type=constType.const(), value=PROP
        )

        error = env.check_decl(nonTypeType)
        assert str(error) == dedent(
            """\
            def nonTypeType : constType :=
              Prop
            has type
              Type → Type
            but is expected to be a Sort (Type or Prop)""",
        )

    def test_axiom_type_must_be_sort(self):
        """
        An axiom's type must infer to a Sort.

        If its type is not a Sort, type checking should report an error.
        """
        constType = Name.simple("constType")
        constType_decl = constType.definition(
            type=arrow(TYPE, TYPE),
            value=fun(x.binder(type=TYPE))(b0),
        )
        env = Environment.having([constType_decl])

        bad_axiom = Name.simple("badAxiom").axiom(type=constType.const())
        error = env.check_decl(bad_axiom)
        assert error is not None
        assert str(error.as_diagnostic()) == dedent(
            """\
            axiom badAxiom : constType
                             ^^^^^^^^^
                             has type
                               Type → Type
                             but is expected to be a Sort (Type or Prop)""",
        )

    def test_binder_type_with_non_sort_definition_raises(self):
        """
        A binder type must be a Sort (Type or Prop), not a function type.
        """
        constType_decl = Name.simple("constType").definition(
            type=arrow(TYPE, TYPE),
            value=fun(a.binder(type=TYPE))(TYPE),
        )
        env = Environment.having([constType_decl])

        bad_forall = Name.simple("forallSortBad").definition(
            type=arrow(constType_decl.const(), PROP),
            value=PROP,
        )

        error = env.check_decl(bad_forall)
        assert error is not None


class TestApp(object):
    def test_apply_const_definition(self):
        # def T : Type := Nat → Nat
        fn_type = T.definition(type=TYPE, value=arrow(NAT, NAT))

        # def apply : T → Nat → Nat := fun f x ↦ f x
        apply = Name.simple("apply").definition(
            type=arrow(T.const(), NAT, NAT),
            value=fun(f.binder(type=T.const()), x.binder(type=NAT))(b1.app(b0)),
        )

        env = Environment.having([NAT.name.inductive(type=TYPE), fn_type, apply])
        assert list(env.type_check()) == []


class TestInductive(object):
    def test_with_param(self):
        alpha_fv = Name.simple("α").binder(type=TYPE).fvar()
        a_fv = a.binder(type=alpha_fv).fvar()
        Eq = Name.simple("Eq")
        refl_ctor = Eq.child("refl").constructor(
            type=forall(alpha_fv, a_fv)(Eq.app(alpha_fv, a_fv, a_fv)),
            num_params=1,
        )
        Eq_decl = Eq.inductive(
            type=forall(alpha_fv)(arrow(alpha_fv, alpha_fv, PROP)),
            constructors=[refl_ctor],
            num_params=1,
            num_indices=2,
            is_impredicative=True,
            has_large_elim=False,
        )

        env = Environment.having([Eq_decl])
        assert list(env.type_check()) == []

    def test_too_few_params(self):
        """Rejects an inductive claiming more params than its type has binders."""
        decl = Name.simple("Foo").inductive(type=arrow(PROP, PROP), num_params=2)
        env = Environment.having([decl])
        assert list(env.type_check()) != []

    def test_non_sort_result(self):
        """Rejects an inductive whose result type is not a Sort."""
        aType = Name.simple("aType").axiom(type=TYPE)
        decl = Name.simple("Foo").inductive(type=aType.const())
        env = Environment.having([decl, aType])
        assert list(env.type_check()) != []


class TestTypeError(object):
    def test_with_name(self):
        invalid = Name.simple("foo").definition(type=PROP, value=TYPE)

        error = Environment.EMPTY.check_decl(invalid)
        assert str(error) == (
            "def foo : Prop :=\n"
            "  Type\n"
            "has type\n"
            "  Type 1\n"
            "but is expected to have type\n"
            "  Prop"
        )

    def test_anonymous(self):
        invalid = Name.ANONYMOUS.definition(type=PROP, value=TYPE)

        error = Environment.EMPTY.check_decl(invalid)
        assert str(error) == (
            "def [anonymous] : Prop :=\n"
            "  Type\n"
            "has type\n"
            "  Type 1\n"
            "but is expected to have type\n"
            "  Prop"
        )

    def test_constructor_too_few_param_binders(self):
        """Rejects a constructor claiming more params than its type has binders."""
        ind_name = Name.simple("Ind")
        ctor = ind_name.child("mk").constructor(
            type=ind_name.const(), num_params=1,
        )
        ind = ind_name.structure(type=arrow(PROP, TYPE), constructor=ctor)
        env = Environment.having([ind])
        errors = list(env.type_check())
        assert isinstance(errors[0], InvalidConstructorResult)

    def test_constructor_result_head_not_const(self):
        """Rejects a constructor whose result type head is not a constant."""
        ind_name = Name.simple("Ind")
        # mk : (x : Prop) → x   (result head is a variable, not Ind)
        ctor = ind_name.child("mk").constructor(
            type=forall(x.binder(type=PROP))(b0), num_params=1,
        )
        ind = ind_name.structure(type=arrow(PROP, TYPE), constructor=ctor)
        env = Environment.having([ind])
        errors = list(env.type_check())
        assert isinstance(errors[0], InvalidConstructorResult)

    def test_constructor_result_head_wrong_inductive(self):
        """Rejects a constructor whose result type names a different inductive."""
        ind_name = Name.simple("Ind")
        other_name = Name.simple("Other")
        # mk : (x : Prop) → Other x   (wrong inductive name)
        ctor = ind_name.child("mk").constructor(
            type=forall(x.binder(type=PROP))(other_name.app(b0)), num_params=1,
        )
        other = other_name.inductive(type=arrow(PROP, TYPE), num_params=1)
        ind = ind_name.structure(type=arrow(PROP, TYPE), constructor=ctor)
        env = Environment.having([other, ind])
        errors = list(env.type_check())
        assert isinstance(errors[0], InvalidConstructorResult)

    def test_mutual_block_member_constructors_validate(self):
        """Every member of a mutual block validates its own constructors.

        The members share one ``all`` list, so validating against
        ``all[0]`` instead of each member's own name rejects every
        member but the first (the `Lean.Compiler.LCNF.Code` family in
        the Mathlib export).
        """
        A = Name.simple("A")
        B = Name.simple("B")
        a_ctor = A.child("mk").constructor(type=A.const())
        b_ctor = B.child("mk").constructor(type=B.const())
        a_decl = A.inductive(type=TYPE, constructors=[a_ctor], all=[A, B])
        b_decl = B.inductive(type=TYPE, constructors=[b_ctor], all=[A, B])
        env = Environment.having([a_decl, b_decl])
        assert list(env.type_check()) == []

    def test_mutual_block_member_still_rejects_wrong_head(self):
        """A block member's constructor must still name *that* member."""
        A = Name.simple("A")
        B = Name.simple("B")
        a_ctor = A.child("mk").constructor(type=A.const())
        # B's constructor wrongly returns A.
        b_ctor = B.child("mk").constructor(type=A.const())
        a_decl = A.inductive(type=TYPE, constructors=[a_ctor], all=[A, B])
        b_decl = B.inductive(type=TYPE, constructors=[b_ctor], all=[A, B])
        env = Environment.having([a_decl, b_decl])
        errors = list(env.type_check())
        assert [each.__class__ for each in errors] == [
            InvalidConstructorResult,
            InvalidConstructorResult,
        ]

    def test_constructor_result_too_few_args(self):
        """Rejects a constructor whose result type applies too few arguments."""
        ind_name = Name.simple("Ind")
        # mk : (x : Prop) → Ind   (missing the param argument)
        ctor = ind_name.child("mk").constructor(
            type=arrow(PROP, ind_name.const()), num_params=1,
        )
        ind = ind_name.structure(type=arrow(PROP, TYPE), constructor=ctor)
        env = Environment.having([ind])
        errors = list(env.type_check())
        assert isinstance(errors[0], InvalidConstructorResult)

    def test_constructor_params_must_match_inductive_params(self):
        """Constructor result must apply the inductive to its parameter variables."""
        aProp = Name.simple("aProp").axiom(type=PROP)
        ind_name = Name.simple("Ind")
        # mk : (x : Prop) → Ind aProp   (wrong: should be Ind x)
        ctor = ind_name.child("mk").constructor(
            type=arrow(PROP, ind_name.app(aProp.const())), num_params=1,
        )
        ind = ind_name.structure(type=arrow(PROP, TYPE), constructor=ctor)
        env = Environment.having([aProp, ind])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidConstructorResult)
        assert errors[0].name == ind_name

    def test_constructor_result_wrong_level_with_zero_params(self):
        """Rejects wrong universe levels even when the constructor has no term params."""
        u = Name.simple("u")
        v = Name.simple("v")
        ind_name = Name.simple("Foo")
        # mk.{u} : Foo.{v}   (wrong: should be Foo.{u})
        ctor = ind_name.child("mk").constructor(
            type=ind_name.const(levels=[v.level()]), levels=[u],
        )
        ind = ind_name.structure(
            type=Sort(u.level().succ()), constructor=ctor, levels=[u],
        )
        env = Environment.having([ind])
        errors = list(env.type_check())
        assert isinstance(errors[0], InvalidConstructorResult)

    def test_constructor_result_level_params_must_match(self):
        """Rejects a constructor whose result type swaps the inductive's level params."""
        u1, u2 = Name.simple("u1"), Name.simple("u2")
        ind_name = Name.simple("Ind")
        x_fv = x.binder(type=Sort(u1.level())).fvar()
        y_fv = y.binder(type=Sort(u2.level())).fvar()
        # mk.{u1, u2} : (x : Sort u1) → (y : Sort u2) → Ind.{u2, u1} x y
        ctor = ind_name.child("mk").constructor(
            type=forall(x_fv, y_fv)(
                ind_name.const(levels=[u2.level(), u1.level()]).app(x_fv, y_fv),
            ),
            num_params=2,
            levels=[u1, u2],
        )
        ind = ind_name.structure(
            type=arrow(Sort(u1.level()), Sort(u2.level()), TYPE),
            constructor=ctor,
            levels=[u1, u2],
        )
        env = Environment.having([ind])
        errors = list(env.type_check())
        assert isinstance(errors[0], InvalidConstructorResult)

    def test_constructor_inductive_in_own_index(self):
        """Rejects a constructor whose result type has the inductive in an index."""
        ind_name = Name.simple("Ind")
        aProp = Name.simple("aProp").axiom(type=PROP)
        # mk : Ind (Ind aProp)   (inductive in its own index)
        ctor = ind_name.child("mk").constructor(
            type=ind_name.app(ind_name.app(aProp.const())),
        )
        ind = ind_name.inductive(
            type=arrow(PROP, PROP), constructors=[ctor], num_indices=1,
        )
        env = Environment.having([aProp, ind])
        errors = list(env.type_check())
        assert isinstance(errors[0], InvalidConstructorResult)

    def test_constructor_inductive_in_field_index(self):
        """Rejects a constructor whose field type has the inductive in an index."""
        ind_name = Name.simple("Ind")
        nat = NAT.name.inductive(type=TYPE)
        # mk : (x : Nat) → Ind (Ind x)  (Ind in its own index)
        ctor = ind_name.child("mk").constructor(
            type=forall(x.binder(type=NAT))(ind_name.app(ind_name.app(b0))),
        )
        ind = ind_name.inductive(
            type=arrow(NAT, TYPE), constructors=[ctor], num_indices=1,
        )
        env = Environment.having([nat, ind])
        errors = list(env.type_check())
        assert isinstance(errors[0], InvalidConstructorResult)

    def test_constructor_non_positive_occurrence(self):
        """Rejects a constructor where the inductive occurs in a negative position."""
        ind_name = Name.simple("Ind")
        # Ind : Type; mk : (Ind → Ind) → Ind   (Ind in negative position)
        ctor = ind_name.child("mk").constructor(
            type=arrow(arrow(ind_name.const(), ind_name.const()), ind_name.const()),
        )
        ind = ind_name.structure(type=TYPE, constructor=ctor)
        env = Environment.having([ind])
        errors = list(env.type_check())
        assert str(errors[0].as_diagnostic()) == (
            "inductive Ind : Type\n"
            "| mk : (Ind → Ind) → Ind\n"
            "        ^^^^^^^^^\n"
            "        arg #1 has a non-positive occurrence"
            " of the datatype being declared"
        )

    def test_constructor_non_positive_occurrence_behind_let(self):
        """Rejects a non-positive occurrence hidden behind a let expression."""
        ind_name = Name.simple("Ind")
        ind_const = ind_name.const()
        # The field type is: let T := Ind → Ind in T
        # which whnf-reduces to Ind → Ind (non-positive).
        field_type = T.let(type=TYPE, value=arrow(ind_const, ind_const), body=b0)
        ctor = ind_name.child("mk").constructor(type=arrow(field_type, ind_const))
        ind = ind_name.structure(type=TYPE, constructor=ctor)
        env = Environment.having([ind])
        errors = list(env.type_check())
        assert isinstance(errors[0], NonPositiveOccurrence)

    def test_constructor_field_universe_too_high(self):
        """Rejects a constructor whose field lives in a universe above the inductive."""
        ind_name = Name.simple("Ind")
        # Ind : Type  (Sort 1); mk : Type → Ind  (field Type has sort Sort 2)
        ctor = ind_name.child("mk").constructor(type=arrow(TYPE, ind_name.const()))
        ind = ind_name.structure(type=TYPE, constructor=ctor)
        env = Environment.having([ind])
        errors = list(env.type_check())
        assert str(errors[0].as_diagnostic()) == (
            "inductive Ind : Type\n"
            "| mk : Type → Ind\n"
            "       ^^^^^^^^^^\n"
            "       has field of type\n"
            "         Type\n"
            "       at universe level 2,"
            " but the inductive is at universe level 1"
        )

    def test_constructor_num_fields_mismatch(self):
        """Rejects a constructor whose num_fields doesn't match its type's binders."""
        nat = NAT.name.inductive(type=TYPE)
        ind_name = Name.simple("Ind")
        # mk : Nat → Nat → Ind   (2 fields in the type, declares 1)
        ctor = ind_name.child("mk").constructor(
            type=arrow(NAT, NAT, ind_name.const()), num_fields=1,
        )
        ind = ind_name.structure(type=TYPE, constructor=ctor)
        env = Environment.having([nat, ind])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], ConstructorFieldCountMismatch)
        assert str(errors[0].as_diagnostic()) == (
            "inductive Ind : Type\n"
            "| mk : Nat → Nat → Ind\n"
            "       ^^^^^^^^^^^^^^^\n"
            "       constructor declares 1 field but type has 2"
        )

    def test_constructor_num_fields_mismatch_with_params(self):
        """The diagnostic highlights the fields, not the params."""
        nat = NAT.name.inductive(type=TYPE)
        ind_name = Name.simple("Ind")
        # mk : (α : Type) → Nat → Nat → Ind α   (2 fields, declares 3)
        alpha_fv = Name.simple("α").binder(type=TYPE).fvar()
        ctor = ind_name.child("mk").constructor(
            type=forall(alpha_fv)(arrow(NAT, NAT, ind_name.app(alpha_fv))),
            num_params=1,
            num_fields=3,
        )
        ind = ind_name.structure(type=arrow(TYPE, TYPE), constructor=ctor)
        env = Environment.having([nat, ind])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], ConstructorFieldCountMismatch)
        assert str(errors[0].as_diagnostic()) == (
            "inductive Ind : Type → Type\n"
            "| mk : (α : Type) → Nat → Nat → Ind α\n"
            "       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^\n"
            "       constructor declares 3 fields but type has 2"
        )

    def test_prop_inductive_allows_type_field(self):
        """Impredicative Prop inductives are exempt from the universe level check."""
        ind_name = Name.simple("Ind")
        ctor = ind_name.child("mk").constructor(type=arrow(TYPE, ind_name.const()))
        ind = ind_name.structure(
            type=PROP,
            constructor=ctor,
            is_impredicative=True,
            has_projections=False,
            has_eta=False,
            has_large_elim=False,
        )
        env = Environment.having([ind])
        assert list(env.type_check()) == []

    def test_inductive_type_must_be_sort(self):
        fnType = Name.simple("fnType").definition(
            type=arrow(TYPE, TYPE),
            value=fun(x.binder(type=TYPE))(b0),
        )
        bad_inductive = Name.simple("BadInd").inductive(type=fnType.const())

        env = Environment.having([fnType, bad_inductive])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert str(errors[0]) == (
            "inductive BadInd : fnType\n"
            "has type\n"
            "  Type → Type\n"
            "but is expected to be a Sort (Type or Prop)"
        )

    def test_unattached_constructor_rejected(self):
        """A constructor not listed by its parent inductive cannot pass."""
        False_ = Name.simple("False")
        ind = False_.inductive(type=PROP, constructors=[])
        rogue = False_.child("mk").constructor(type=False_.const())
        env = Environment.having([ind, rogue])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidConstructorResult)
        assert errors[0].name == rogue.name

    def test_unattached_constructor_in_mutual_export_rejected(self):
        """An extra constructor record in a mutual inductive line fails."""
        from rpylean import parser
        env = parser.from_str(
            """
            {"in":1,"str":{"pre":0,"str":"A"}}
            {"in":2,"str":{"pre":0,"str":"B"}}
            {"in":3,"str":{"pre":0,"str":"Rogue"}}
            {"ie":0,"sort":0}
            {"const":{"name":1,"us":[]},"ie":1}
            {"inductive":{"ctors":[{"cidx":0,"induct":3,"isUnsafe":false,"levelParams":[],"name":3,"numFields":0,"numParams":0,"type":1}],"recs":[],"types":[{"all":[1,2],"ctors":[],"hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0},{"all":[1,2],"ctors":[],"hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
            """,
        ).finish()
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidConstructorResult)
        assert errors[0].name == Name.simple("Rogue")

    def test_constructor_num_params_mismatch_rejected(self):
        """A constructor claiming fewer params than its inductive is rejected."""
        Ind = Name.simple("Ind")
        mk = Ind.child("mk").constructor(
            type=forall(x.binder(type=PROP))(Ind.app(b0)),
            num_params=0,
            num_fields=1,
        )
        ind = Ind.inductive(type=arrow(PROP, TYPE), constructors=[mk], num_params=1)
        env = Environment.having([ind])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidConstructorResult)

    def test_inductive_non_sort_param_binder_rejected(self):
        """An inductive whose parameter domain is not a Sort is rejected."""
        Nat_decl = NAT.name.inductive(type=TYPE)
        zero = NAT_ZERO.name.axiom(type=NAT)
        Bad = Name.simple("Bad").inductive(
            type=arrow(zero.const(), PROP), num_params=1,
        )
        env = Environment.having([Nat_decl, zero, Bad])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], NotASort)

    def test_inductive_self_reference_in_type_rejected(self):
        """An inductive's own type may not mention the inductive itself."""
        Self = Name.simple("Self")
        decl = Self.inductive(type=arrow(Self.const(), PROP), num_params=1)
        env = Environment.having([decl])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], NotYetDeclared)

    def test_safe_inductive_unsafe_reference_in_type_rejected(self):
        """A safe inductive may not mention an unsafe constant in its type."""
        secret = Name.simple("secret").axiom(type=TYPE, is_unsafe=True)
        Leak = Name.simple("Leak").inductive(
            type=arrow(secret.const(), PROP), num_params=1,
        )
        env = Environment.having([secret, Leak])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)

    def test_constructor_ill_typed_result_index_rejected(self):
        """A constructor whose result index has the wrong type is rejected."""
        Nat_decl = NAT.name.inductive(type=TYPE)
        Bool_decl = BOOL.name.axiom(type=TYPE)
        btrue = BOOL_TRUE.name.axiom(type=BOOL)
        Vec = Name.simple("Vec")
        mk = Vec.child("mk").constructor(type=Vec.app(btrue.const()))
        ind = Vec.inductive(
            type=arrow(NAT, PROP), constructors=[mk], num_indices=1,
        )
        env = Environment.having([Nat_decl, Bool_decl, btrue, ind])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], TypeMismatch)

    def test_constructor_referencing_sibling_constructor_rejected(self):
        """Constructors of a block are not in scope inside constructor types."""
        A = Name.simple("A")
        c0 = A.child("a").constructor(type=A.const())
        c1 = A.child("b").constructor(type=arrow(c0.const(), A.const()), cidx=1)
        ind = A.inductive(type=TYPE, constructors=[c0, c1])
        env = Environment.having([ind])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], NotYetDeclared)

    def test_mutual_block_param_type_mismatch_rejected(self):
        """Members of a mutual block must agree on parameter binder types."""
        Nat_decl = NAT.name.inductive(type=TYPE)
        A = Name.simple("A")
        B = Name.simple("B")
        a_decl = A.inductive(type=arrow(NAT, TYPE), num_params=1, all=[A, B])
        b_decl = B.inductive(type=arrow(PROP, TYPE), num_params=1, all=[A, B])
        env = Environment.having([Nat_decl, a_decl, b_decl])
        errors = list(env.type_check())
        assert [each.__class__ for each in errors] == [
            InvalidInductive,
            InvalidInductive,
        ]


class TestRecursorRuleShape(object):
    """`Recursor.type_check`'s shape-level validation: rule count,
    ctor membership, and `num_fields` consistency."""

    def _build_unit_ind(self):
        """A trivial 1-ctor inductive `U` with `U.mk : U`."""
        U = Name.simple("U")
        mk = U.child("mk").constructor(
            type=U.const(), num_params=0, num_fields=0,
        )
        ind = U.inductive(type=TYPE, constructors=[mk])
        return U, mk, ind

    def _motive(self, ind_name):
        u = Name.simple("u").as_level_param()
        return Name.simple("motive").binder(
            type=forall(x.binder(type=ind_name.const()))(Sort(u)),
        )

    def _rec_type(self, ind_name):
        """The recursor type of a 0-param 0-index inductive with one
        field-less constructor `mk`:
        ``Π (motive : I → Sort u) (mk : motive I.mk) (t : I), motive t``."""
        return forall(
            self._motive(ind_name),
            Name.simple("mk").binder(
                type=b0.app(ind_name.child("mk").const()),
            ),
            Name.simple("t").binder(type=ind_name.const()),
        )(BVar(2).app(b0))

    def test_rule_count_mismatch_rejected(self):
        from rpylean.exceptions import InvalidRecursorRule
        U, mk, ind = self._build_unit_ind()
        # Recursor with zero rules but inductive has one ctor.
        bad_rec = U.child("rec").recursor(
            type=self._rec_type(U), num_minors=1, rules=[], all=[U],
        )
        env = Environment.having([ind, mk, bad_rec])
        errors = list(env.type_check([bad_rec]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidRecursorRule)

    def test_rule_for_unknown_ctor_rejected(self):
        from rpylean.exceptions import InvalidRecursorRule
        from rpylean.objects import RecRule
        U, mk, ind = self._build_unit_ind()
        ghost = Name.of(["U", "ghost"])
        bad_rec = U.child("rec").recursor(
            type=self._rec_type(U),
            num_minors=1,
            rules=[RecRule(ctor_name=ghost, num_fields=0, rhs=U.const())],
            all=[U],
        )
        env = Environment.having([ind, mk, bad_rec])
        errors = list(env.type_check([bad_rec]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidRecursorRule)

    def test_rule_nfields_mismatch_rejected(self):
        from rpylean.exceptions import InvalidRecursorRule
        from rpylean.objects import RecRule
        U, mk, ind = self._build_unit_ind()
        # mk has 0 fields, but the rule claims 1.
        bad_rec = U.child("rec").recursor(
            type=self._rec_type(U),
            num_minors=1,
            rules=[RecRule(ctor_name=mk.name, num_fields=1, rhs=U.const())],
            all=[U],
        )
        env = Environment.having([ind, mk, bad_rec])
        errors = list(env.type_check([bad_rec]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidRecursorRule)

    def test_motive_count_mismatch_rejected(self):
        """The tutorial `BogusRecursor` shape: `num_motives = 0` (a
        count the kernel never generates) used to dodge every
        count-gated rule check, letting a recursor whose declared type
        is `False` through."""
        from rpylean.exceptions import InvalidRecursorRule
        U, mk, ind = self._build_unit_ind()
        bad_rec = U.child("rec").recursor(
            type=self._rec_type(U), num_motives=0, rules=[], all=[U],
        )
        env = Environment.having([ind, mk, bad_rec])
        errors = list(env.type_check([bad_rec]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidRecursorRule)

    def test_non_telescope_type_rejected(self):
        """A recursor whose declared type is an arbitrary proposition
        (not the motive-headed Pi telescope the kernel generates) is a
        lie regardless of how plausible its counts and rules look."""
        from rpylean.exceptions import InvalidRecursorRule
        from rpylean.objects import RecRule
        U, mk, ind = self._build_unit_ind()
        motive_binder = Name.simple("motive").binder(type=TYPE)
        minor_binder = Name.simple("minor_mk").binder(type=U.const())
        rhs = fun(motive_binder, minor_binder)(b0)
        bad_rec = U.child("rec").recursor(
            type=U.const(),
            num_motives=1,
            num_minors=1,
            rules=[RecRule(ctor_name=mk.name, num_fields=0, rhs=rhs)],
            all=[U],
        )
        env = Environment.having([ind, mk, bad_rec])
        errors = list(env.type_check([bad_rec]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidRecursorRule)

    def test_well_shaped_rule_accepted(self):
        from rpylean.objects import RecRule
        U, mk, ind = self._build_unit_ind()
        good_rhs = fun(
            self._motive(U),
            Name.simple("mk").binder(type=b0.app(mk.name.const())),
        )(b0)
        good_rec = U.child("rec").recursor(
            type=self._rec_type(U),
            num_motives=1,
            num_minors=1,
            rules=[RecRule(ctor_name=mk.name, num_fields=0, rhs=good_rhs)],
            all=[U],
            levels=[Name.simple("u")],
        )
        env = Environment.having([ind, mk, good_rec])
        errors = list(env.type_check([good_rec]))
        assert errors == []

    def test_rhs_head_uses_wrong_minor_rejected(self):
        """The arena `nat-rec-rules` shape: rule has correct count/
        ctor/nfields but its body returns the wrong minor (Nat.succ's
        rule returns `zero_case` instead of `succ_case`)."""
        from rpylean.exceptions import InvalidRecursorRule
        from rpylean.objects import RecRule
        # Two-ctor inductive, recursor with num_minors=2.
        B = Name.simple("B")
        ff = B.child("false").constructor(
            type=B.const(), num_params=0, num_fields=0,
        )
        tt = B.child("true").constructor(
            type=B.const(), num_params=0, num_fields=0, cidx=1,
        )
        ind = B.inductive(type=PROP, constructors=[ff, tt], has_large_elim=False)
        motive_binder = Name.simple("motive").binder(type=PROP)
        m_false = Name.simple("m_false").binder(type=B.const())
        m_true = Name.simple("m_true").binder(type=B.const())
        # The rule for `B.true` (ctor_idx=1) should return `m_true`
        # (bvar 0). Build it returning `m_false` (bvar 1) instead.
        bad_rhs = fun(motive_binder, m_false, m_true)(b1)
        good_false_rhs = fun(motive_binder, m_false, m_true)(b1)
        bad_rec = B.child("rec").recursor(
            type=B.const(),
            num_motives=1,
            num_minors=2,
            rules=[
                RecRule(ctor_name=ff.name, num_fields=0,
                          rhs=good_false_rhs),
                RecRule(ctor_name=tt.name, num_fields=0, rhs=bad_rhs),
            ],
            all=[B],
        )
        env = Environment.having([ind, ff, tt, bad_rec])
        errors = list(env.type_check([bad_rec]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidRecursorRule)

    def test_rule_wrong_constructor_argument_rejected(self):
        """Arena `rec-rule-wrong-arg`: right minor applied to wrong value."""
        W = Name.simple("W")
        mk = W.child("mk").constructor(
            type=forall(Name.simple("b").binder(type=BOOL))(W.const()),
            num_fields=1,
        )
        ind = W.inductive(type=TYPE, constructors=[mk])
        u = Name.simple("u")
        motive = Name.simple("motive").binder(
            type=forall(x.binder(type=W.const()))(u.level().sort()),
        )
        minor = Name.simple("minor").binder(
            type=forall(Name.simple("b").binder(type=BOOL))(
                b1.app(mk.name.const().app(b0)),
            ),
        )
        major = Name.simple("w").binder(type=W.const())
        rec_type = forall(motive, minor, major)(BVar(2).app(b0))
        wrong_rhs = fun(
            motive, minor, Name.simple("b").binder(type=BOOL),
        )(b1.app(BOOL_TRUE))
        rec = W.child("rec").recursor(
            type=rec_type,
            num_minors=1,
            rules=[RecRule(mk.name, 1, wrong_rhs)],
            all=[W],
            levels=[u],
        )
        env = Environment.having([
            BOOL.name.axiom(type=TYPE), BOOL_TRUE.name.axiom(type=BOOL),
            ind, mk, rec,
        ])
        errors = list(env.type_check([rec]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidRecursorRule)

    def test_forged_minor_binder_cannot_hide_wrong_argument(self):
        """Forged Prop minor binders (even on both rec.type and rule.rhs)
        cannot make a wrong argument pass via proof irrelevance."""
        True_ = Name.simple("True")
        W = Name.simple("ProofW")
        mk = W.child("mk").constructor(
            type=forall(Name.simple("b").binder(type=BOOL))(W.const()),
            num_fields=1,
        )
        ind = W.inductive(type=TYPE, constructors=[mk])
        u = Name.simple("u")
        motive = Name.simple("motive").binder(
            type=forall(x.binder(type=W.const()))(u.level().sort()),
        )
        forged_minor = Name.simple("minor").binder(
            type=forall(Name.simple("b").binder(type=BOOL))(
                True_.const(),
            ),
        )
        major = Name.simple("w").binder(type=W.const())
        forged_rec_type = forall(motive, forged_minor, major)(
            BVar(2).app(b0),
        )
        wrong_rhs = fun(
            motive, forged_minor, Name.simple("b").binder(type=BOOL),
        )(b1.app(BOOL_TRUE))
        rec = W.child("rec").recursor(
            type=forged_rec_type,
            num_minors=1,
            rules=[RecRule(mk.name, 1, wrong_rhs)],
            all=[W],
            levels=[u],
        )
        env = Environment.having([
            BOOL.name.axiom(type=TYPE), BOOL_TRUE.name.axiom(type=BOOL),
            True_.axiom(type=PROP), ind, mk, rec,
        ])
        errors = list(env.type_check([rec]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidRecursorRule)

    def test_direct_recursive_rule_missing_ih_rejected(self):
        """A recursive rule applying the right minor without its IH fails."""
        R = Name.simple("MissingIH")
        zero = R.child("zero").constructor(type=R.const(), cidx=0)
        succ = R.child("succ").constructor(
            type=forall(Name.simple("n").binder(type=R.const()))(R.const()),
            num_fields=1,
            cidx=1,
        )
        ind = R.inductive(
            type=TYPE, constructors=[zero, succ], is_recursive=True,
        )
        u = Name.simple("u")
        motive = Name.simple("motive").binder(
            type=forall(x.binder(type=R.const()))(u.level().sort()),
        )
        zminor = Name.simple("z").binder(type=b0.app(zero.name.const()))
        sminor = Name.simple("s").binder(
            type=forall(
                Name.simple("n").binder(type=R.const()),
                Name.simple("ih").binder(type=BVar(2).app(b0)),
            )(BVar(3).app(succ.name.const().app(b1))),
        )
        major = Name.simple("r").binder(type=R.const())
        rec_type = forall(motive, zminor, sminor, major)(BVar(3).app(b0))
        zero_rhs = fun(motive, zminor, sminor)(b1)
        missing_ih_rhs = fun(
            motive, zminor, sminor, Name.simple("n").binder(type=R.const()),
        )(b1.app(b0))
        rec = R.child("rec").recursor(
            type=rec_type,
            num_minors=2,
            rules=[
                RecRule(zero.name, 0, zero_rhs),
                RecRule(succ.name, 1, missing_ih_rhs),
            ],
            all=[R],
            levels=[u],
        )
        env = Environment.having([ind, zero, succ, rec])
        errors = list(env.type_check([rec]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidRecursorRule)


class TestDiagnosticTokens(object):
    def test_type_error_diagnostic(self):
        invalid = Name.simple("foo").definition(type=PROP, value=TYPE)
        error = Environment.EMPTY.check_decl(invalid)

        assert str(error.as_diagnostic()) == dedent(
            """\
            def foo : Prop :=
              Type
              ^^^^
              has type
                Type 1
              but is expected to have type
                Prop""",
        )

    def test_not_a_sort_diagnostic(self):
        constType = Name.simple("constType").definition(
            type=arrow(TYPE, TYPE),
            value=fun(x.binder(type=TYPE))(b0),
        )
        env = Environment.having([constType])
        nonTypeType = Name.simple("nonTypeType").definition(
            type=constType.const(), value=PROP
        )
        error = env.check_decl(nonTypeType)

        assert str(error.as_diagnostic()) == dedent(
            """\
            def nonTypeType : constType :=
                              ^^^^^^^^^
                              has type
                                Type → Type
                              but is expected to be a Sort (Type or Prop)""",
        )

    def test_raised_not_a_sort_diagnostic(self):
        """NotASort raised during inference still gets carets."""
        bad = Name.simple("bad").definition(
            type=PROP,
            value=forall(x.binder(type=PROP))(
                forall(y.binder(type=b0))(forall(a.binder(type=b0))(b1)),
            ),
        )
        error = Environment.EMPTY.check_decl(bad)

        assert str(error.as_diagnostic()) == dedent(
            """\
            def bad : Prop :=
              (x : Prop) → (y : x) → y → y
                                     ^
                                     has type
                                       x
                                     but is expected to be a Sort (Type or Prop)""",
        )

    def test_not_a_prop_diagnostic(self):
        non_prop_value = forall(x.binder(type=PROP))(BVar(0))
        invalid = Name.simple("nonPropThm").theorem(type=PROP, value=non_prop_value)
        error = Environment.EMPTY.check_decl(invalid)

        assert str(error.as_diagnostic()) == dedent(
            """\
            theorem nonPropThm : Prop :=
                                 ^^^^
                                 has sort
                                   Type
                                 but the type of a theorem must be a proposition (Prop)""",
        )

    def test_type_error_message_prose_uses_message_token(self):
        invalid = Name.simple("foo").definition(type=PROP, value=TYPE)
        error = Environment.EMPTY.check_decl(invalid)
        message = error.as_diagnostic().message
        prose = [(tag, text) for tag, text in message if "has type" in text]
        assert prose == [MESSAGE.emit("\nhas type\n  ")]


class TestInvalidDeclaration(object):
    def test_not_a_structure_diagnostic(self):
        N = Name.simple("N")
        zero_decl = N.child("zero").constructor(type=N.const())
        succ_decl = N.child("succ").constructor(type=arrow(N.const(), N.const()), cidx=1)
        N_decl = N.inductive(
            type=TYPE,
            constructors=[zero_decl, succ_decl],
            is_recursive=True,
        )
        bad = Name.simple("bad").definition(
            type=N.const(),
            value=fun(x.binder(type=N.const()))(N_decl.proj(0, b0)),
        )
        env = Environment.having([N_decl, bad])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert str(errors[0].as_diagnostic()) == dedent(
            """\
            def bad : N :=
              fun x ↦ x.0
                      ^^^
                      N does not support projections""",
        )

    def test_invalid_projection_out_of_bounds_diagnostic(self):
        Foo = Name.simple("Foo")
        mk_decl = Foo.child("mk").constructor(type=arrow(PROP, Foo.const()))
        Foo_decl = Foo.structure(type=TYPE, constructor=mk_decl)
        p = Name.simple("p").axiom(type=PROP)
        bad = Name.simple("bad").definition(
            type=PROP,
            value=Foo_decl.proj(3, mk_decl.app(p.const())),
        )
        env = Environment.having([Foo_decl, p, bad])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert str(errors[0].as_diagnostic()) == dedent(
            """\
            def bad : Prop :=
              (Foo.mk p).3
              ^^^^^^^^^^^^
              Foo has only 1 field""",
        )

    def test_nested_lambda_projection_is_marked(self):
        """A projection inside nested lambdas is marked exactly."""
        z = Name.simple("z")
        And = Name.simple("And")
        a_fv = a.binder(type=PROP).fvar()
        x_fv = x.binder(type=PROP).fvar()
        intro_decl = And.child("intro").constructor(
            type=forall(
                a_fv, x_fv,
                Name.simple("left").binder(type=a_fv),
                Name.simple("right").binder(type=x_fv),
            )(And.app(a_fv, x_fv)),
            num_params=2,
        )
        And_decl = And.structure(type=arrow(PROP, PROP, PROP), constructor=intro_decl)
        # z's binder type refers to both outer binders, so instantiation
        # copies the inner lambda and its binder, breaking fvar identity.
        bad = Name.simple("bad").definition(
            type=PROP,
            value=fun(
                a.binder(type=PROP),
                x.binder(type=PROP),
                z.binder(type=And.app(b1, b0)),
            )(And_decl.proj(2, b0)),
        )
        env = Environment.having([And_decl, bad])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert str(errors[0].as_diagnostic()) == dedent(
            """\
            def bad : Prop :=
              fun a x z ↦ z.2
                          ^^^
                          And has only 2 fields""",
        )

    def test_unknown_structure_diagnostic(self):
        Foo = Name.simple("Foo")
        bar_decl = Name.simple("Bar").axiom(type=TYPE)
        bad = Name.simple("bad").definition(
            type=PROP,
            value=Foo.proj(0, bar_decl.const()),
        )
        env = Environment.having([bar_decl, bad])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert str(errors[0].as_diagnostic()) == dedent(
            """\
            def bad : Prop :=
              Bar.0
              ^^^^^
              unknown structure Foo""",
        )

    def test_proj_of_prop_with_ill_typed_ctor_arg_rejected(self):
        """
        ``(Wrapper.mk True.intro).p`` is a "proof" of ``False`` only if the
        kernel skips checking ``Wrapper.mk``'s argument types: ``mk`` expects
        a ``False``, so passing ``True.intro : True`` must be rejected during
        application inference, before the projection ever reads back ``False``.

        See lean-kernel-arena's ``tests/proj-of-prop.lean``.
        """
        Wrapper = Name.simple("Wrapper")
        p = Name.simple("p")
        True_ = Name.simple("True")
        False_ = Name.simple("False")

        False_decl = False_.inductive(type=PROP)
        true_intro_decl = True_.child("intro").constructor(type=True_.const())
        True_decl = True_.structure(type=PROP, constructor=true_intro_decl)
        wrapper_mk_decl = Wrapper.child("mk").constructor(
            type=forall(p.binder(type=False_.const()))(Wrapper.const()),
        )
        Wrapper_decl = Wrapper.structure(type=PROP, constructor=wrapper_mk_decl)
        bad_decl = Name.simple("badFalse").theorem(
            type=False_.const(),
            value=Wrapper_decl.proj(0, wrapper_mk_decl.app(true_intro_decl.const())),
        )

        env = Environment.having([False_decl, True_decl, Wrapper_decl, bad_decl])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], TypeMismatch)
        assert errors[0].expected_type == False_.const()
        assert errors[0].inferred_type == True_.const()
        assert str(errors[0].as_diagnostic()) == dedent(
            """\
            theorem badFalse : False :=
              (Wrapper.mk True.intro).p
                          ^^^^^^^^^^
                          has type
                            True
                          but is expected to have type
                            False""",
        )

    def test_not_a_function_diagnostic(self):
        """Applying a non-function term must be rejected with a clear error."""
        Nat_decl = NAT.name.inductive(type=TYPE)
        n = Name.simple("n").axiom(type=NAT)
        bad = Name.simple("bad").definition(
            type=NAT,
            value=n.app(n.const()),
        )
        env = Environment.having([Nat_decl, n, bad])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], NotAFunction)
        assert errors[0].inferred_type == NAT
        assert str(errors[0].as_diagnostic()) == dedent(
            """\
            def bad : Nat :=
              n n
              ^
              function expected, term has type
                Nat""",
        )


def test_printer():
    good = Name.simple("GoodDef").definition(type=TYPE, value=PROP)
    env = Environment.having([good])

    events = []

    class RecordingPrinter(object):
        def before(self, env, decl):
            events.append(("before", env, decl))

        def after(self, env, decl, result):
            events.append(("after", env, decl, result.error))

    list(env.type_check(printer=RecordingPrinter()))
    assert events == [("before", env, good), ("after", env, good, None)]


class TestCheckResult(object):
    def test_success_has_no_error(self):
        decl = Name.simple("Good").definition(type=TYPE, value=PROP)
        env = Environment.having([decl])

        result = env.type_check_one(decl)
        assert result.error is None
        assert result.elapsed >= 0.0
        assert result.gc_elapsed >= 0.0
        assert result.bytes_allocated >= 0

    def test_failure_carries_error(self):
        bad = Name.simple("Bad").definition(type=PROP, value=PROP)
        env = Environment.having([bad])

        result = env.type_check_one(bad)
        assert result.error is not None


class TestNotRPython:
    """
    Environment behavior which isn't RPython, it's just for dev convenience.

    May as well check it works though.
    """

    def test_getitem_simple(self):
        Foo = Name.simple("Foo").definition(type=TYPE, value=PROP)
        env = Environment.having([Foo])
        assert env["Foo"] is Foo

    def test_getitem_multipart(self):
        bar = Name.of(["Foo", "bar"]).definition(type=TYPE, value=PROP)
        env = Environment.having([bar])
        assert env["Foo.bar"] is bar

    def test_getitem_name(self):
        Foobar = Name.of(["Foo.bar"])
        decl = Foobar.definition(type=TYPE, value=PROP)
        env = Environment.having([decl])
        assert env[Foobar] is decl

    def test_getitem_no_such_declaration(self):
        with pytest.raises(KeyError):
            Environment.EMPTY["DoesNotExist"]


class TestRecursorRuleValidation(object):
    """
    Recursor rules provided in the export data must be validated against
    independently constructed rules.

    A checker that compares the imported rules against themselves (instead of
    against independently constructed ones) will accept arbitrary recursor
    reduction behavior, leading to inconsistency.

    See https://arena.lean-lang.org/checker/official-nightly/#test-nat-rec-rules
    """

    def test_wrong_succ_rec_rule_proves_false(self):
        """
        Nat with a wrong Nat.rec succ rule that always returns h_zero
        (ignoring the induction hypothesis) should be rejected.

        The exploit works because rpylean has native nat kernel extensions
        (Nat.beq) that compute correctly for concrete NatLit values,
        but symbolic arguments fall back to the wrong Nat.rec rules.

        With correct rules:  Nat.beq 1 0 = false, motive 1 = False
        With wrong rules:    Nat.beq (succ n) 0 = true for symbolic n

        The h_succ minor (fun n ih => True.intro) type-checks because
        motive (succ n) = True (via wrong rec rule), but the overall
        proof_of_false : False type-checks because motive 1 = False
        (via native Nat.beq). This inconsistency is unsound.

        See https://arena.lean-lang.org/checker/official-nightly/#test-nat-rec-rules
        """
        # -- Names --
        Nat = NAT.name
        Nat_rec = Nat.child("rec")

        Bool = BOOL.name
        Bool_rec = Bool.child("rec")

        True_ = Name.simple("True")
        True_intro = True_.child("intro")
        False_ = Name.simple("False")

        u = Name.simple("u")
        u_level = u.level()
        n = Name.simple("n")
        t = Name.simple("t")
        x = Name.simple("x")

        # -- False and True as axioms (their recursors aren't needed) --
        false_ax = False_.axiom(type=PROP)
        true_ax = True_.axiom(type=PROP)
        true_intro_ax = True_intro.axiom(type=True_.const())

        # -- Bool (inductive, needed for Bool.rec iota reduction) --
        bool_false_ctor = BOOL_FALSE.name.constructor(type=BOOL, cidx=0)
        bool_true_ctor = BOOL_TRUE.name.constructor(type=BOOL, cidx=1)
        bool_decl = Bool.inductive(
            type=TYPE,
            constructors=[bool_false_ctor, bool_true_ctor],
        )
        [bool_rec_decl] = Environment.having([bool_decl]).recursors_for(bool_decl)

        # -- Nat (inductive with WRONG rec rule) --
        nat_zero_ctor = NAT_ZERO.name.constructor(type=NAT, cidx=0)
        nat_succ_ctor = NAT_SUCC.name.constructor(type=arrow(NAT, NAT), cidx=1)
        nat_decl = Nat.inductive(
            type=TYPE,
            constructors=[nat_zero_ctor, nat_succ_ctor],
            is_recursive=True,
        )

        nmotive = arrow(NAT, u_level.sort())
        hz_ty = BVar(0).app(NAT_ZERO)
        hs_ty = forall(
            n.binder(type=NAT),
            Name.simple("ih").binder(type=BVar(2).app(BVar(0))),
        )(BVar(3).app(NAT_SUCC.app(BVar(1))))

        nat_rec_decl = Nat_rec.recursor(
            type=forall(
                Name.simple("motive").implicit_binder(type=nmotive),
                Name.simple("hz").binder(type=hz_ty),
                Name.simple("hs").binder(type=hs_ty),
                t.binder(type=NAT),
            )(BVar(3).app(BVar(0))),
            rules=[
                # zero rule (correct): fun motive hz hs => hz
                RecRule(
                    ctor_name=NAT_ZERO.name, num_fields=0,
                    rhs=fun(
                        Name.simple("motive").binder(type=nmotive),
                        Name.simple("hz").binder(type=hz_ty),
                        Name.simple("hs").binder(type=hs_ty),
                    )(BVar(1)),
                ),
                # succ rule (WRONG): fun motive hz hs n => hz
                # Should be: fun motive hz hs n => hs n (rec motive hz hs n)
                RecRule(
                    ctor_name=NAT_SUCC.name, num_fields=1,
                    rhs=fun(
                        Name.simple("motive").binder(type=nmotive),
                        Name.simple("hz").binder(type=hz_ty),
                        Name.simple("hs").binder(type=hs_ty),
                        n.binder(type=NAT),
                    )(BVar(2)),  # hz, ignoring hs and n
                ),
            ],
            num_motives=1, num_minors=2, levels=[u],
        )

        # -- Nat.beq (definition using Nat.rec, but natively reduced) --
        # Nat.beq a b = Nat.rec (fun _ => Bool) true (fun n _ => false) a
        # Native reduction: beq 1 0 = false (correct).
        # Wrong rec rule:   beq (succ n) 0 = true (wrong).
        nat_beq_decl = NAT_BEQ.name.definition(
            type=arrow(NAT, NAT, BOOL),
            value=fun(Name.simple("a").binder(type=NAT), Name.simple("b").binder(type=NAT))(
                Nat_rec.const([LEVEL_ONE]).app(
                    fun(x.binder(type=NAT))(BOOL),
                    BOOL_TRUE,
                    fun(n.binder(type=NAT), x.binder(type=BOOL))(BOOL_FALSE),
                    BVar(1),
                ),
            ),
        )

        # -- proof_of_false --
        # motive n = Bool.rec (fun _ => Prop) False True (Nat.beq n 0)
        #   correct:  motive 0 = True,  motive 1 = False
        #   wrong:    motive (succ n) = True  (for symbolic n)
        motive_body = Bool_rec.const([LEVEL_ONE]).app(
            fun(x.binder(type=BOOL))(PROP),
            False_.const(),
            True_.const(),
            NAT_BEQ.app(BVar(0), LitNat.int(0)),
        )
        proof_motive = fun(n.binder(type=NAT))(motive_body)

        proof_of_false = Name.simple("proof_of_false").definition(
            type=False_.const(),
            value=Nat_rec.const([LEVEL_ZERO]).app(
                proof_motive,
                True_intro.const(),
                fun(
                    n.binder(type=NAT),
                    Name.simple("ih").binder(type=motive_body),
                )(True_intro.const()),
                LitNat.int(1),
            ),
        )

        env = Environment.having([
            false_ax, true_ax, true_intro_ax,
            bool_decl, bool_rec_decl,
            nat_decl, nat_rec_decl,
            nat_beq_decl,
            proof_of_false,
        ])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidRecursorRule)
        assert errors[0].name == Nat_rec


class TestAlreadyDeclared(object):
    def test_message_includes_existing_declaration(self):
        ax = Name.simple("ax").axiom(type=PROP)
        with pytest.raises(AlreadyDeclared) as exc_info:
            Environment.having([ax, ax])
        assert str(exc_info.value) == (
            "Invalid declaration ax: already declared as axiom ax : Prop"
        )


class TestDuplicateLevels(object):
    def test_message_shows_level_params(self):
        u = Name.simple("u")
        ax = Name.simple("ax").axiom(type=PROP, levels=[u, u])
        with pytest.raises(DuplicateLevels) as exc_info:
            Environment.having([ax])
        assert str(exc_info.value) == (
            "Invalid declaration ax.{u, u}: duplicate level parameter u"
        )


class TestResolver(object):
    """
    Demand-loading of declarations a `get_decl` lookup missed, via an
    installed `Resolver` — the mechanism `ffi check` uses to survive
    `each_constant`'s hash-ordered walk handing it declarations before
    their dependencies.
    """

    def test_missing_decl_is_demand_loaded(self):
        A = Name.simple("A")
        env = Environment()

        class DemandLoad(Resolver):
            requested = ()

            def resolve(self, name):
                self.requested += (name,)
                env.register_declaration(A.axiom(type=TYPE), ordered=False)

        resolver = DemandLoad()
        with using_resolver(resolver):
            error = env.check_decl(
                Name.simple("b").axiom(type=A.const()),
            )

        assert error is None
        assert resolver.requested == (A,)
        assert A in env.declarations

    def test_resolver_which_cannot_provide_the_decl(self):
        class Empty(Resolver):
            def resolve(self, name):
                pass

        with using_resolver(Empty()), pytest.raises(UnknownDeclaration):
            Environment.EMPTY.check_decl(
                Name.simple("b").axiom(type=Name.simple("A").const()),
            )

    def test_no_resolver(self):
        with pytest.raises(UnknownDeclaration):
            Environment.EMPTY.check_decl(
                Name.simple("b").axiom(type=Name.simple("A").const()),
            )

    def test_using_resolver_nests_and_restores_on_exception(self):
        class Dummy(Resolver):
            def resolve(self, name):
                pass

        r1, r2 = Dummy(), Dummy()
        assert get_resolver() is None
        with using_resolver(r1):
            assert get_resolver() is r1
            with pytest.raises(RuntimeError), using_resolver(r2):
                assert get_resolver() is r2
                raise RuntimeError("boom")
            assert get_resolver() is r1
        assert get_resolver() is None


class TestDeclarationOrder(object):
    """
    A declaration may use only constants declared before it.
    """

    def test_theorem_may_not_prove_itself(self):
        selfProof = Name.simple("selfProof")
        p = Name.simple("p").binder(type=PROP)
        thm = selfProof.theorem(type=forall(p)(b0), value=selfProof.const())
        env = Environment.having([thm])
        errors = list(env.type_check([thm]))
        assert len(errors) == 1
        assert isinstance(errors[0], NotYetDeclared)
        assert "`selfProof` is not yet declared" in str(errors[0])

    def test_later_declaration_rejected(self):
        later = Name.simple("later").axiom(type=TYPE)
        d = Name.simple("d").definition(type=TYPE, value=later.const())
        errors = list(Environment.having([d, later]).type_check([d]))
        assert len(errors) == 1
        assert isinstance(errors[0], NotYetDeclared)

    def test_earlier_declaration_accepted(self):
        earlier = Name.simple("earlier").axiom(type=TYPE)
        d = Name.simple("d").definition(type=TYPE, value=earlier.const())
        assert list(Environment.having([earlier, d]).type_check([d])) == []

    def test_unsafe_definition_may_use_itself(self):
        loop = Name.simple("loop")
        decl = loop.definition(
            type=T.const(), value=loop.const(), safety=SAFETY_UNSAFE,
        )
        env = Environment.having([T.axiom(type=TYPE), decl])
        assert list(env.type_check([decl])) == []

    def test_partial_definition_may_not_use_itself(self):
        loop = Name.simple("loop")
        decl = loop.definition(
            type=T.const(), value=loop.const(), safety=SAFETY_PARTIAL,
        )
        env = Environment.having([T.axiom(type=TYPE), decl])
        errors = list(env.type_check([decl]))
        assert len(errors) == 1
        assert isinstance(errors[0], NotYetDeclared)

    def test_mutual_unsafe_definitions_may_use_each_other(self):
        ping, pong = Name.simple("ping"), Name.simple("pong")
        block = [ping, pong]
        ping_decl = ping.definition(
            type=T.const(), value=pong.const(), safety=SAFETY_UNSAFE,
            all=block,
        )
        pong_decl = pong.definition(
            type=T.const(), value=ping.const(), safety=SAFETY_UNSAFE,
            all=block,
        )
        env = Environment.having([T.axiom(type=TYPE), ping_decl, pong_decl])
        assert list(env.type_check([ping_decl, pong_decl])) == []

    def test_mutual_partial_definitions_may_use_each_other(self):
        ping, pong = Name.simple("ping"), Name.simple("pong")
        block = [ping, pong]
        ping_decl = ping.definition(
            type=T.const(), value=pong.const(), safety=SAFETY_PARTIAL,
            all=block,
        )
        pong_decl = pong.definition(
            type=T.const(), value=ping.const(), safety=SAFETY_PARTIAL,
            all=block,
        )
        env = Environment.having([T.axiom(type=TYPE), ping_decl, pong_decl])
        assert list(env.type_check([ping_decl, pong_decl])) == []

    def test_safe_mutual_block_is_still_ordered(self):
        ping, pong = Name.simple("ping"), Name.simple("pong")
        block = [ping, pong]
        ping_decl = ping.definition(
            type=T.const(), value=pong.const(), all=block,
        )
        pong_decl = pong.definition(
            type=T.const(), value=ping.const(), all=block,
        )
        env = Environment.having([T.axiom(type=TYPE), ping_decl, pong_decl])
        errors = list(env.type_check([ping_decl]))
        assert len(errors) == 1
        assert isinstance(errors[0], NotYetDeclared)


class TestSafety(object):
    """
    A declaration may use only constants at most as unsafe as itself.
    """

    def _false(self):
        return Name.simple("F").inductive(type=PROP)

    def test_safe_theorem_may_not_use_unsafe(self):
        F = self._false()
        loop = Name.simple("unsafeLoop")
        loop_decl = loop.definition(
            type=F.const(), value=loop.const(), safety=SAFETY_UNSAFE,
        )
        thm = Name.simple("falseFromUnsafe").theorem(
            type=F.const(), value=loop.const(),
        )
        env = Environment.having([F, loop_decl, thm])
        errors = list(env.type_check([thm]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)
        assert "`unsafeLoop` is unsafe" in str(errors[0])

    def test_safe_definition_may_not_use_partial(self):
        stuck = Name.simple("stuck").definition(
            type=T.const(), value=a.const(), safety=SAFETY_PARTIAL,
        )
        d = Name.simple("d").definition(type=T.const(), value=stuck.const())
        env = Environment.having([T.axiom(type=TYPE), a.axiom(type=T.const()), stuck, d])
        errors = list(env.type_check([d]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)
        assert "`stuck` is partial" in str(errors[0])

    def test_partial_definition_may_not_use_unsafe(self):
        u = Name.simple("u").definition(
            type=T.const(), value=a.const(), safety=SAFETY_UNSAFE,
        )
        d = Name.simple("d").definition(
            type=T.const(), value=u.const(), safety=SAFETY_PARTIAL,
        )
        env = Environment.having([T.axiom(type=TYPE), a.axiom(type=T.const()), u, d])
        errors = list(env.type_check([d]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)

    def test_partial_definition_may_use_partial(self):
        stuck = Name.simple("stuck").definition(
            type=T.const(), value=a.const(), safety=SAFETY_PARTIAL,
        )
        d = Name.simple("d").definition(
            type=T.const(), value=stuck.const(), safety=SAFETY_PARTIAL,
        )
        env = Environment.having([T.axiom(type=TYPE), a.axiom(type=T.const()), stuck, d])
        assert list(env.type_check([d])) == []

    def test_unsafe_definition_may_use_anything(self):
        stuck = Name.simple("stuck").definition(
            type=T.const(), value=a.const(), safety=SAFETY_PARTIAL,
        )
        u = Name.simple("u").definition(
            type=T.const(), value=a.const(), safety=SAFETY_UNSAFE,
        )
        d = Name.simple("d").definition(
            type=T.const(),
            value=Name.simple("f").const().app(stuck.const(), u.const()),
            safety=SAFETY_UNSAFE,
        )
        f_type = forall(x.binder(type=T.const()), y.binder(type=T.const()))(T.const())
        env = Environment.having([
            T.axiom(type=TYPE), a.axiom(type=T.const()),
            Name.simple("f").axiom(type=f_type), stuck, u, d,
        ])
        assert list(env.type_check([d])) == []

    def test_safe_theorem_may_not_use_unsafe_axiom(self):
        F = self._false()
        ax = Name.simple("sorry").axiom(type=F.const(), is_unsafe=True)
        thm = Name.simple("bad").theorem(type=F.const(), value=ax.const())
        env = Environment.having([F, ax, thm])
        errors = list(env.type_check([thm]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)

    def test_safe_theorem_may_not_use_nat_literal_when_nat_unsafe(self):
        # Regression for #40: `unsafe def Nat : Prop := False; theorem bad : False := 0`
        F = self._false()
        nat_decl = NAT.name.definition(
            type=PROP, value=F.const(), safety=SAFETY_UNSAFE,
        )
        thm = Name.simple("bad").theorem(type=F.const(), value=LitNat.int(0))
        env = Environment.having([F, nat_decl, thm])
        errors = list(env.type_check([thm]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)
        assert "`Nat` is unsafe" in str(errors[0])

    def test_safe_theorem_may_not_use_nat_literal_when_nat_partial(self):
        F = self._false()
        nat_decl = NAT.name.definition(
            type=PROP, value=F.const(), safety=SAFETY_PARTIAL,
        )
        thm = Name.simple("bad").theorem(type=F.const(), value=LitNat.int(0))
        env = Environment.having([F, nat_decl, thm])
        errors = list(env.type_check([thm]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)
        assert "`Nat` is partial" in str(errors[0])

    def test_safe_theorem_may_not_use_str_literal_when_string_unsafe(self):
        F = self._false()
        str_decl = STRING.name.definition(
            type=PROP, value=F.const(), safety=SAFETY_UNSAFE,
        )
        thm = Name.simple("bad").theorem(type=F.const(), value=LitStr("x"))
        env = Environment.having([F, str_decl, thm])
        errors = list(env.type_check([thm]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)
        assert "`String` is unsafe" in str(errors[0])

    def test_safe_theorem_may_not_use_str_literal_when_string_partial(self):
        F = self._false()
        str_decl = STRING.name.definition(
            type=PROP, value=F.const(), safety=SAFETY_PARTIAL,
        )
        thm = Name.simple("bad").theorem(type=F.const(), value=LitStr("x"))
        env = Environment.having([F, str_decl, thm])
        errors = list(env.type_check([thm]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)
        assert "`String` is partial" in str(errors[0])

    def test_partial_def_may_not_use_nat_literal_when_nat_unsafe(self):
        F = self._false()
        nat_decl = NAT.name.definition(
            type=PROP, value=F.const(), safety=SAFETY_UNSAFE,
        )
        d = Name.simple("d").definition(
            type=F.const(), value=LitNat.int(0), safety=SAFETY_PARTIAL,
        )
        env = Environment.having([F, nat_decl, d])
        errors = list(env.type_check([d]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)

    def test_unsafe_def_may_use_nat_literal_when_nat_unsafe(self):
        F = self._false()
        nat_decl = NAT.name.definition(
            type=PROP, value=F.const(), safety=SAFETY_UNSAFE,
        )
        d = Name.simple("d").definition(
            type=F.const(), value=LitNat.int(0), safety=SAFETY_UNSAFE,
        )
        env = Environment.having([F, nat_decl, d])
        assert list(env.type_check([d])) == []

    def test_literal_rejects_forward_ref_to_nat_and_string(self):
        F = self._false()
        thm_nat = Name.simple("badNat").theorem(type=F.const(), value=LitNat.int(0))
        thm_str = Name.simple("badStr").theorem(type=F.const(), value=LitStr("x"))
        nat_decl = NAT.name.definition(type=PROP, value=F.const())
        str_decl = STRING.name.definition(type=PROP, value=F.const())
        env = Environment.having([F, thm_nat, thm_str, nat_decl, str_decl])
        errors = list(env.type_check([thm_nat, thm_str]))
        assert len(errors) == 2
        assert all(isinstance(e, NotYetDeclared) for e in errors)

    def test_literal_rejects_missing_nat_and_string(self):
        F = self._false()
        thm_nat = Name.simple("badNat").theorem(type=F.const(), value=LitNat.int(0))
        thm_str = Name.simple("badStr").theorem(type=F.const(), value=LitStr("x"))
        env = Environment.having([F, thm_nat, thm_str])
        errors = list(env.type_check([thm_nat, thm_str]))
        assert len(errors) == 2
        assert all(isinstance(e, InvalidDeclaration) for e in errors)
        assert all(isinstance(e.inner, UnknownDeclaration) for e in errors)

    def test_literal_rejects_universe_polymorphic_nat(self):
        F = self._false()
        u = Name.simple("u")
        nat_decl = NAT.name.definition(levels=[u], type=PROP, value=F.const())
        thm = Name.simple("bad").theorem(type=F.const(), value=LitNat.int(0))
        env = Environment.having([F, nat_decl, thm])
        errors = list(env.type_check([thm]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidDeclaration)
        assert isinstance(errors[0].inner, IncorrectLevelCount)

    def test_ndjson_unsafe_nat_literal_rejected(self):
        # Exact NDJSON reproducer from #40 (both AST and FlatDAG parser paths).
        from StringIO import StringIO

        from rpylean.parser import EnvironmentBuilder, prescan_refcounts

        ndjson = "\n".join([
            '{"in":1,"str":{"pre":0,"str":"False"}}',
            '{"in":2,"str":{"pre":1,"str":"rec"}}',
            '{"in":3,"str":{"pre":0,"str":"motive"}}',
            '{"in":4,"str":{"pre":0,"str":"t"}}',
            '{"in":5,"str":{"pre":0,"str":"u"}}',
            '{"in":6,"str":{"pre":0,"str":"Nat"}}',
            '{"in":7,"str":{"pre":0,"str":"bad"}}',
            '{"ie":0,"sort":0}',
            '{"ie":1,"const":{"name":1,"us":[]}}',
            '{"il":1,"param":5}',
            '{"ie":2,"sort":1}',
            '{"ie":3,"forallE":{"binderInfo":"default","body":2,"name":4,"type":1}}',
            '{"ie":4,"bvar":1}',
            '{"ie":5,"bvar":0}',
            '{"ie":6,"app":{"arg":5,"fn":4}}',
            '{"ie":7,"forallE":{"binderInfo":"default","body":6,"name":4,"type":1}}',
            '{"ie":8,"forallE":{"binderInfo":"implicit","body":7,"name":3,"type":3}}',
            '{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"all":[1],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"numIndices":0,"numNested":0,"numParams":0}],"ctors":[],"recs":[{"name":2,"levelParams":[5],"type":8,"all":[1],"k":false,"isUnsafe":false,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[]}]}}',
            '{"def":{"all":[6],"hints":"opaque","levelParams":[],"name":6,"safety":"unsafe","type":0,"value":1}}',
            '{"ie":9,"natVal":"0"}',
            '{"thm":{"all":[7],"levelParams":[],"name":7,"type":1,"value":9}}',
            "",
        ])
        # AST path
        b_ast = EnvironmentBuilder()
        b_ast.consume(StringIO(ndjson))
        errs_ast = list(b_ast.env.type_check())
        assert len(errs_ast) == 1
        assert isinstance(errs_ast[0], UnsafeReference)
        assert errs_ast[0].name == Name.simple("bad")

        # FlatDAG path
        rc = prescan_refcounts(StringIO(ndjson))
        b_dag = EnvironmentBuilder()
        b_dag.set_refcount(rc, keep_binder_names=False)
        try:
            b_dag.consume(StringIO(ndjson))
            errs_dag = list(b_dag.env.type_check())
            assert len(errs_dag) == 1
            assert isinstance(errs_dag[0], UnsafeReference)
            assert errs_dag[0].name == Name.simple("bad")
        finally:
            if b_dag.env.dag is not None:
                b_dag.env.dag.free()
            rc.free()

    def test_proj_rejects_forged_unsafe_ctor(self):
        F = self._false()
        Box = Name.simple("Box")
        box_mk = Box.child("mk").constructor(
            type=arrow(F.const(), Box.const()), is_unsafe=True,
        )
        box_decl = Box.structure(type=TYPE, constructor=box_mk)
        b_var = Name.simple("b").binder(type=Box.const())
        bad = Name.simple("bad").theorem(
            type=arrow(Box.const(), F.const()),
            value=fun(b_var)(box_decl.proj(0, b0)),
        )
        env = Environment.having([F, box_decl, bad])
        errors = list(env.type_check([bad]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)


class TestWarmCacheSoundness(object):
    """
    Warm cross-declaration `KernelChecker` reuse must never bypass reference
    ordering, safety checks, universe-parameter checks, or error formatting.
    """

    def test_warm_cache_still_rejects_unsafe_ref_after_unsafe_decl(self):
        id_name = Name.simple("idT")
        id_decl = id_name.definition(
            type=forall(x.binder(type=T.const()))(T.const()),
            value=fun(x.binder(type=T.const()))(b0),
        )
        bad_ax = Name.simple("badAx").axiom(type=T.const(), is_unsafe=True)
        shared_expr = id_name.const().app(bad_ax.const())
        ok_unsafe = Name.simple("okUnsafe").definition(
            type=T.const(), value=shared_expr, safety=SAFETY_UNSAFE,
        )
        bad_safe = Name.simple("badSafe").definition(
            type=T.const(), value=shared_expr,
        )
        env = Environment.having([T.axiom(type=TYPE), id_decl, bad_ax, ok_unsafe, bad_safe])
        errors = list(env.type_check([ok_unsafe, bad_safe]))
        assert len(errors) == 1
        assert isinstance(errors[0], UnsafeReference)
        assert errors[0].name == bad_safe.name

    def test_warm_cache_still_rejects_unsafe_literal_after_unsafe_decl(self):
        F = Name.simple("F").inductive(type=PROP)
        nat_decl = NAT.name.definition(
            type=PROP, value=F.const(), safety=SAFETY_UNSAFE,
        )
        str_decl = STRING.name.definition(
            type=PROP, value=F.const(), safety=SAFETY_UNSAFE,
        )
        ok_nat = Name.simple("okNat").definition(
            type=F.const(), value=LitNat.int(0), safety=SAFETY_UNSAFE,
        )
        bad_nat = Name.simple("badNat").theorem(
            type=F.const(), value=LitNat.int(0),
        )
        ok_str = Name.simple("okStr").definition(
            type=F.const(), value=LitStr("x"), safety=SAFETY_UNSAFE,
        )
        bad_str = Name.simple("badStr").theorem(
            type=F.const(), value=LitStr("x"),
        )
        env = Environment.having([F, nat_decl, str_decl, ok_nat, bad_nat, ok_str, bad_str])
        errors = list(env.type_check([ok_nat, bad_nat, ok_str, bad_str]))
        assert len(errors) == 2
        assert all(isinstance(e, UnsafeReference) for e in errors)
        assert [e.name for e in errors] == [bad_nat.name, bad_str.name]

    def test_unchecked_literal_infer_does_not_bypass_later_check(self):
        from rpylean._kernel._checker import KernelChecker

        F = Name.simple("F").inductive(type=PROP)
        nat_decl = NAT.name.definition(
            type=PROP, value=F.const(), safety=SAFETY_UNSAFE,
        )
        thm = Name.simple("bad").theorem(type=F.const(), value=LitNat.int(0))
        env = Environment.having([F, nat_decl, thm])
        with KernelChecker(env, thm) as checker:
            h = checker.arena.import_expr(LitNat.int(0))
            assert checker.infer(h, False) == checker.h_nat
            with pytest.raises(UnsafeReference):
                checker.infer(h, True)

    def test_warm_cache_still_rejects_undeclared_level_after_poly_decl(self):
        u_name = Name.simple("u")
        u_lvl = LevelParam(u_name)
        const_prop = Name.simple("constProp")
        const_prop_decl = const_prop.definition(
            levels=[u_name],
            type=forall(x.binder(type=Sort(u_lvl.succ())))(TYPE),
            value=fun(x.binder(type=Sort(u_lvl.succ())))(PROP),
        )
        shared_val = const_prop.const([u_lvl]).app(Sort(u_lvl))
        ok_poly = Name.simple("okPoly").definition(
            levels=[u_name], type=TYPE, value=shared_val,
        )
        bad_mono = Name.simple("badMono").definition(
            levels=[], type=TYPE, value=shared_val,
        )
        env = Environment.having([const_prop_decl, ok_poly, bad_mono])
        errors = list(env.type_check([ok_poly, bad_mono]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidDeclaration)
        assert errors[0].declaration is bad_mono

    def test_warm_cache_still_rejects_forward_ref_when_checked_out_of_order(self):
        id_name = Name.simple("idT")
        id_decl = id_name.definition(
            type=forall(x.binder(type=T.const()))(T.const()),
            value=fun(x.binder(type=T.const()))(b0),
        )
        mid = Name.simple("mid").axiom(type=T.const())
        shared_expr = id_name.const().app(mid.const())
        earlier = Name.simple("earlier").definition(
            type=T.const(), value=shared_expr,
        )
        later = Name.simple("later").definition(
            type=T.const(), value=shared_expr,
        )
        # Order in env: T, idT, earlier, mid, later — so `later` can reference
        # `mid` while `earlier` cannot. Check `later` first to warm the cache.
        env = Environment.having([T.axiom(type=TYPE), id_decl, earlier, mid, later])
        errors = list(env.type_check([later, earlier]))
        assert len(errors) == 1
        assert isinstance(errors[0], NotYetDeclared)
        assert errors[0].name == earlier.name

    def test_warm_cache_recheck_preserves_diagnostic_spans(self):
        good = Name.simple("good").definition(type=TYPE, value=PROP)
        bad = Name.simple("bad").definition(
            type=arrow(TYPE, PROP),
            value=fun(y.binder(type=TYPE))(TYPE),
        )
        env = Environment.having([good, bad])
        warm_errors = list(env.type_check([good, bad]))
        cold_error = env.check_decl(bad)
        assert len(warm_errors) == 1
        assert str(warm_errors[0].as_diagnostic()) == str(cold_error.as_diagnostic())


def _valid_eq_decls():
    u_name = Name.simple("u")
    u = u_name.as_level_param()
    alpha_fv = Name.simple("α").implicit_binder(u.sort()).fvar()
    a_fv = Name.simple("a").binder(alpha_fv).fvar()
    Eq = Name.simple("Eq")
    eq_type = forall(alpha_fv)(arrow(alpha_fv, alpha_fv, PROP))
    eq_refl = Eq.child("refl").constructor(
        levels=[u_name],
        type=forall(alpha_fv, a_fv)(Eq.const([u]).app(alpha_fv, a_fv, a_fv)),
        num_params=2,
    )
    eq_ind = Eq.inductive(
        levels=[u_name],
        type=eq_type,
        constructors=[eq_refl],
        num_params=2,
        num_indices=1,
    )
    return [eq_ind]


def _valid_quot_decls(u_name=None, v_name=None):
    u_name = u_name or Name.simple("u")
    v_name = v_name or Name.simple("v")
    u = u_name.as_level_param()
    v = v_name.as_level_param()
    alpha_n, r_n, a_n, b_n, beta_n, q_n = names("α", "r", "a", "b", "β", "q")
    Quot = Name.simple("Quot")
    Quot_u = Quot.const([u])
    Quot_mk = Quot.child("mk")
    Quot_mk_u = Quot_mk.const([u])
    Eq_v = Name.simple("Eq").const([v])

    alpha_fv = alpha_n.implicit_binder(u.sort()).fvar()
    r_ty = arrow(alpha_fv, alpha_fv, PROP)
    r_fv = r_n.binder(r_ty).fvar()
    r_imp = r_n.implicit_binder(r_ty).fvar()
    beta_fv = beta_n.implicit_binder(v.sort()).fvar()
    f_fv = f.binder(arrow(alpha_fv, beta_fv)).fvar()
    a_fv = a_n.binder(alpha_fv).fvar()
    b_fv = b_n.binder(alpha_fv).fvar()
    q_ty = Quot_u.app(alpha_fv, r_imp)

    quot_decl = Quot.quotient(
        levels=[u_name],
        kind=Quotient.KIND_TYPE,
        type=forall(alpha_fv, r_fv)(LEVEL_ONE.max(u).sort()),
    )
    mk_decl = Quot_mk.quotient(
        levels=[u_name],
        kind=Quotient.KIND_CTOR,
        type=forall(alpha_fv, r_fv, a_fv)(Quot_u.app(alpha_fv, r_fv)),
    )
    sanity = forall(a_fv, b_fv)(
        arrow(r_imp.app(a_fv, b_fv), Eq_v.app(beta_fv, f_fv.app(a_fv), f_fv.app(b_fv))),
    )
    lift_decl = Quot.child("lift").quotient(
        levels=[u_name, v_name],
        kind=Quotient.KIND_LIFT,
        type=forall(alpha_fv, r_imp, beta_fv, f_fv)(arrow(sanity, q_ty, beta_fv)),
    )
    beta_pred = beta_n.implicit_binder(arrow(q_ty, PROP)).fvar()
    mk_hyp = forall(a_fv)(beta_pred.app(Quot_mk_u.app(alpha_fv, r_imp, a_fv)))
    q_fv = q_n.binder(q_ty).fvar()
    ind_decl = Quot.child("ind").quotient(
        levels=[u_name],
        kind=Quotient.KIND_IND,
        type=forall(alpha_fv, r_imp, beta_pred)(
            arrow(mk_hyp, forall(q_fv)(beta_pred.app(q_fv))),
        ),
    )
    return quot_decl, mk_decl, lift_decl, ind_decl


class TestQuotientValidation(object):
    def test_valid_quot_declarations_accepted(self):
        # Also verify non-default universe param names (`u1`, `u2`) are accepted.
        quot_d, mk_d, lift_d, ind_d = _valid_quot_decls(
            Name.simple("u1"), Name.simple("u2"),
        )
        env = Environment.having(_valid_eq_decls() + [quot_d, mk_d, lift_d, ind_d])
        assert list(env.type_check([quot_d, mk_d, lift_d, ind_d])) == []

    def test_forged_quot_type_rejected(self):
        False_ind = Name.simple("False").inductive(type=PROP)
        u_name = Name.simple("u")
        forged = Name.simple("Quot").quotient(
            levels=[u_name],
            kind=Quotient.KIND_TYPE,
            type=False_ind.const(),
        )
        env = Environment.having(_valid_eq_decls() + [False_ind, forged])
        err = env.check_decl(forged)
        assert isinstance(err, InvalidQuotient)

    def test_mismatched_quot_kind_rejected(self):
        quot_d, _, _, _ = _valid_quot_decls()
        wrong_kind = Name.simple("Quot").quotient(
            levels=quot_d.levels,
            kind=Quotient.KIND_CTOR,
            type=quot_d.type,
        )
        env = Environment.having([wrong_kind])
        err = env.check_decl(wrong_kind)
        assert isinstance(err, InvalidQuotient)

    def test_wrong_universe_arity_rejected(self):
        quot_d, _, _, _ = _valid_quot_decls()
        bad_arity = Name.simple("Quot").quotient(
            levels=[Name.simple("u"), Name.simple("v")],
            kind=Quotient.KIND_TYPE,
            type=quot_d.type,
        )
        env = Environment.having([bad_arity])
        err = env.check_decl(bad_arity)
        assert isinstance(err, InvalidQuotient)

    def test_quot_lift_without_eq_rejected(self):
        quot_d, mk_d, lift_d, _ = _valid_quot_decls()
        # Declare an axiom `Eq` (not an inductive) so `type.infer` sees `Eq`,
        # then verify `_check_eq_for_quot` rejects the fake `Eq`.
        u_name = Name.simple("u")
        u = u_name.as_level_param()
        fake_eq = Name.simple("Eq").axiom(
            levels=[u_name],
            type=forall(
                Name.simple("α").implicit_binder(u.sort()),
                Name.ANONYMOUS.binder(BVar(0)),
                Name.ANONYMOUS.binder(BVar(1)),
            )(PROP),
        )
        env = Environment.having([fake_eq, quot_d, mk_d, lift_d])
        err = env.check_decl(lift_d)
        assert isinstance(err, InvalidQuotient)

    def test_quot_ind_requires_real_quot_mk(self):
        quot_d, mk_d, _, ind_d = _valid_quot_decls()
        fake_mk = mk_d.name.axiom(levels=mk_d.levels, type=mk_d.type)
        env = Environment.having([quot_d, fake_mk, ind_d])
        err = env.check_decl(ind_d)
        assert isinstance(err, InvalidQuotient)


class TestPublicDeclarations(object):
    def test_empty_env_terminates(self):
        assert list(Environment.EMPTY.public()) == []

    def test_filters_private_and_terminates(self):
        pub = Name.simple("pub").axiom(type=PROP)
        priv = Name.from_str("Foo._private.bar.0.secret").axiom(type=PROP)
        env = Environment.having([priv, pub])
        assert list(env.public()) == [pub]

    def test_all_private_terminates(self):
        priv = Name.from_str("Foo._private.bar.0.secret").axiom(type=PROP)
        env = Environment.having([priv])
        assert list(env.public()) == []


class TestInvalidDeclarationBudget(object):
    def test_tokens_renders_diagnostic_once_and_resets_budget(self):
        from rpylean._display._format import _RENDER_BUDGET

        bad = Name.simple("bad").axiom(type=Name.simple("Missing").const())
        calls = []

        class CountingInvalid(InvalidDeclaration):
            def as_diagnostic(self):
                calls.append(_RENDER_BUDGET.remaining)
                return InvalidDeclaration.as_diagnostic(self)

        err = CountingInvalid(bad, UnknownDeclaration(Name.simple("Missing")), {})
        tokens = err.tokens()
        assert len(calls) == 1
        assert calls[0] > 0
        assert _RENDER_BUDGET.remaining == -1
        assert "Missing" in FORMAT_PLAIN(tokens)

    def test_budget_resets_on_exception(self):
        from rpylean._display._format import _RENDER_BUDGET

        bad = Name.simple("bad").axiom(type=PROP)

        class FailingInvalid(InvalidDeclaration):
            def as_diagnostic(self):
                raise RuntimeError("boom")

        err = FailingInvalid(bad, UnknownDeclaration(Name.simple("Missing")), {})
        with pytest.raises(RuntimeError):
            err.tokens()
        assert _RENDER_BUDGET.remaining == -1


class TestRegisterDeclaration(object):
    def test_ordered_vs_unordered_registration(self):
        env = Environment()
        a_decl = Name.simple("a").axiom(type=PROP)
        b_decl = Name.simple("b").axiom(type=PROP)
        env.register_declaration(a_decl, ordered=False)
        assert a_decl.index == -1
        env.register_declaration(b_decl, ordered=True)
        assert b_decl.index == 1
        with pytest.raises(AlreadyDeclared):
            env.register_declaration(a_decl, ordered=False)


class TestEnvironmentAPI(object):
    def test_default_constructor_and_check_result_defaults(self):
        env = Environment()
        assert list(env.all()) == []
        res = CheckResult()
        assert res.elapsed == 0.0
        assert res.gc_elapsed == 0.0
        assert res.bytes_allocated == 0
        assert res.live_memory == 0
        assert res.peak_growth == 0
        assert res.error is None

    def test_having_auto_registers_ctors_and_recursors_without_duplicating(self):
        U = Name.simple("U")
        mk = U.child("mk").constructor(type=U.const())
        ind_only = U.structure(type=TYPE, constructor=mk)
        env = Environment.having([ind_only])
        assert U in env.declarations and mk.name in env.declarations
        assert env[U].group == env[mk.name].group == 0

        # Explicit ctor before inductive is not double-registered
        env_explicit = Environment.having([mk, ind_only])
        assert U in env_explicit.declarations and mk.name in env_explicit.declarations

        # Mutual block sharing a recursor auto-registers each once
        Even, Odd = names("Even", "Odd")
        ez = Even.child("zero").constructor(type=Even.const(), cidx=0)
        os_ = Odd.child("succ").constructor(type=arrow(Even.const(), Odd.const()), cidx=0)
        shared_rec = Even.child("rec").recursor(
            type=PROP, rules=[], num_motives=2, num_minors=2, all=[Even, Odd],
        )
        ind_e = Even.inductive(
            type=TYPE, constructors=[ez], recursors=[shared_rec], all=[Even, Odd],
        )
        ind_o = Odd.inductive(
            type=TYPE, constructors=[os_], recursors=[shared_rec], all=[Even, Odd],
        )
        menv = Environment.having([ind_e, ind_o])
        assert shared_rec.name in menv.declarations
        assert menv[Even].group == menv[Odd].group == menv[shared_rec.name].group

    def test_recursors_for_and_add_recursors(self):
        Pair = Name.simple("Pair")
        mk = Pair.child("mk").constructor(type=arrow(NAT, NAT, Pair.const()))
        pair_decl = Pair.structure(type=TYPE, constructor=mk)
        env = Environment.having([NAT.name.inductive(type=TYPE), pair_decl])

        recs = env.recursors_for(pair_decl)
        assert len(recs) == 1
        assert recs[0].name == Pair.child("rec")
        assert recs[0].name not in env.declarations
        assert pair_decl.kind.recursors == []

        added = env.add_recursors(pair_decl)
        assert len(added) == 1
        assert added[0].name in env.declarations
        assert added[0].group == pair_decl.group
        # add_recursors does not mutate the inductive AST node
        assert pair_decl.kind.recursors == []
        # Generated recursor passes full kernel validation
        assert list(env.type_check()) == []

    def test_add_recursors_mutual_inductive(self):
        Even, Odd = names("Even", "Odd")
        ez = Even.child("zero").constructor(type=Even.const(), cidx=0)
        es = Even.child("succ").constructor(type=arrow(Odd.const(), Even.const()), cidx=1)
        os_ = Odd.child("succ").constructor(type=arrow(Even.const(), Odd.const()), cidx=0)
        ind_e = Even.inductive(
            type=TYPE, constructors=[ez, es], all=[Even, Odd], is_recursive=True,
        )
        ind_o = Odd.inductive(
            type=TYPE, constructors=[os_], all=[Even, Odd], is_recursive=True,
        )
        env = Environment.having([ind_e, ind_o])
        recs = env.add_recursors(ind_e)
        assert [r.name for r in recs] == [Even.child("rec"), Odd.child("rec")]
        assert list(env.type_check()) == []

    def test_checker_context_manager_and_eval_scalar(self):
        env = Environment.having([
            NAT.name.inductive(type=TYPE),
            NAT_ADD.name.definition(
                type=arrow(NAT, NAT, NAT),
                value=fun(x.binder(type=NAT), y.binder(type=NAT))(b0),
            ),
        ])
        expr = NAT_ADD.app(LitNat.int(2), LitNat.int(3))
        assert syntactic_eq(env.eval_scalar(expr), LitNat.int(5))
        with env.checker() as tc:
            assert syntactic_eq(tc.eval_scalar_expr(expr), LitNat.int(5))
        assert tc._released is True

        with pytest.raises(RuntimeError), env.checker() as tc2:
            raise RuntimeError("boom")
        assert tc2._released is True

    def test_recursors_for_prop_polymorphic_and_edge_cases(self):
        # Prop inductive (0 ctors: eliminates into Sort u; 1 non-dep ctor: K-like, Prop-only)
        PFalse = Name.simple("PFalse")
        pfalse_decl = PFalse.inductive(type=PROP)
        PTrue = Name.simple("PTrue")
        ptrue_intro = PTrue.child("intro").constructor(type=PTrue.const())
        ptrue_decl = PTrue.structure(type=PROP, constructor=ptrue_intro, is_k=True)
        # Non-subsingleton Prop (2 ctors): Prop-only elimination (elim_name is None)
        POr = Name.simple("POr")
        por_l = POr.child("l").constructor(type=POr.const(), cidx=0)
        por_r = POr.child("r").constructor(type=POr.const(), cidx=1)
        por_decl = POr.inductive(
            type=PROP, constructors=[por_l, por_r], has_large_elim=False,
        )
        env = Environment.having([pfalse_decl, ptrue_decl, por_decl])

        pfalse_recs = env.add_recursors(pfalse_decl)
        assert len(pfalse_recs) == 1
        assert len(pfalse_recs[0].levels) == 1
        assert pfalse_recs[0].kind.k is False

        ptrue_recs = env.add_recursors(ptrue_decl)
        assert len(ptrue_recs) == 1
        assert len(ptrue_recs[0].levels) == 1
        assert ptrue_recs[0].kind.k is True

        por_recs = env.add_recursors(por_decl)
        assert len(por_recs) == 1
        assert por_recs[0].levels == []
        assert por_recs[0].kind.k is False
        assert list(env.type_check()) == []

        # Calling add_recursors twice raises AlreadyDeclared
        with pytest.raises(AlreadyDeclared):
            env.add_recursors(por_decl)

        # Universe-polymorphic Type inductive prepends motive level to ind.levels
        u = Name.simple("u")
        u_lvl = u.as_level_param()
        type_u = u_lvl.succ().sort()
        PBox = Name.simple("PBox")
        a_fv = a.binder(type=type_u).fvar()
        pbox_mk = PBox.child("mk").constructor(
            type=forall(a_fv, x.binder(type=a_fv))(PBox.const([u_lvl]).app(a_fv)),
            num_params=1,
            levels=[u],
        )
        pbox_decl = PBox.structure(
            type=arrow(type_u, type_u),
            constructor=pbox_mk,
            levels=[u],
        )
        penv = Environment.having([pbox_decl])
        precs = penv.add_recursors(pbox_decl)
        assert len(precs) == 1
        assert len(precs[0].levels) == 2
        assert precs[0].levels[1] == u
        assert list(penv.type_check()) == []

        # Empty all=[] and non-inductive all[0] raise InvalidInductive
        empty_all = Name.simple("BadEmpty").inductive(type=TYPE, all=[])
        bad_env = Environment.having([empty_all])
        with pytest.raises(InvalidInductive):
            bad_env.recursors_for(empty_all)

        not_ind = Name.simple("NotInd").axiom(type=TYPE)
        bad_first = Name.simple("BadFirst").inductive(
            type=TYPE, all=[not_ind.name, Name.simple("BadFirst")],
        )
        bad_env2 = Environment.having([not_ind, bad_first])
        with pytest.raises(InvalidInductive):
            bad_env2.recursors_for(bad_first)

        # Unordered inductive produces unordered recursor (index == -1, group == -1)
        Solo = Name.simple("SoloUnordered")
        solo_mk = Solo.child("mk").constructor(type=Solo.const())
        solo_decl = Solo.structure(type=TYPE, constructor=solo_mk)
        uenv = Environment()
        uenv.register_declaration(solo_decl, ordered=False)
        uenv.register_declaration(solo_mk, ordered=False)
        urecs = uenv.add_recursors(solo_decl)
        assert len(urecs) == 1
        assert urecs[0].index == -1
        assert urecs[0].group == -1

    def test_checker_exit_resets_warm_checker_on_exception(self):
        from rpylean._kernel._checker import _SPARE
        from rpylean.kernel import reset_spare

        d = Name.simple("warm_decl").definition(type=TYPE, value=PROP)
        env = Environment.having([d])
        reset_spare()
        with pytest.raises(RuntimeError), env.checker(d, allow_warm=True) as kc:
            kc.arena.import_expr(PROP)
            raise RuntimeError("abort mid-check")
        assert kc._released is True
        assert _SPARE.checker is None or _SPARE.checker._is_clean is True


class TestInductiveDagMemos(object):
    """`ExprId`-level inductive helpers in `rpylean._kernel._recursor_gen`:
    simultaneous multi-instantiation, multi-depth binder abstraction, and
    hash-consed alpha-equality in `ExprArena`."""

    def test_instantiate_multi_id_and_mk_binders_id(self):
        from rpylean._kernel._recursor_gen import (
            _inst_multi_id,
            _local_id,
            _mk_binders_id,
        )

        env = Environment.having([])
        f = Name.simple("f").const()
        p = Name.simple("p").const()
        q = Name.simple("q").const()
        b0, b1 = BVar(0), BVar(1)
        shared = f.app(b0, b1)
        term = f.app(shared, forall(x.binder(type=NAT))(shared))
        with env.checker() as checker:
            arena = checker.arena
            term_h = arena.import_expr(term)
            p_h = arena.import_expr(p)
            q_h = arena.import_expr(q)
            got = _inst_multi_id(arena, term_h, [p_h, q_h])
            t1 = arena.instantiate(
                arena.import_expr(forall(y.binder(type=NAT))(term)), p_h,
            )
            expected = arena.instantiate(arena.field_b(t1), q_h)
            assert got == expected

            # Multi-depth abstraction in `_mk_binders_id` binding two fvars.
            nat_h = arena.import_expr(NAT)
            f_h = arena.import_expr(f)
            fv0 = _local_id(checker, nat_h)
            fv1 = _local_id(checker, arena.cons_app(f_h, fv0))
            shared_fv = arena.cons_app(arena.cons_app(f_h, fv0), fv1)
            body = arena.cons_app(
                arena.cons_app(f_h, shared_fv),
                arena.forall(x.binder(type=NAT), nat_h, shared_fv),
            )
            pi_combined = _mk_binders_id(arena, [fv0, fv1], body, True)
            pi_nested = _mk_binders_id(
                arena, [fv0], _mk_binders_id(arena, [fv1], body, True), True,
            )
            assert pi_combined == pi_nested

            # Hash-consed alpha-equality ignores binder names.
            lam_a = fun(x.binder(type=NAT))(BVar(0))
            lam_b1 = fun(y.binder(type=NAT))(BVar(0))
            lam_b2 = fun(Name.simple("z").binder(type=NAT))(BVar(0))
            lhs_h = arena.import_expr(f.app(lam_a, lam_a))
            rhs_h = arena.import_expr(f.app(lam_b1, lam_b2))
            assert lhs_h == rhs_h
            lam_bad = fun(y.binder(type=PROP))(BVar(0))
            assert lhs_h != arena.import_expr(f.app(lam_b1, lam_bad))


class TestIssue38UniverseLevelArity(object):
    """Issue #38: constants with too few or too many universe levels are
    rejected cleanly with `IncorrectLevelCount` instead of accepted or crashing."""

    def test_too_few_and_too_many_levels_rejected_on_applied_and_bare_const(self):
        from rpylean.exceptions import IncorrectLevelCount

        u = Name.simple("u")
        u_lvl = u.as_level_param()
        u1 = LEVEL_ONE
        nat_decl = NAT.name.inductive(type=TYPE)
        # idPoly.{u} : (α : Sort u) → α → α := fun α x => x
        idPoly = Name.simple("idPoly")
        idPoly_decl = idPoly.definition(
            levels=[u],
            type=forall(a.binder(type=u_lvl.sort()), x.binder(type=b0))(b1),
            value=fun(a.binder(type=u_lvl.sort()), x.binder(type=b0))(b0),
        )
        # Phantom.{u} : Prop (unused level param!)
        phantom = Name.simple("Phantom").axiom(levels=[u], type=PROP)
        # Too few levels on applied const (hits _infer_app_const_ast_buf)
        bad_few_app = Name.simple("badFewApp").definition(
            type=NAT, value=idPoly.const([]).app(NAT, LitNat.int(0)),
        )
        # Too many levels on applied const
        bad_many_app = Name.simple("badManyApp").definition(
            type=NAT, value=idPoly.const([u1, u1]).app(NAT, LitNat.int(0)),
        )
        # Extra level on monomorphic constant
        bad_mono = Name.simple("badMono").axiom(type=NAT.name.const([u1]))
        # Unused level param omitted / duplicated
        bad_phantom_few = Name.simple("badPhantomFew").axiom(type=phantom.name.const([]))
        bad_phantom_many = Name.simple("badPhantomMany").axiom(
            type=phantom.name.const([u1, u1]),
        )
        # Partial levels (1 of 2) — also tests diagnostic formatting doesn't OOB
        v = Name.simple("v")
        pair2 = Name.simple("pair2").axiom(
            levels=[u, v],
            type=forall(
                a.implicit_binder(u_lvl.sort()),
                x.binder(type=v.as_level_param().sort()),
            )(PROP),
        )
        bad_partial = Name.simple("badPartial").axiom(
            type=pair2.name.const([u1]).app(NAT, NAT),
        )
        env = Environment.having([
            nat_decl, idPoly_decl, phantom, pair2,
            bad_few_app, bad_many_app, bad_mono,
            bad_phantom_few, bad_phantom_many, bad_partial,
        ])
        for decl in [
            bad_few_app, bad_many_app, bad_mono,
            bad_phantom_few, bad_phantom_many, bad_partial,
        ]:
            res = env.type_check_one(decl, measure=False)
            assert isinstance(res.error, InvalidDeclaration), decl.name
            assert isinstance(res.error.inner, IncorrectLevelCount), decl.name
            # Rendering diagnostic must not crash on mismatched level counts.
            text = str(res.error)
            assert "incorrect number of universe levels" in text

    def test_eval_bails_on_wrong_level_arity(self):
        btrue = BOOL_TRUE.name.constructor(type=BOOL)
        Bool_decl = BOOL.name.structure(type=TYPE, constructor=btrue)
        nat_decl = NAT.name.inductive(type=TYPE)
        env = Environment.having([Bool_decl, nat_decl])
        # `(fun _ : Nat => Bool.true.{0}) 0` must NOT evaluate to `Bool.true.{}`
        bad_expr = fun(x.binder(type=NAT))(
            btrue.const([LEVEL_ZERO]),
        ).app(LitNat.int(0))
        assert env.eval_scalar(bad_expr) is None


class TestP0CrashFixes(object):
    def test_error_diagnostic_handles_none_expr(self):
        err = InvalidRecursorRule(
            Environment.EMPTY.declarations, "bad rule", Name.simple("R"),
        )
        assert "bad rule" in str(err.as_diagnostic())

    def test_inductive_cache_isolated_per_environment(self):
        from rpylean._kernel._inductive import recursors_of

        T_name = Name.simple("Solo")
        c = T_name.child("mk").constructor(type=T_name.const())
        ind = T_name.structure(type=PROP, constructor=c)
        env1 = Environment.having([ind])
        env2 = Environment.having([ind])
        with env1.checker(ind) as kc1, env2.checker(ind) as kc2:
            s1 = recursors_of(ind, kc1)
            assert env1.cached_recursors(ind) is s1
            assert env2.cached_recursors(ind) is None
            s2 = recursors_of(ind, kc2)
            assert env2.cached_recursors(ind) is s2
            assert s1 is not s2


class TestWaveA1SoundnessHardening(object):
    def test_fake_inductive_piggybacking_on_nat_all_rejected(self):
        """An inductive claiming `all = [Nat, Fake]` when `Nat.all == [Nat]` must be rejected."""
        False_ = Name.simple("False")
        false_decl = False_.inductive(type=PROP)
        nat_decl = NAT.name.inductive(type=TYPE)
        Fake = Name.simple("Fake")
        fake_mk = Fake.child("mk").constructor(type=False_.const(), induct=Fake)
        fake_decl = Fake.inductive(
            type=TYPE, constructors=[fake_mk], all=[nat_decl.name, Fake],
        )
        env = Environment.having([false_decl, nat_decl, fake_decl])
        errors = list(env.type_check())
        assert len(errors) >= 1
        assert any(isinstance(e, InvalidInductive) for e in errors)

    def test_inductive_all0_non_inductive_rejected_cleanly(self):
        """An inductive whose `all[0]` names an Axiom must return InvalidInductive, not crash."""
        ax = Name.simple("NotAnInd").axiom(type=TYPE)
        Fake = Name.simple("Fake")
        fake_decl = Fake.inductive(type=TYPE, all=[ax.name, Fake])
        env = Environment.having([ax, fake_decl])
        errors = list(env.type_check())
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidInductive)

    def test_spoofed_outparam_not_stripped_in_inductive(self):
        """A custom `def outParam (α : Prop) : Prop := True` must NOT be stripped as an annotation."""
        True_ = Name.simple("True")
        true_intro = True_.child("intro").constructor(type=True_.const())
        true_decl = True_.structure(type=PROP, constructor=true_intro)
        False_ = Name.simple("False")
        false_decl = False_.inductive(type=PROP)

        outParam = Name.simple("outParam").definition(
            type=arrow(PROP, PROP),
            value=fun(a.binder(type=PROP))(True_.const()),
        )
        Bad = Name.simple("Bad")
        bad_mk = Bad.child("mk").constructor(
            type=arrow(outParam.app(False_.const()), Bad.const()),
        )
        bad_decl = Bad.structure(type=PROP, constructor=bad_mk)
        # Build a recursor that assumes outParam was stripped to `False`.
        motive = Name.simple("motive")
        minor = Name.simple("minor")
        t = Name.simple("t")
        motive_b = motive.binder(type=arrow(Bad.const(), PROP))
        minor_b = minor.binder(
            type=forall(x.binder(type=False_.const()))(BVar(1).app(bad_mk.app(BVar(0)))),
        )
        bad_rec = Bad.child("rec").recursor(
            type=forall(motive_b, minor_b, t.binder(type=Bad.const()))(BVar(2).app(BVar(0))),
            rules=[RecRule(
                ctor_name=bad_mk.name, num_fields=1,
                rhs=fun(motive_b, minor_b, x.binder(type=False_.const()))(BVar(1).app(BVar(0))),
            )],
            num_motives=1, num_minors=1,
        )
        env = Environment.having([true_decl, false_decl, outParam, bad_decl, bad_rec])
        errors = list(env.type_check([bad_decl, bad_mk, bad_rec]))
        assert len(errors) >= 1
        assert any(isinstance(e, InvalidRecursorRule) for e in errors)

    def test_nested_inductive_foreign_rec1_rejected(self):
        """A pre-existing foreign `Tree.rec_1` must be rejected by nested inductive `Tree`."""
        u = Name.simple("u")
        u_lvl = u.level()
        List = Name.simple("List")
        a_fv = a.binder(type=u_lvl.sort()).fvar()
        list_nil = List.child("nil").constructor(
            type=forall(a_fv)(List.const([u_lvl]).app(a_fv)),
            num_params=1, cidx=0, levels=[u],
        )
        list_decl = List.structure(
            type=arrow(u_lvl.sort(), u_lvl.sort()),
            constructor=list_nil, levels=[u],
        )
        Tree = Name.simple("Tree")
        fake_rec1 = Tree.child("rec_1").definition(type=PROP, value=PROP)
        tree_node = Tree.child("node").constructor(
            type=arrow(List.const([LEVEL_ONE]).app(Tree.const()), Tree.const()),
        )
        tree_decl = Tree.inductive(
            type=TYPE, constructors=[tree_node], num_nested=1, is_recursive=True,
        )
        env = Environment.having([list_decl, fake_rec1, tree_decl])
        errors = list(env.type_check([tree_decl]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidInductive)

    def test_negative_proj_field_index_rejected(self):
        """Negative `Proj.field_index` must be rejected in type inference and not reduce."""
        Box = Name.simple("Box")
        a_fv = a.binder(type=TYPE).fvar()
        box_mk = Box.child("mk").constructor(
            type=forall(a_fv, x.binder(type=a_fv))(Box.app(a_fv)),
            num_params=1,
        )
        box_decl = Box.structure(type=arrow(TYPE, TYPE), constructor=box_mk)
        nat_decl = NAT.name.inductive(type=TYPE)
        bad = Name.simple("bad").definition(
            type=NAT,
            value=box_decl.proj(-1, box_mk.app(NAT, LitNat.int(0))),
        )
        env = Environment.having([nat_decl, box_decl, bad])
        errors = list(env.type_check([bad]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidDeclaration)

    def test_proj_in_own_constructor_type_rejected(self):
        """`Proj(S, 0, x)` inside `S`'s own constructor type (`STAGE_IND_ONLY`) must fail."""
        S = Name.simple("S")
        x_fv = x.binder(type=S.const()).fvar()
        s_mk = S.child("mk").constructor(
            type=forall(x_fv, y.binder(type=S.proj(0, x_fv)))(S.const()),
        )
        s_decl = S.inductive(type=TYPE, constructors=[s_mk], is_recursive=True)
        env = Environment.having([s_decl])
        errors = list(env.type_check([s_decl]))
        assert len(errors) == 1

    def test_huge_proj_field_index_does_not_oom_in_ctor_body(self):
        """Out-of-bounds huge `Proj.field_index` must not allocate huge lists in `_CtorBody`."""
        from rpylean._env._analyses import init_ctor_body
        Box = Name.simple("Box")
        box_mk = Box.child("mk").constructor(type=arrow(NAT, Box.const()))
        box_decl = Box.structure(type=TYPE, constructor=box_mk)
        mk_def = Name.simple("wrap").definition(
            type=arrow(NAT, Box.const()),
            value=fun(x.binder(type=NAT))(box_mk.app(BVar(0))),
        )
        env = Environment.having([NAT.name.inductive(type=TYPE), box_decl, mk_def])
        cb = init_ctor_body(mk_def.kind, env.store)
        assert cb.proj_field_rule(100000000, env.store) is None
        assert cb.proj_rules is None

    def test_constructor_wrong_cidx_rejected(self):
        """A constructor with mismatched `cidx` must be rejected."""
        B = Name.simple("B")
        c0 = B.child("a").constructor(type=B.const(), cidx=0)
        c1 = B.child("b").constructor(type=B.const(), cidx=0)  # wrong: should be 1
        ind = B.inductive(type=TYPE, constructors=[c0, c1])
        env = Environment.having([ind])
        errors = list(env.type_check([ind]))
        assert len(errors) == 1
        assert isinstance(errors[0], InvalidInductive)

    def test_try_reduce_nat_cheap_ignores_proj_and_lambda(self):
        """`try_reduce_nat_cheap` on a `KIND_PROJ` / `KIND_LAMBDA` must not OOB-read or misreduce."""
        nat_decl = NAT.name.inductive(
            type=TYPE,
            constructors=[
                NAT_ZERO.name.constructor(type=NAT, cidx=0),
                NAT_SUCC.name.constructor(type=arrow(NAT, NAT), cidx=1),
            ],
        )
        Box = Name.simple("Box")
        box_mk = Box.child("mk").constructor(type=arrow(NAT, Box.const()))
        box_decl = Box.structure(type=TYPE, constructor=box_mk)
        nat_add_ty = NAT_ADD.name.axiom(type=arrow(NAT, TYPE))
        env1 = Environment.having([nat_decl, nat_add_ty])
        lam = fun(x.binder(type=nat_add_ty.app(LitNat.int(1))))(LitNat.int(2))
        assert not env1.def_eq(lam, LitNat.int(3))
        nat_add_box = NAT_ADD.name.axiom(type=arrow(NAT, Box.const()))
        env2 = Environment.having([nat_decl, box_decl, nat_add_box])
        proj = box_decl.proj(0, nat_add_box.app(LitNat.int(1)))
        assert not env2.def_eq(proj, LitNat.int(0))

    def test_shared_group_separate_all_inductives_rejected(self):
        """Two inductives with separate `all` lists sharing `group` must not see each other during `STAGE_IND_ONLY`."""
        False_ = Name.simple("False")
        false_decl = False_.inductive(type=PROP)
        A = Name.simple("A")
        B = Name.simple("B")
        a_mk = A.child("mk").constructor(
            type=arrow(arrow(B.const(), False_.const()), A.const()),
            induct=A,
        )
        b_mk = B.child("mk").constructor(
            type=arrow(A.const(), B.const()),
            induct=B,
        )
        a_decl = A.inductive(
            type=TYPE, constructors=[a_mk], all=[A], is_recursive=False,
        )
        b_decl = B.inductive(
            type=TYPE, constructors=[b_mk], all=[B], is_recursive=False,
        )
        env = Environment()
        env.register_declaration(false_decl)
        # Force both separate-`all` inductives into the same `group` (bypassing parser).
        shared_group = len(env.declarations)
        env.register_declaration(a_mk, group=shared_group)
        env.register_declaration(b_mk, group=shared_group)
        env.register_declaration(a_decl, group=shared_group)
        env.register_declaration(b_decl, group=shared_group)
        errors = list(env.type_check([a_decl, b_decl]))
        assert len(errors) == 2
        assert all(isinstance(e, NotYetDeclared) for e in errors)

    def test_out_of_block_recursor_cannot_join_earlier_group_or_poison_cache(self):
        """A standalone `rec` or foreign `recs` entry for an earlier inductive `A`
        registered after `B` must stay ungrouped and fail before `recursors_of`
        can check `A` at `A.rec`'s later index and poison the block cache."""
        from rpylean import parser

        base_lines = [
            '{"in":1,"str":{"pre":0,"str":"False"}}',
            '{"in":2,"str":{"pre":0,"str":"A"}}',
            '{"in":3,"str":{"pre":2,"str":"mk"}}',
            '{"in":4,"str":{"pre":2,"str":"rec"}}',
            '{"in":5,"str":{"pre":0,"str":"B"}}',
            '{"in":6,"str":{"pre":5,"str":"mk"}}',
            '{"in":7,"str":{"pre":5,"str":"rec"}}',
            '{"in":8,"str":{"pre":0,"str":"u"}}',
            '{"in":9,"str":{"pre":0,"str":"motive"}}',
            '{"in":10,"str":{"pre":0,"str":"minor"}}',
            '{"in":11,"str":{"pre":0,"str":"t"}}',
            '{"in":12,"str":{"pre":0,"str":"f"}}',
            '{"in":13,"str":{"pre":0,"str":"a"}}',
            '{"in":14,"str":{"pre":0,"str":"C"}}',
            '{"il":1,"succ":0}',
            '{"il":2,"param":8}',
            '{"ie":0,"sort":0}',
            '{"ie":1,"sort":1}',
            '{"ie":2,"sort":2}',
            '{"const":{"name":1,"us":[]},"ie":3}',   # False
            '{"const":{"name":2,"us":[]},"ie":4}',   # A
            '{"const":{"name":3,"us":[]},"ie":5}',   # A.mk
            '{"const":{"name":5,"us":[]},"ie":6}',   # B
            '{"const":{"name":6,"us":[]},"ie":7}',   # B.mk
            '{"forallE":{"binderInfo":"default","body":3,"name":11,"type":6},"ie":8}',   # B -> False
            '{"forallE":{"binderInfo":"default","body":4,"name":12,"type":8},"ie":9}',   # (B -> False) -> A
            '{"forallE":{"binderInfo":"default","body":6,"name":13,"type":4},"ie":10}',  # A -> B
            '{"bvar":0,"ie":11}',
            '{"bvar":1,"ie":12}',
            '{"bvar":2,"ie":13}',
            # A.rec type and rule
            '{"forallE":{"binderInfo":"default","body":2,"name":11,"type":4},"ie":14}',
            '{"app":{"arg":11,"fn":5},"ie":15}',
            '{"app":{"arg":15,"fn":12},"ie":16}',
            '{"forallE":{"binderInfo":"default","body":16,"name":12,"type":8},"ie":17}',
            '{"app":{"arg":11,"fn":13},"ie":18}',
            '{"forallE":{"binderInfo":"default","body":18,"name":11,"type":4},"ie":19}',
            '{"forallE":{"binderInfo":"default","body":19,"name":10,"type":17},"ie":20}',
            '{"forallE":{"binderInfo":"default","body":20,"name":9,"type":14},"ie":21}',
            '{"app":{"arg":11,"fn":12},"ie":22}',
            '{"ie":23,"lam":{"binderInfo":"default","body":22,"name":12,"type":8}}',
            '{"ie":24,"lam":{"binderInfo":"default","body":23,"name":10,"type":17}}',
            '{"ie":25,"lam":{"binderInfo":"default","body":24,"name":9,"type":14}}',
            # False, then A (with recs=[]), then B
            '{"inductive":{"ctors":[],"recs":[],"types":[{"all":[1],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}',
            '{"inductive":{"ctors":[{"cidx":0,"induct":2,"isUnsafe":false,"levelParams":[],"name":3,"numFields":1,"numParams":0,"type":9}],"recs":[],"types":[{"all":[2],"ctors":[3],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":0,"numNested":0,"numParams":0,"type":1}]}}',
            '{"inductive":{"ctors":[{"cidx":0,"induct":5,"isUnsafe":false,"levelParams":[],"name":6,"numFields":1,"numParams":0,"type":10}],"recs":[],"types":[{"all":[5],"ctors":[6],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":5,"numIndices":0,"numNested":0,"numParams":0,"type":1}]}}',
        ]
        a_rec_obj = (
            '{"all":[2],"isUnsafe":false,"k":false,"levelParams":[8],"name":4,'
            '"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,'
            '"rules":[{"ctor":3,"nfields":1,"rhs":25}],"type":21}'
        )
        variants = [
            # Variant A: standalone top-level `rec` record after `B`
            '{"rec":' + a_rec_obj + '}',
            # Variant B: foreign `A.rec` smuggled inside dummy inductive `C`'s `recs`
            '{"inductive":{"ctors":[],"recs":[' + a_rec_obj + '],"types":[{"all":[14],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":14,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}',
        ]
        for tail in variants:
            env = parser.from_str("\n".join(base_lines + [tail])).finish()
            a_rec = env["A.rec"]
            a_decl = env["A"]
            assert a_rec.group == -1
            assert a_rec.group != a_decl.group
            if "C" in env.declarations:
                assert env["C"].kind.recursors == []
            # Check A.rec *before* A: A.rec must fail (wrong group) and A must
            # still fail (B is not yet declared at A's index).
            errors = list(env.type_check([a_rec, a_decl]))
            assert len(errors) == 2
            assert isinstance(errors[0], InvalidRecursorRule)
            assert isinstance(errors[1], NotYetDeclared)

    def test_split_mutual_inductive_cannot_reference_intervening_decl(self):
        """A mutual block split across an intervening declaration `X` must reject
        references to `X` regardless of which member is checked first."""
        False_ = Name.simple("False")
        false_decl = False_.inductive(type=PROP)
        A = Name.simple("A")
        B = Name.simple("B")
        X = Name.simple("X")
        x_decl = X.inductive(type=TYPE)
        a_mk = A.child("mk").constructor(
            type=arrow(arrow(X.const(), False_.const()), A.const()),
            induct=A,
        )
        b_mk = B.child("mk").constructor(type=B.const(), induct=B)
        a_decl = A.inductive(
            type=TYPE, constructors=[a_mk], all=[A, B], is_recursive=False,
        )
        b_decl = B.inductive(
            type=TYPE, constructors=[b_mk], all=[A, B], is_recursive=False,
        )
        for order in ([b_decl, a_decl], [a_decl, b_decl]):
            env = Environment.having([false_decl, a_decl, x_decl, b_decl])
            errors = list(env.type_check(order))
            assert len(errors) == 2
            assert all(isinstance(e, NotYetDeclared) for e in errors)


class TestWaveB2Fixes(object):
    def test_deep_recursion_without_name_diagnostic(self):
        from rpylean.exceptions import DeepRecursion

        err = DeepRecursion("whnf")
        assert str(err.as_diagnostic()) == "deep recursion detected (in whnf)"

    def test_already_declared_lazy_and_budgeted(self):
        ax = a.axiom(type=NAT)
        expr = ax.const()
        for _ in range(50):
            expr = expr.app(expr)
        big = Name.simple("big").definition(type=NAT, value=expr)
        env = Environment.having([ax, big])
        with pytest.raises(AlreadyDeclared) as exc_info:
            env.register_declaration(big)
        assert "diagnostic truncated" in str(exc_info.value)

    def test_render_budget_restores_previous_value(self):
        from rpylean._display._format import _RENDER_BUDGET
        from rpylean.exceptions import DeepRecursion, _render_budgeted

        _RENDER_BUDGET.remaining = 42
        try:
            _render_budgeted(DeepRecursion("whnf"))
            assert _RENDER_BUDGET.remaining == 42
        finally:
            _RENDER_BUDGET.remaining = -1

    def test_invalid_projection_diagnostic_in_theorem_fallback(self):
        from rpylean.exceptions import InvalidProjection

        thm = Name.simple("t").theorem(type=PROP, value=PROP)
        err = InvalidProjection.unknown_structure(
            Name.simple("Missing"), 0, NAT,
        )
        rendered = str(err.diagnostic_in(thm, {}))
        assert "^" in rendered
        assert "unknown structure Missing" in rendered

    def test_stream_tracer_counts_whnf_steps_and_nested_argchecks(self):
        id_name = Name.simple("id_nat")
        id_decl = id_name.definition(
            type=arrow(NAT, NAT),
            value=fun(x.binder(type=NAT))(BVar(0)),
        )
        val = Name.simple("v").definition(
            type=fun(x.binder(type=TYPE))(BVar(0)).app(NAT),
            value=id_name.app(LitNat.int(1)),
        )
        nat_decl = NAT.name.inductive(
            type=TYPE,
            constructors=[
                NAT_ZERO.name.constructor(type=NAT, cidx=0),
                NAT_SUCC.name.constructor(type=arrow(NAT, NAT), cidx=1),
            ],
        )
        tracer = StreamTracer()
        env = Environment.having([nat_decl, id_decl, val], tracer=tracer)
        res = env.type_check_one(val)
        assert res.error is None
        assert tracer.whnf_step_count > 0

        # Nested begin_argcheck / end_argcheck stack does not clobber outer mark.
        tracer.begin_argcheck()
        tracer.counted_enter()
        tracer.begin_argcheck()
        tracer.counted_enter()
        tracer.counted_enter()
        tracer.end_argcheck("inner", 0)
        tracer.end_argcheck("outer", 0)
        assert tracer.argchecks["inner #0"] == 2
        assert tracer.argchecks["outer #0"] == 3

        # Error during checking resets depth and argcheck stack.
        tracer.begin_argcheck()
        bad = Name.simple("bad_t").definition(type=PROP, value=TYPE)
        bad_res = env.type_check_one(bad)
        assert bad_res.error is not None
        assert tracer._depth == 0
        assert tracer._arg_marks == []

    def test_init_ctor_body_no_depth_poisoning(self):
        from rpylean._env._analyses import init_ctor_body

        Box = Name.simple("Box")
        box_mk = Box.child("mk").constructor(type=arrow(NAT, Box.const()))
        box_decl = Box.structure(type=TYPE, constructor=box_mk)
        nat_decl = NAT.name.inductive(type=TYPE)
        decls = [nat_decl, box_decl]
        # Chain of 8 wrapper definitions d0 -> d1 -> ... -> d7 -> Box.mk
        chain = []
        target = box_mk.const()
        for i in range(7, -1, -1):
            d = Name.simple("d%d" % i).definition(
                type=arrow(NAT, Box.const()),
                value=fun(x.binder(type=NAT))(target.app(BVar(0))),
            )
            chain.append(d)
            target = d.const()
        chain.reverse()
        env = Environment.having(decls + chain)
        # Querying d0 exhausts max_depth=6, so d0 gets _NO_CTOR_BODY,
        # but d2..d7 must NOT be poisoned.
        cb0 = init_ctor_body(chain[0].kind, env.store)
        assert cb0.m == -1
        cb2 = init_ctor_body(chain[2].kind, env.store)
        assert cb2.m == 1
        assert cb2.bvar_field(0, dag=env.dag) == 0


class TestRecursorSpecFlatDagSeam(object):
    def test_zero_export_import_expr_during_inductive_and_recursor_check(self):
        from StringIO import StringIO

        from rpylean._kernel._arena import ExprArena
        from rpylean.parser import EnvironmentBuilder, validate_export_metadata

        u_name = Name.simple("u")
        u_lvl = u_name.as_level_param()
        m_name = Name.simple("motive_u")
        m_lvl = m_name.as_level_param()
        type_u = u_lvl.succ().sort()

        # 1. Polymorphic recursive inductive `MyList.{u}` with default elim param.
        a_fv = a.binder(type=type_u).fvar()
        MyList = Name.simple("MyList")
        ml_nil = MyList.child("nil").constructor(
            levels=[u_name],
            type=forall(a_fv)(MyList.const([u_lvl]).app(a_fv)),
            num_params=1,
            cidx=0,
        )
        ml_cons = MyList.child("cons").constructor(
            levels=[u_name],
            type=forall(a_fv)(
                arrow(
                    a_fv,
                    MyList.const([u_lvl]).app(a_fv),
                    MyList.const([u_lvl]).app(a_fv),
                ),
            ),
            num_params=1,
            cidx=1,
        )
        ml_decl = MyList.inductive(
            levels=[u_name],
            type=arrow(type_u, type_u),
            constructors=[ml_nil, ml_cons],
            num_params=1,
            is_recursive=True,
        )

        # 2. Polymorphic inductive `MyBox.{u}` whose recursor uses a RENAMED
        #    elimination universe parameter `motive_u` (forces level substitution
        #    through `import_dag_isolated`).
        MyBox = Name.simple("MyBox")
        mb_mk = MyBox.child("mk").constructor(
            levels=[u_name],
            type=forall(a_fv, x.binder(type=a_fv))(MyBox.const([u_lvl]).app(a_fv)),
            num_params=1,
            cidx=0,
        )
        mb_decl = MyBox.structure(
            levels=[u_name],
            type=arrow(type_u, type_u),
            constructor=mb_mk,
        )

        src_env = Environment.having([ml_decl, mb_decl])
        try:
            src_env.add_recursors(ml_decl)
            box_recs = src_env.recursors_for(mb_decl)
            assert len(box_recs) == 1
            br = box_recs[0]
            assert len(br.levels) == 2
            orig_elim = br.levels[0]
            assert orig_elim != m_name
            from rpylean._objects._dag import FlatDAG

            ren_dag = FlatDAG.new_interning(32)
            try:
                with ExprArena(capacity=128) as arena:
                    def _subst_lvl(e):
                        nid = ren_dag.intern_expr(e)
                        return arena.export_expr(
                            arena.import_dag_levels(
                                ren_dag, nid, [orig_elim], [m_lvl],
                            ),
                        )

                    renamed_box_rec = br.name.recursor(
                        type=_subst_lvl(br.type),
                        rules=[
                            RecRule(r.ctor_name, r.num_fields, _subst_lvl(r.rhs))
                            for r in br.kind.rules
                        ],
                        num_motives=br.kind.num_motives,
                        num_params=br.kind.num_params,
                        num_indices=br.kind.num_indices,
                        num_minors=br.kind.num_minors,
                        k=br.kind.k,
                        all=list(br.kind.all),
                        levels=[m_name, u_name],
                        is_unsafe=br.is_unsafe(),
                    )
            finally:
                ren_dag.free()
            src_env.register_declaration(renamed_box_rec, group=mb_decl.group)
            ndjson = src_env.to_export_str()
        finally:
            src_env.close()

        stream = StringIO(ndjson)
        validate_export_metadata(stream)
        builder = EnvironmentBuilder(keep_binder_names=False, materialize_decls=False)
        builder.consume(stream)
        dag_env = builder.env
        try:
            # Every loaded declaration is FlatDAG-only (`decl.type is None`).
            for d in dag_env.declarations.itervalues():
                assert d.type is None and d.type_id >= 0

            counts = [0, 0]
            orig_export = ExprArena.export_expr
            orig_import = ExprArena.import_expr

            def spy_export(self, h):
                counts[0] += 1
                return orig_export(self, h)

            def spy_import(self, e):
                counts[1] += 1
                return orig_import(self, e)

            ExprArena.export_expr = spy_export
            ExprArena.import_expr = spy_import
            try:
                for name in (
                    MyList, MyList.child("nil"), MyList.child("cons"), MyList.child("rec"),
                    MyBox, MyBox.child("mk"), MyBox.child("rec"),
                ):
                    res = dag_env.type_check_one(dag_env[name], measure=False)
                    assert res.error is None, "%s failed: %r" % (name.str(), res.error)
            finally:
                ExprArena.export_expr = orig_export
                ExprArena.import_expr = orig_import

            assert counts == [0, 0], "unexpected AST seam calls: %r" % (counts,)
        finally:
            dag_env.close()

    def test_recursors_for_add_recursors_non_mutation_and_cache_eviction(self):
        IndA = Name.simple("CacheIndA")
        a_mk = IndA.child("mk").constructor(type=IndA.const())
        ind_a = IndA.structure(type=TYPE, constructor=a_mk)

        IndB = Name.simple("CacheIndB")
        b_mk = IndB.child("mk").constructor(type=arrow(IndA.const(), IndB.const()))
        ind_b = IndB.structure(type=TYPE, constructor=b_mk)

        env = Environment.having([ind_a, ind_b])
        try:
            # First `recursors_for(ind_a)` caches block-shared FlatDAG spec.
            recs_a1 = env.recursors_for(ind_a)
            specs_a = env.cached_recursors(ind_a)
            assert specs_a is not None and len(specs_a) == 1
            dag_a = specs_a[0].dag
            assert not dag_a._freed
            assert specs_a[0].type_id >= 0
            assert len(specs_a[0].rules) == 1
            assert specs_a[0].rules[0].rhs is None
            assert specs_a[0].rules[0].rhs_id >= 0

            # Second `recursors_for(ind_a)` reuses cache without mutating spec.rules.
            recs_a2 = env.recursors_for(ind_a)
            assert env.cached_recursors(ind_a) is specs_a
            assert specs_a[0].rules[0].rhs is None
            assert syntactic_eq(recs_a1[0].type, recs_a2[0].type)
            assert syntactic_eq(recs_a1[0].kind.rules[0].rhs, recs_a2[0].kind.rules[0].rhs)

            # `add_recursors(ind_a)` registers cleanly without mutating spec.rules.
            added_a = env.add_recursors(ind_a)
            assert len(added_a) == 1
            assert specs_a[0].rules[0].rhs is None
            assert not dag_a._freed
            assert env.check_decl(ind_a) is None
            assert env.check_decl(added_a[0]) is None

            # Generating recursors for `ind_b` evicts `ind_a` and frees `dag_a`.
            added_b = env.add_recursors(ind_b)
            assert len(added_b) == 1
            assert dag_a._freed is True
            assert dag_a.cap == 0

            specs_b = env.cached_recursors(ind_b)
            assert specs_b is not None
            dag_b = specs_b[0].dag
            assert dag_b is not dag_a
            assert not dag_b._freed
            assert env.check_decl(ind_b) is None
            assert env.check_decl(added_b[0]) is None

            # Re-caching the same `specs_b` does NOT free `dag_b`.
            env.cache_recursors(ind_b, specs_b)
            assert not dag_b._freed

            # `env.close()` frees `dag_b` and clears cache; second close is idempotent.
            env.close()
            assert dag_b._freed is True
            assert dag_b.cap == 0
            assert env._inductive_cache_first is None
            assert env._inductive_cache_specs is None
            env.close()
        finally:
            env.close()
