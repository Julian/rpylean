"""
Tests for `rpylean.exporter` (lean4export 3.1.0 NDJSON emission).
"""

from StringIO import StringIO

from rpylean.environment import Environment
from rpylean.exporter import Exporter, json_escape, json_string
from rpylean.parser import from_export
from rpylean.objects import (
    HINT_ABBREV,
    HINT_OPAQUE,
    PROP,
    SAFETY_PARTIAL,
    SAFETY_SAFE,
    SAFETY_UNSAFE,
    TYPE,
    Binder,
    Name,
    BVar,
    ForAll,
    Lambda,
    RecRule,
)


def _export_all(decls):
    buf = StringIO()
    exporter = Exporter(buf)
    for d in decls:
        exporter.register(d)
    exporter.emit_meta()
    exporter.dump_all()
    return buf.getvalue()


def _export_named(decls, names):
    buf = StringIO()
    exporter = Exporter(buf)
    for d in decls:
        exporter.register(d)
    exporter.emit_meta()
    exporter.dump_named(names)
    return buf.getvalue()


class TestJSONEncoding(object):
    def test_json_string_quotes_and_escapes(self):
        assert json_string('a"b\\c\n\x01') == '"a\\"b\\\\c\\n\\u0001"'
        assert json_escape("plain") == "plain"


class TestDumpAll(object):
    def test_emits_safe_declarations_and_skips_unsafe_and_internal_roots(self):
        """Regression: `dump_all` must call `decl.is_unsafe()`, not test the method object."""
        pub = Name.simple("Pub").axiom(type=TYPE)
        unsafe_ax = Name.simple("Bad").axiom(type=TYPE, is_unsafe=True)
        internal_unused = Name.simple("_hidden").axiom(type=TYPE)
        internal_dep = Name.simple("_dep").axiom(type=TYPE)
        uses_internal = Name.simple("Uses").definition(
            type=TYPE, value=internal_dep.const(),
        )

        out = _export_all([
            pub, unsafe_ax, internal_unused, internal_dep, uses_internal,
        ])
        env = from_export(StringIO(out))

        assert Name.simple("Pub") in env.declarations
        assert Name.simple("Uses") in env.declarations
        # Internal dependency reachable from a public root is included.
        assert Name.simple("_dep") in env.declarations
        # Unsafe and unreachable internal roots are skipped.
        assert Name.simple("Bad") not in env.declarations
        assert Name.simple("_hidden") not in env.declarations

    def test_roundtrip_safe_declarations_and_hints(self):
        u = Name.simple("u")
        ax = Name.simple("A").axiom(type=TYPE)
        dfn = Name.simple("D").definition(
            type=TYPE, value=ax.const(), hint=HINT_ABBREV,
            safety=SAFETY_SAFE,
        )
        reg_def = Name.simple("R").definition(
            type=TYPE, value=ax.const(), hint=7,
            safety=SAFETY_PARTIAL,
        )
        op = Name.simple("O").opaque(type=TYPE, value=ax.const())
        thm = Name.simple("T").theorem(
            type=PROP,
            value=Lambda(Binder.default(Name.simple("p"), PROP), BVar(0)),
            levels=[u],
        )

        out = _export_all([ax, dfn, reg_def, op, thm])
        env = from_export(StringIO(out))

        assert set(env.declarations.keys()) == set([
            Name.simple("A"),
            Name.simple("D"),
            Name.simple("R"),
            Name.simple("O"),
            Name.simple("T"),
        ])
        assert env.declarations[Name.simple("D")].kind.hint == HINT_ABBREV
        assert env.declarations[Name.simple("R")].kind.hint == 7
        assert env.declarations[Name.simple("R")].safety == SAFETY_PARTIAL
        assert env.declarations[Name.simple("O")].kind.value is not None

    def test_inductive_unsafe_flag_preserved(self):
        """Inductives, constructors, and recursors must emit their actual `isUnsafe` flag."""
        unit_name = Name.simple("UUnit")
        mk_name = unit_name.child("mk")
        rec_name = unit_name.child("rec")

        mk = mk_name.constructor(
            type=unit_name.const(), num_params=0, num_fields=0, cidx=0,
            induct=unit_name, is_unsafe=True,
        )
        rec = rec_name.recursor(
            type=TYPE,
            rules=[RecRule(ctor_name=mk_name, num_fields=0, rhs=PROP)],
            num_motives=1, num_params=0, num_indices=0, num_minors=1,
            k=True, all=[unit_name], is_unsafe=True,
        )
        ind = unit_name.inductive(
            type=TYPE, constructors=[mk], recursors=[rec],
            ctor_names=[mk_name], is_unsafe=True,
        )

        out = _export_named([ind, mk, rec], [unit_name])
        ind_lines = [l for l in out.splitlines() if l.startswith('{"inductive":')]
        assert len(ind_lines) == 1
        assert '"isUnsafe":false' not in ind_lines[0]
        assert ind_lines[0].count('"isUnsafe":true') == 3

        env = from_export(StringIO(out))
        assert env.declarations[unit_name].is_unsafe()
        assert env.declarations[mk_name].is_unsafe()
        assert env.declarations[rec_name].is_unsafe()

    def test_safe_inductive_roundtrips_and_typechecks(self):
        unit_name = Name.simple("MyUnit")
        mk_name = unit_name.child("mk")
        rec_name = unit_name.child("rec")
        motive_var = Name.simple("motive")
        u = Name.simple("u")
        u_sort = u.as_level_param().sort()

        mk = mk_name.constructor(
            type=unit_name.const(), num_params=0, num_fields=0, cidx=0,
            induct=unit_name,
        )
        # motive : MyUnit -> Sort u
        motive_ty = ForAll(
            Binder.default(Name.simple("t"), unit_name.const()), u_sort,
        )
        # minor : motive MyUnit.mk
        minor_ty = BVar(0).app(mk_name.const())
        # rec : (motive : MyUnit -> Sort u) -> motive MyUnit.mk -> (t : MyUnit) -> motive t
        rec_ty = ForAll(
            Binder.implicit(motive_var, motive_ty),
            ForAll(
                Binder.default(Name.simple("mk"), minor_ty),
                ForAll(
                    Binder.default(Name.simple("t"), unit_name.const()),
                    BVar(2).app(BVar(0)),
                ),
            ),
        )
        rec_rhs = Lambda(
            Binder.implicit(motive_var, motive_ty),
            Lambda(
                Binder.default(Name.simple("mk"), minor_ty),
                BVar(0),
            ),
        )
        rec = rec_name.recursor(
            type=rec_ty,
            rules=[RecRule(ctor_name=mk_name, num_fields=0, rhs=rec_rhs)],
            num_motives=1, num_params=0, num_indices=0, num_minors=1,
            k=False, all=[unit_name], levels=[u],
        )
        ind = unit_name.inductive(
            type=TYPE, constructors=[mk], recursors=[rec],
            ctor_names=[mk_name],
        )

        out = _export_all([ind, mk, rec])
        env = from_export(StringIO(out))
        errors = list(env.type_check(env.all()))
        assert errors == [], [str(e) for e in errors]
        assert not env.declarations[unit_name].is_unsafe()
        assert not env.declarations[mk_name].is_unsafe()
        assert not env.declarations[rec_name].is_unsafe()

    def test_dump_named_emits_transitive_deps_in_order(self):
        a = Name.simple("A").axiom(type=TYPE)
        b = Name.simple("B").definition(type=TYPE, value=a.const(), hint=HINT_OPAQUE)
        c = Name.simple("C").axiom(type=TYPE)

        out = _export_named([a, b, c], [Name.simple("B")])
        env = from_export(StringIO(out))
        assert Name.simple("A") in env.declarations
        assert Name.simple("B") in env.declarations
        assert Name.simple("C") not in env.declarations
        assert list(env.type_check(env.all())) == []

    def test_mutual_inductive_roundtrips_without_duplicate_recursors(self):
        """Regression: mutual inductives must emit each recursor once, not k times."""
        even = Name.simple("Even")
        odd = Name.simple("Odd")
        ez = even.child("zero")
        es = even.child("succ")
        os_ = odd.child("succ")
        erec = even.child("rec")
        orec = odd.child("rec")

        c_ez = ez.constructor(
            type=even.const(), num_params=0, num_fields=0, cidx=0, induct=even,
        )
        c_es = es.constructor(
            type=ForAll(Binder.default(Name.simple("x"), odd.const()), even.const()),
            num_params=0, num_fields=1, cidx=1, induct=even,
        )
        c_os = os_.constructor(
            type=ForAll(Binder.default(Name.simple("x"), even.const()), odd.const()),
            num_params=0, num_fields=1, cidx=0, induct=odd,
        )
        r_e = erec.recursor(
            type=PROP, rules=[RecRule(ez, 0, PROP)],
            num_motives=2, num_params=0, num_indices=0, num_minors=3,
            k=False, all=[even, odd],
        )
        r_o = orec.recursor(
            type=PROP, rules=[RecRule(os_, 1, PROP)],
            num_motives=2, num_params=0, num_indices=0, num_minors=3,
            k=False, all=[even, odd],
        )
        ind_e = even.inductive(
            type=TYPE, constructors=[c_ez, c_es], recursors=[r_e],
            ctor_names=[ez, es], all=[even, odd],
        )
        ind_o = odd.inductive(
            type=TYPE, constructors=[c_os], recursors=[r_o],
            ctor_names=[os_], all=[even, odd],
        )

        out = _export_all([ind_e, c_ez, c_es, r_e, ind_o, c_os, r_o])
        env = from_export(StringIO(out))
        assert even in env.declarations and odd in env.declarations
        assert erec in env.declarations and orec in env.declarations

    def test_proj_struct_dependency_and_deep_dag_export(self):
        """Proj.struct_name is exported as a dep, and deep/DAG ASTs don't overflow."""
        from rpylean.objects import App, Proj

        s_name = Name.simple("Box")
        s_decl = s_name.axiom(type=TYPE)
        f_decl = Name.simple("f").axiom(type=TYPE)
        # Deep chain (1200 nested Apps) + shared DAG (30 doublings = 2^30 paths)
        dag = f_decl.name.const()
        for _ in range(30):
            dag = App(dag, dag)
        deep = dag
        for _ in range(1200):
            deep = App(f_decl.name.const(), deep)
        proj_user = Name.simple("useProj").definition(
            type=TYPE, value=Proj(s_name, 0, deep),
        )
        out = _export_named([s_decl, f_decl, proj_user], [proj_user.name])
        env = from_export(StringIO(out))
        assert s_name in env.declarations
        assert proj_user.name in env.declarations

    def test_meta_line_escapes_special_characters(self):
        from rpylean.exporter import _meta_line
        import json

        line = _meta_line('4.0"bad', 'abc\\def')
        parsed = json.loads(line)
        assert parsed["meta"]["lean"]["version"] == '4.0"bad'
        assert parsed["meta"]["lean"]["githash"] == 'abc\\def'
