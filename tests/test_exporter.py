"""
Tests for `rpylean.exporter` (lean4export 3.2.0 NDJSON emission).
"""

from StringIO import StringIO

import pytest

from rpylean import exporter
from rpylean.environment import Environment
from rpylean.exporter import Exporter
from rpylean.objects import (
    HINT_ABBREV,
    HINT_OPAQUE,
    PROP,
    SAFETY_PARTIAL,
    SAFETY_SAFE,
    TYPE,
    Binder,
    BVar,
    Lambda,
    Name,
    RecRule,
    arrow,
)
from rpylean.parser import from_export_str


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

        out = exporter.to_str([
            pub, unsafe_ax, internal_unused, internal_dep, uses_internal,
        ])
        env = from_export_str(out)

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

        out = exporter.to_str([ax, dfn, reg_def, op, thm])
        env = from_export_str(out)

        assert set(env.declarations.keys()) == {
            Name.simple("A"),
            Name.simple("D"),
            Name.simple("R"),
            Name.simple("O"),
            Name.simple("T"),
        }
        assert env.declarations[Name.simple("D")].kind.hint == HINT_ABBREV
        assert env.declarations[Name.simple("R")].kind.hint == 7
        assert env.declarations[Name.simple("R")].safety == SAFETY_PARTIAL
        assert env.declarations[Name.simple("O")].kind.value is not None

    def test_inductive_unsafe_flag_preserved(self):
        """Inductives, constructors, and recursors must emit their actual `isUnsafe` flag."""
        unit_name = Name.simple("UUnit")
        mk_name = unit_name.child("mk")
        rec_name = unit_name.child("rec")

        mk = mk_name.constructor(type=unit_name.const(), is_unsafe=True)
        rec = rec_name.recursor(
            type=TYPE,
            rules=[RecRule(ctor_name=mk_name, num_fields=0, rhs=PROP)],
            num_motives=1, num_minors=1,
            k=True, all=[unit_name], is_unsafe=True,
        )
        ind = unit_name.inductive(
            type=TYPE, constructors=[mk], recursors=[rec], is_unsafe=True,
        )

        out = exporter.to_str([ind, mk, rec], [unit_name])
        ind_lines = [l for l in out.splitlines() if l.startswith('{"inductive":')]
        assert len(ind_lines) == 1
        assert '"isUnsafe":false' not in ind_lines[0]
        assert ind_lines[0].count('"isUnsafe":true') == 3

        env = from_export_str(out)
        assert env.declarations[unit_name].is_unsafe()
        assert env.declarations[mk_name].is_unsafe()
        assert env.declarations[rec_name].is_unsafe()

    def test_safe_inductive_roundtrips_and_typechecks(self):
        unit_name = Name.simple("MyUnit")
        mk = unit_name.child("mk").constructor(type=unit_name.const())
        ind = unit_name.structure(type=TYPE, constructor=mk)
        src_env = Environment.having([ind])
        src_env.add_recursors(ind)

        out = src_env.to_export_str()
        env = from_export_str(out)
        errors = list(env.type_check())
        assert errors == [], [str(e) for e in errors]
        assert not env.declarations[unit_name].is_unsafe()
        assert not env.declarations[mk.name].is_unsafe()
        assert not env.declarations[unit_name.child("rec")].is_unsafe()

    def test_dump_named_emits_transitive_deps_in_order(self):
        a = Name.simple("A").axiom(type=TYPE)
        b = Name.simple("B").definition(type=TYPE, value=a.const(), hint=HINT_OPAQUE)
        c = Name.simple("C").axiom(type=TYPE)

        out = exporter.to_str([a, b, c], [Name.simple("B")])
        env = from_export_str(out)
        assert Name.simple("A") in env.declarations
        assert Name.simple("B") in env.declarations
        assert Name.simple("C") not in env.declarations
        assert list(env.type_check()) == []

    def test_mutual_inductive_roundtrips_without_duplicate_recursors(self):
        """Regression: mutual inductives must emit each recursor once, not k times."""
        even = Name.simple("Even")
        odd = Name.simple("Odd")
        ez = even.child("zero")
        es = even.child("succ")
        os_ = odd.child("succ")
        erec = even.child("rec")
        orec = odd.child("rec")

        c_ez = ez.constructor(type=even.const(), cidx=0)
        c_es = es.constructor(type=arrow(odd.const(), even.const()), cidx=1)
        c_os = os_.constructor(type=arrow(even.const(), odd.const()), cidx=0)
        r_e = erec.recursor(
            type=PROP, rules=[RecRule(ez, 0, PROP)],
            num_motives=2, num_minors=3, all=[even, odd],
        )
        r_o = orec.recursor(
            type=PROP, rules=[RecRule(os_, 1, PROP)],
            num_motives=2, num_minors=3, all=[even, odd],
        )
        ind_e = even.inductive(
            type=TYPE, constructors=[c_ez, c_es], recursors=[r_e], all=[even, odd],
        )
        ind_o = odd.inductive(
            type=TYPE, constructors=[c_os], recursors=[r_o], all=[even, odd],
        )

        out = exporter.to_str([ind_e, c_ez, c_es, r_e, ind_o, c_os, r_o])
        env = from_export_str(out)
        assert even in env.declarations and odd in env.declarations
        assert erec in env.declarations and orec in env.declarations

    def test_proj_struct_dependency_and_deep_dag_export(self):
        """Proj.struct_name is exported as a dep, and deep/DAG ASTs don't overflow."""
        from rpylean.objects import App

        s_name = Name.simple("Box")
        s_decl = s_name.axiom(type=TYPE)
        f_decl = Name.simple("f").axiom(type=TYPE)
        # Deep chain (1200 nested Apps) + shared DAG (30 doublings = 2^30 paths)
        dag = f_decl.const()
        for _ in range(30):
            dag = App(dag, dag)
        deep = dag
        for _ in range(1200):
            deep = App(f_decl.const(), deep)
        proj_user = Name.simple("useProj").definition(
            type=TYPE, value=s_name.proj(0, deep),
        )
        out = exporter.to_str([s_decl, f_decl, proj_user], [proj_user.name])
        env = from_export_str(out)
        assert s_name in env.declarations
        assert proj_user.name in env.declarations

    def test_meta_line_escapes_special_characters(self):
        import json

        from rpylean.exporter import _meta_line

        line = _meta_line('4.0"bad', 'abc\\def')
        parsed = json.loads(line)
        assert parsed["meta"]["lean"]["version"] == '4.0"bad'
        assert parsed["meta"]["lean"]["githash"] == 'abc\\def'

    def test_register_all_export_and_deterministic_order(self):
        a = Name.simple("Alpha").axiom(type=TYPE)
        b = Name.simple("Beta").axiom(type=TYPE)
        c = Name.simple("Gamma").axiom(type=TYPE)

        buf = StringIO()
        exp = Exporter(buf)
        exp.register_all([c, a, b])
        exp.export()
        env = from_export_str(buf.getvalue())
        assert [d.name for d in env.all()] == [c.name, a.name, b.name]

        # Re-registering an existing name preserves its position in _order
        # and uses the updated declaration.
        a_updated = Name.simple("Alpha").axiom(type=PROP)
        buf2 = StringIO()
        exp2 = Exporter(buf2)
        exp2.register_all([a, b, a_updated])
        exp2.export()
        env2 = from_export_str(buf2.getvalue())
        assert [d.name for d in env2.all()] == [a.name, b.name]
        assert env2["Alpha"].type == PROP

        # Named export emits only the requested root (and its deps).
        buf3 = StringIO()
        exp3 = Exporter(buf3)
        exp3.register_all([a, b])
        exp3.export([b.name])
        env3 = from_export_str(buf3.getvalue())
        assert [d.name for d in env3.all()] == [b.name]

    def test_environment_export_and_to_export_str(self):
        a = Name.simple("A").axiom(type=TYPE)
        b = Name.simple("B").definition(type=TYPE, value=a.const())
        c = Name.simple("C").axiom(type=TYPE)
        env = Environment.having([a, b, c])

        full = from_export_str(env.to_export_str())
        assert [d.name for d in full.all()] == [a.name, b.name, c.name]

        subset = from_export_str(env.to_export_str([b.name]))
        assert [d.name for d in subset.all()] == [a.name, b.name]

        stream = StringIO()
        env.export(stream)
        assert stream.getvalue() == env.to_export_str()

        # Unordered environments (index == -1) emit deterministically in name
        # order and agree byte-for-byte between export() and to_export_str().
        z_decl = Name.simple("Zeta").axiom(type=TYPE)
        a_decl = Name.simple("Alpha").axiom(type=TYPE)
        unordered = Environment()
        unordered.register_declaration(z_decl, ordered=False)
        unordered.register_declaration(a_decl, ordered=False)
        unordered_stream = StringIO()
        unordered.export(unordered_stream)
        assert unordered_stream.getvalue() == unordered.to_export_str()
        roundtripped = from_export_str(unordered_stream.getvalue())
        assert [d.name for d in roundtripped.all()] == [a_decl.name, z_decl.name]

    def test_uninterned_levels_deduplicate_and_json_keys_are_sorted(self):
        from collections import OrderedDict
        import json

        from rpylean.objects import LevelParam, LevelSucc

        u = Name.simple("u")
        interned_u1 = u.level().succ()
        uninterned_u1 = LevelSucc(LevelParam(u))
        assert interned_u1 is not uninterned_u1

        d1 = Name.simple("D1").axiom(type=interned_u1.sort(), levels=[u])
        d2 = Name.simple("D2").axiom(type=uninterned_u1.sort(), levels=[u])
        out = exporter.to_str([d1, d2])

        succ_lines = [l for l in out.splitlines() if '"succ":' in l]
        assert len(succ_lines) == 1

        def check_sorted_keys(obj):
            if isinstance(obj, OrderedDict):
                keys = list(obj.keys())
                assert keys == sorted(keys), "unsorted JSON keys: %r" % (keys,)
                for v in obj.values():
                    check_sorted_keys(v)
            elif isinstance(obj, list):
                for item in obj:
                    check_sorted_keys(item)

        for line in out.splitlines():
            check_sorted_keys(json.loads(line, object_pairs_hook=OrderedDict))

    def test_mixed_borrowed_dag_and_ast_decl_preserves_dag_and_binders(self):
        """Exporting an Environment with a borrowed non-interning FlatDAG plus
        AST-only declarations must neither mutate the borrowed DAG nor lose
        binder names."""
        from rpylean.objects import syntactic_eq

        ax = Name.simple("A1").axiom(type=TYPE)
        dfn = Name.simple("D1").definition(type=TYPE, value=ax.const())
        env = from_export_str(exporter.to_str([ax, dfn]))
        try:
            assert env.dag is not None
            assert not env.dag._intern_mode
            orig_type = env.dag.materialize(env["D1"].type_id)
            orig_val = env.dag.materialize(env["D1"].kind.value_id)

            alpha = Name.simple("alpha")
            ast_thm = Name.simple("AstThm").theorem(
                type=PROP,
                value=Lambda(Binder.default(alpha, PROP), BVar(0)),
            )
            env.register_declaration(ast_thm)
            assert ast_thm.type_id == -1
            assert ast_thm.kind.value_id == -1

            out = env.to_export_str()
            # Borrowed env.dag nodes remained intact.
            assert syntactic_eq(env.dag.materialize(env["D1"].type_id), orig_type)
            assert syntactic_eq(env.dag.materialize(env["D1"].kind.value_id), orig_val)

            rt = from_export_str(out)
            try:
                assert Name.simple("A1") in rt.declarations
                assert Name.simple("D1") in rt.declarations
                assert Name.simple("AstThm") in rt.declarations
                rt_val = rt["AstThm"].kind.value
                assert isinstance(rt_val, Lambda)
                assert rt_val.name == alpha
            finally:
                rt.close()
        finally:
            env.close()

    def test_environment_having_export_preserves_binder_names(self):
        p = Name.simple("p")
        thm = Name.simple("T").theorem(
            type=PROP,
            value=Lambda(Binder.default(p, PROP), BVar(0)),
        )
        env = Environment.having([thm])
        try:
            assert env.dag is not None
            assert not env.dag.has_binder_names()
            rt = from_export_str(env.to_export_str())
            try:
                rt_val = rt["T"].kind.value
                assert isinstance(rt_val, Lambda)
                assert rt_val.name == p
            finally:
                rt.close()
        finally:
            env.close()

    def test_export_unsupported_fvar_raises_runtime_error(self):
        fv = Name.simple("x").binder(PROP).fvar()
        bad = Name.simple("BadFV").axiom(type=fv)
        with pytest.raises(RuntimeError):
            exporter.to_str([bad])


class TestDependencyHelpers(object):
    def _intern(self, dag, decl):
        decl.type_id = dag.intern_expr(decl.type)
        decl.kind.intern_into(dag)
        return decl

    def test_enqueue_dep_deduplicates_in_order(self):
        from rpylean.exporter import enqueue_dep
        from rpylean.objects import name_dict

        a = Name.simple("A")
        b = Name.simple("B")
        out = []
        seen = name_dict()
        enqueue_dep(a, out, seen)
        enqueue_dep(b, out, seen)
        enqueue_dep(a, out, seen)
        assert out == [a, b]

    def test_collect_decl_deps_and_enqueuer_cover_all_kinds(self):
        from rpython.rlib.rbigint import rbigint

        from rpylean.exporter import DeclDepEnqueuer, collect_decl_deps
        from rpylean.objects import App, FlatDAG, LitNat, LitStr, name_dict

        dag = FlatDAG.new_interning(64)
        try:
            a = Name.simple("A")
            b = Name.simple("B")
            c = Name.simple("C")
            box = Name.simple("Box")
            peer = Name.simple("Peer")
            rhs_dep = Name.simple("RhsDep")

            # Definition with mutual `all`, Proj, LitNat, and LitStr deps.
            dfn = self._intern(dag, Name.simple("D").definition(
                type=a.const(),
                value=App(
                    box.proj(0, LitNat(rbigint.fromint(3))),
                    LitStr("hi"),
                ),
                all=[Name.simple("D"), peer],
            ))
            queue = []
            seen = name_dict()
            lit_flags = [False, False]
            collect_decl_deps(dfn, dag, queue, seen, lit_flags)
            assert lit_flags == [True, True]
            assert a in queue
            assert box in queue
            assert peer in queue
            assert Name.simple("Nat") in queue
            assert Name.simple("String") in queue
            assert Name.simple("ByteArray") in queue
            assert Name.simple("Array") in queue
            assert Name.simple("List") in queue
            assert Name.simple("UInt8") in queue
            assert Name.from_str("UInt8.ofNat") in queue

            # Theorem + Opaque (with value and with dropped value_id=-1).
            opq_val = Name.simple("OpqVal")
            thm = self._intern(dag, Name.simple("T").theorem(
                type=a.const(), value=b.const(),
            ))
            thm_dropped = Name.simple("T2").theorem(
                type=None, value=None, type_id=dag.intern_expr(c.const()),
                value_id=-1,
            )
            opq = self._intern(dag, Name.simple("O").opaque(
                type=a.const(), value=opq_val.const(),
            ))
            opq_dropped = Name.simple("O2").opaque(
                type=None, value=None, type_id=dag.intern_expr(c.const()),
                value_id=-1,
            )
            q2 = []
            s2 = name_dict()
            enq = DeclDepEnqueuer(dag, q2, s2)
            for d in [thm, thm_dropped, opq, opq_dropped]:
                enq.enqueue(d)
            assert q2 == [a, b, c, opq_val]

            # Inductive (mutual + nested recs + ctors), Constructor, Recursor.
            ind1 = Name.simple("Ind1")
            ind2 = Name.simple("Ind2")
            mk1 = ind1.child("mk")
            ind_decl = self._intern(dag, ind1.inductive(
                type=TYPE,
                all=[ind1, ind2],
                num_nested=2,
                ctor_names=[mk1],
            ))
            ctor_decl = self._intern(dag, mk1.constructor(
                type=a.const(), induct=ind1,
            ))
            rec_decl = self._intern(dag, ind1.child("rec").recursor(
                type=PROP,
                all=[ind1, ind2],
                rules=[RecRule(mk1, 0, rhs_dep.const())],
            ))
            q3 = []
            s3 = name_dict()
            collect_decl_deps(ind_decl, dag, q3, s3)
            assert q3 == [
                ind1, ind1.child("rec"),
                ind2, ind2.child("rec"),
                ind1.child("rec_1"), ind1.child("rec_2"),
                mk1,
            ]

            q4 = []
            s4 = name_dict()
            collect_decl_deps(ctor_decl, dag, q4, s4)
            assert q4 == [a, ind1]

            q5 = []
            s5 = name_dict()
            collect_decl_deps(rec_decl, dag, q5, s5)
            assert q5 == [ind1, ind2, mk1, rhs_dep]
        finally:
            dag.free()

    def test_lit_prelude_roots_order_and_filtering(self):
        from rpylean.exporter import lit_prelude_roots
        from rpylean.objects import name_dict

        nat = Name.simple("Nat")
        string = Name.simple("String")
        byte_array = Name.simple("ByteArray")
        array = Name.simple("Array")
        list_nm = Name.simple("List")
        uint8 = Name.simple("UInt8")
        uint8_of_nat = Name.from_str("UInt8.ofNat")

        decls = name_dict()
        for nm in [nat, string, byte_array, array, list_nm, uint8, uint8_of_nat]:
            decls[nm] = nm.axiom(type=TYPE)

        assert lit_prelude_roots(decls, [False, False, False]) == []
        assert lit_prelude_roots(decls, [True, False, False]) == [nat]
        assert lit_prelude_roots(decls, [False, True, False]) == [
            string, byte_array, array, list_nm, uint8, uint8_of_nat,
        ]
        assert lit_prelude_roots(decls, [False, False, True]) == [
            byte_array, array, list_nm, uint8, uint8_of_nat,
        ]
        assert lit_prelude_roots(decls, [True, True, True]) == [
            nat, string, byte_array, array, list_nm, uint8, uint8_of_nat,
        ]

        partial = name_dict()
        partial[string] = decls[string]
        partial[byte_array] = decls[byte_array]
        assert lit_prelude_roots(partial, [True, True, True]) == [string, byte_array]

        # collect_decl_deps tracks LitByteArray via lit_flags[2].
        from rpylean._objects._dag import FlatDAG
        from rpylean.exporter import collect_decl_deps
        from rpylean.objects import LitByteArray

        dag = FlatDAG.new_interning(16)
        try:
            ba_def = self._intern(dag, Name.simple("baDef").definition(
                type=byte_array.const(), value=LitByteArray("\xab\xcd"),
            ))
            q = []
            seen = name_dict()
            flags = [False, False, False]
            collect_decl_deps(ba_def, dag, q, seen, flags)
            assert flags == [False, False, True]
            assert byte_array in q
            assert uint8_of_nat in q
        finally:
            dag.free()
