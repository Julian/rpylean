"""Unit tests for `rpylean._objects._dag.FlatDAG`."""

from rpython.rlib.rbigint import rbigint
import pytest

from rpylean._objects._dag import (
    DAG_FORALL,
    DAG_LAM,
    DAG_SHARED_BIT,
    FlatDAG,
)
from rpylean._objects._exprs import (
    _BINDER_DEFAULT,
    _BINDER_IMPLICIT,
    _BINDER_INSTANCE,
    _mk_bvar,
    _mk_litnat,
    _mk_litstr,
)
from rpylean._objects._flat_names import FlatNames, OutOfOrderDAG
from rpylean.objects import (
    LEVEL_ONE,
    LEVEL_ZERO,
    App,
    Binder,
    Const,
    ForAll,
    Lambda,
    Let,
    Name,
    Proj,
    syntactic_eq,
)


class TestFlatDAG(object):
    def test_all_node_kinds_and_materialize_roundtrip(self):
        u_name = Name.simple("u")
        v_name = Name.simple("v")
        w_name = Name.simple("w")
        f_name = Name.simple("f")
        s_name = Name.simple("Prod")
        x_name = Name.simple("x")
        y_name = Name.simple("y")

        u_lvl = u_name.as_level_param()
        v_lvl = v_name.as_level_param()
        w_lvl = w_name.as_level_param()

        names = [Name.ANONYMOUS, f_name, s_name, x_name, y_name]
        levels = [LEVEL_ZERO, LEVEL_ONE, u_lvl, v_lvl, w_lvl]
        dag = FlatDAG(16, names, levels)
        try:
            # 0: BVar(0)
            dag.set_bvar(0, 0)
            assert dag.loose_bvar_range(0) == 1
            assert not dag.has_level_param(0)
            assert syntactic_eq(dag.materialize(0), _mk_bvar(0))

            # 1: Sort(u)
            dag.set_sort(1, 2, True)
            assert dag.loose_bvar_range(1) == 0
            assert dag.has_level_param(1)
            assert syntactic_eq(dag.materialize(1), u_lvl.sort())

            # 2: Const0(f)
            dag.set_const0(2, 1)
            assert syntactic_eq(dag.materialize(2), f_name.const())

            # 3: Const1(f, [u])
            dag.set_const1(3, 1, 2, True)
            assert dag.has_level_param(3)
            assert syntactic_eq(dag.materialize(3), Const(f_name, [u_lvl]))

            # 4: Const2(f, [0, v])
            dag.set_const2(4, 1, 0, 3, True)
            assert dag.has_level_param(4)
            assert syntactic_eq(
                dag.materialize(4), Const(f_name, [LEVEL_ZERO, v_lvl]),
            )

            # 5: Const3(f, [u, v, w])
            dag.set_const_many(5, 1, [2, 3, 4], True)
            assert dag.has_level_param(5)
            assert syntactic_eq(
                dag.materialize(5), Const(f_name, [u_lvl, v_lvl, w_lvl]),
            )

            # 6: App(Const0(f), BVar(0)) with unshared bit
            dag.set_app(6, 2, 0, sbit=0)
            assert dag.loose_bvar_range(6) == 1
            assert not dag.is_shared(6)
            m6 = dag.materialize(6)
            assert syntactic_eq(m6, App(f_name.const(), _mk_bvar(0)))

            # 7: Lambda(implicit, x : Sort(u) => App(f, BVar(0)))
            dag.set_binder(7, DAG_LAM, _BINDER_IMPLICIT, 3, 1, 6)
            assert dag.loose_bvar_range(7) == 0
            assert dag.has_level_param(7)
            m7 = dag.materialize(7)
            expected7 = Lambda(
                Binder(Name.ANONYMOUS, u_lvl.sort(), style=_BINDER_IMPLICIT),
                App(f_name.const(), _mk_bvar(0)),
            )
            assert syntactic_eq(m7, expected7)

            # 8: ForAll(instance, y : Sort(1) => BVar(0))
            dag.set_sort(9, 1, False)
            dag.set_binder(8, DAG_FORALL, _BINDER_INSTANCE, 4, 9, 0)
            assert dag.loose_bvar_range(8) == 0
            assert not dag.has_level_param(8)
            expected8 = ForAll(
                Binder(Name.ANONYMOUS, LEVEL_ONE.sort(), style=_BINDER_INSTANCE),
                _mk_bvar(0),
            )
            assert syntactic_eq(dag.materialize(8), expected8)

            # 10: Proj(Prod, 1, BVar(0))
            dag.set_proj(10, 2, 1, 0)
            assert dag.loose_bvar_range(10) == 1
            assert syntactic_eq(
                dag.materialize(10), Proj(s_name, 1, _mk_bvar(0)),
            )

            # 11: Let(x : Sort(1) := Const0(f) in App(f, BVar(0)))
            dag.set_let(11, 3, 9, 2, 6)
            assert dag.loose_bvar_range(11) == 0
            assert syntactic_eq(
                dag.materialize(11),
                Let(Name.ANONYMOUS, LEVEL_ONE.sort(), f_name.const(),
                    App(f_name.const(), _mk_bvar(0))),
            )

            # 12..13: LitNat and LitStr
            ln = _mk_litnat(rbigint.fromint(42))
            ls = _mk_litstr("hello")
            dag.set_lit(12, ln)
            dag.set_lit(13, ls)
            assert dag.materialize(12) is ln
            assert dag.materialize(13) is ls

            # Shared node identity preservation across multiple materialize calls
            dag.set_app(14, 2, 2, sbit=DAG_SHARED_BIT)
            dag.set_app(15, 14, 14, sbit=0)
            m15 = dag.materialize(15)
            assert isinstance(m15, App)
            assert m15.fn is m15.arg
        finally:
            dag.free()

    def test_deep_chain_materializes_iteratively_and_grows(self):
        names = [Name.ANONYMOUS, Name.simple("f")]
        levels = [LEVEL_ZERO]
        dag = FlatDAG(16, names, levels)
        try:
            dag.set_const0(0, 1)
            depth = 2000
            for i in range(1, depth + 1):
                dag.set_app(i, 0, i - 1, sbit=0)
            assert dag.cap >= depth + 1
            e = dag.materialize(depth)
            cur = e
            for _ in range(depth):
                assert isinstance(cur, App)
                cur = cur.arg
            assert syntactic_eq(cur, Name.simple("f").const())
        finally:
            dag.free()

    def test_end_to_end_parse_and_check_via_flat_dag(self):
        from StringIO import StringIO

        from rpylean._parser._refcount import RefCountTable
        from rpylean.exceptions import TypeMismatch
        from rpylean.parser import EnvironmentBuilder, prescan_refcounts

        ndjson = "\n".join([
            '{"in":1,"str":{"pre":0,"str":"P"}}',
            '{"in":2,"str":{"pre":0,"str":"x"}}',
            '{"in":3,"str":{"pre":0,"str":"id_prop"}}',
            '{"in":4,"str":{"pre":0,"str":"bad_thm"}}',
            '{"ie":0,"sort":0}',
            '{"bvar":0,"ie":1}',
            '{"bvar":1,"ie":2}',
            '{"forallE":{"binderInfo":"default","body":2,"name":2,"type":1},"ie":3}',
            '{"ie":4,"lam":{"binderInfo":"default","body":1,"name":2,"type":1}}',
            '{"forallE":{"binderInfo":"default","body":3,"name":1,"type":0},"ie":5}',
            '{"ie":6,"lam":{"binderInfo":"default","body":4,"name":1,"type":0}}',
            '{"thm":{"all":[3],"levelParams":[],"name":3,"type":5,"value":6}}',
            '{"thm":{"all":[4],"levelParams":[],"name":4,"type":5,"value":0}}',
            "",
        ])
        rc = prescan_refcounts(StringIO(ndjson))
        assert isinstance(rc, RefCountTable)
        builder = EnvironmentBuilder()
        builder.set_refcount(rc, keep_binder_names=False)
        try:
            assert builder.dag is not None
            assert builder.exprs == []
            builder.consume(StringIO(ndjson))
            env = builder.env
            assert env.dag is builder.dag
            d_ok = env["id_prop"]
            assert d_ok.kind.value is None
            assert d_ok.kind.value_id == 6
            assert env.type_check_one(d_ok, measure=False).error is None

            d_bad = env["bad_thm"]
            assert d_bad.kind.value is None
            res_bad = env.type_check_one(d_bad, measure=False)
            assert isinstance(res_bad.error, TypeMismatch)
        finally:
            rc.free()
            if builder.env.dag is not None:
                builder.env.dag.free()

    def test_export_anon_forall_assigns_distinct_fvar_ids(self):
        from rpylean._kernel._arena import ExprArena
        from rpylean.objects import ForAll

        names = [Name.ANONYMOUS]
        levels = [LEVEL_ZERO]
        dag = FlatDAG(8, names, levels)
        arena = ExprArena()
        try:
            dag.set_sort(0, 0, False)
            dag.set_binder(1, DAG_FORALL, _BINDER_DEFAULT, 0, 0, 0)
            dag.set_binder(2, DAG_FORALL, _BINDER_DEFAULT, 0, 0, 1)
            h = arena.import_dag(dag, 2)
            exported = arena.export_expr(h)
            assert isinstance(exported, ForAll)
            assert isinstance(exported.body, ForAll)
            b1 = exported.get_binder()
            b2 = exported.body.get_binder()
            assert b1.fvar().id != b2.fvar().id
        finally:
            arena.free()
            dag.free()

    def test_parallel_dag_preparse_and_consume(self, tmpdir):
        from rpython.rlib import streamio

        from rpylean.exceptions import TypeMismatch
        from rpylean.parser import EnvironmentBuilder, try_prescan_dag

        lines = [
            '{"meta":{"format":{"version":"3.2.0"}}}',
            '{"in":1,"str":{"pre":0,"str":"P"}}',
            '{"in":2,"str":{"pre":0,"str":"x"}}',
            '{"in":3,"str":{"pre":0,"str":"id_prop"}}',
            '{"in":4,"str":{"pre":0,"str":"bad_thm"}}',
            '{"in":5,"str":{"pre":0,"str":"f"}}',
            '{"il":1,"succ":0}',
            '{"ie":0,"sort":0}',
            '{"bvar":0,"ie":1}',
            '{"bvar":1,"ie":2}',
            '{"forallE":{"binderInfo":"default","body":2,"name":2,"type":1},"ie":3}',
            '{"ie":4,"lam":{"binderInfo":"default","body":1,"name":2,"type":1}}',
            '{"forallE":{"binderInfo":"default","body":3,"name":1,"type":0},"ie":5}',
            '{"ie":6,"lam":{"binderInfo":"default","body":4,"name":1,"type":0}}',
            '{"const":{"name":3,"us":[]},"ie":7}',
            '{"app":{"arg":0,"fn":7},"ie":8}',
            '{"thm":{"all":[3],"levelParams":[],"name":3,"type":5,"value":6}}',
            '{"thm":{"all":[4],"levelParams":[],"name":4,"type":5,"value":0}}',
            "",
        ]
        p = tmpdir.join("parallel_dag.ndjson")
        p.write("\n".join(lines))
        f = streamio.open_file_as_stream(str(p), "r", 0)
        preparse = None
        builder = EnvironmentBuilder()
        try:
            preparse = try_prescan_dag(f, jobs=2, min_parallel_bytes=1)
            assert preparse is not None
            from rpylean import parser as _parser
            _parser.validate_export_metadata(f)
            builder.consume_preparsed_dag(preparse)
            preparse.free()
            preparse = None
            env = builder.env
            assert env.dag is not None
            d_ok = env["id_prop"]
            assert d_ok.kind.value is None
            assert d_ok.kind.value_id == 6
            assert env.type_check_one(d_ok, measure=False).error is None
            d_bad = env["bad_thm"]
            res_bad = env.type_check_one(d_bad, measure=False)
            assert isinstance(res_bad.error, TypeMismatch)
            # Unused binder-only names ("P"=1, "x"=2, "f"=5) stayed lazy in
            # FlatNames rather than being eagerly materialized into `names`.
            assert builder.names[1] is Name.ANONYMOUS
            assert builder.names[2] is Name.ANONYMOUS
            assert builder.get_name(1) == Name.simple("P")
            assert builder.get_name(5) == Name.simple("f")
        finally:
            if preparse is not None:
                preparse.free()
            if builder.env.dag is not None:
                builder.env.dag.free()
            f.close()

    def test_flat_names_str_and_num_lazy(self):
        from StringIO import StringIO

        from rpylean.parser import EnvironmentBuilder, prescan_refcounts

        ndjson = "\n".join([
            '{"in":1,"str":{"pre":0,"str":"Foo"}}',
            '{"in":2,"num":{"i":7,"pre":1}}',
            '{"in":3,"str":{"pre":2,"str":"bar"}}',
            '{"in":4,"str":{"pre":0,"str":"unused_binder"}}',
            '{"ie":0,"sort":0}',
            '{"thm":{"all":[3],"levelParams":[],"name":3,"type":0,"value":0}}',
            "",
        ])
        rc = prescan_refcounts(StringIO(ndjson))
        builder = EnvironmentBuilder()
        builder.set_refcount(rc, keep_binder_names=False)
        try:
            builder.consume(StringIO(ndjson))
            assert builder.names[3] == Name.simple("Foo").num_child_int(7).child("bar")
            # Unused name 4 was never materialized into `builder.names`.
            assert len(builder.names) <= 4 or builder.names[4] is Name.ANONYMOUS
            assert builder.get_name(4) == Name.simple("unused_binder")
        finally:
            builder.env.close()
            rc.free()

    def test_free_resets_capacities_and_cache(self):
        names = [Name.ANONYMOUS, Name.simple("f")]
        levels = [LEVEL_ZERO]
        dag = FlatDAG(8, names, levels)
        dag.set_const0(0, 1)
        dag.set_bvar(1, 0)
        dag.set_app(2, 0, 1, sbit=DAG_SHARED_BIT)
        dag.materialize(2)
        assert dag.cap >= 8
        assert len(dag._mat_cache) > 0
        dag.free()
        assert dag.cap == 0
        assert dag.let_cap == 0
        assert dag.proj_cap == 0
        assert dag.level_ids_cap == 0
        assert dag._mat_cache == {}

    def test_compacting_flat_dag_reclaims_proofs_across_windows(self):
        from StringIO import StringIO

        from rpylean.parser import (
            DeclarationHook,
            EnvironmentBuilder,
            prescan_refcounts,
        )

        # Window 0: Prop (ie=0), P->P type (ie=5), proof lam (ie=6), thm id_prop1.
        # Window 1: reuses ie=5 from window 0 (cross-window live ref!), new proof
        #   lam (ie=7..9) with a letE, thm id_prop2 (proof-only nodes reclaimed!).
        # Window 2: def id_def reusing ie=5 from window 0 and new body (ie=10..12)
        #   so its body is promoted to live and survives finish_compacting().
        ndjson = "\n".join([
            '{"in":1,"str":{"pre":0,"str":"P"}}',
            '{"in":2,"str":{"pre":0,"str":"x"}}',
            '{"in":3,"str":{"pre":0,"str":"id_prop1"}}',
            '{"in":4,"str":{"pre":0,"str":"id_prop2"}}',
            '{"in":5,"str":{"pre":0,"str":"id_def"}}',
            '{"in":6,"str":{"pre":0,"str":"use_def"}}',
            '{"ie":0,"sort":0}',
            '{"bvar":0,"ie":1}',
            '{"bvar":1,"ie":2}',
            '{"forallE":{"binderInfo":"default","body":2,"name":2,"type":1},"ie":3}',
            '{"ie":4,"lam":{"binderInfo":"default","body":1,"name":2,"type":1}}',
            '{"forallE":{"binderInfo":"default","body":3,"name":1,"type":0},"ie":5}',
            '{"ie":6,"lam":{"binderInfo":"default","body":4,"name":1,"type":0}}',
            '{"thm":{"all":[3],"levelParams":[],"name":3,"type":5,"value":6}}',
            # Second theorem with fresh proof nodes (ie=7..10) including letE
            '{"bvar":0,"ie":7}',
            '{"ie":8,"letE":{"body":7,"name":2,"nondep":false,"type":2,"value":7}}',
            '{"ie":9,"lam":{"binderInfo":"default","body":8,"name":2,"type":1}}',
            '{"ie":10,"lam":{"binderInfo":"default","body":9,"name":1,"type":0}}',
            '{"thm":{"all":[4],"levelParams":[],"name":4,"type":5,"value":10}}',
            # Persistent definition reusing ie=5 (type) and building fresh value
            '{"ie":11,"lam":{"binderInfo":"default","body":1,"name":2,"type":1}}',
            '{"ie":12,"lam":{"binderInfo":"default","body":11,"name":1,"type":0}}',
            '{"def":{"all":[5],"hints":"abbrev","levelParams":[],"name":5,"safety":"safe","type":5,"value":12}}',
            # Final theorem whose proof unfolds id_def (requires id_def's live value!)
            '{"const":{"name":5,"us":[]},"ie":13}',
            '{"thm":{"all":[6],"levelParams":[],"name":6,"type":5,"value":13}}',
            "",
        ])

        class CheckingHook(DeclarationHook):
            def __init__(self, env):
                self.env = env
                self.checked = 0

            def on_declaration(self, decl):
                res = self.env.type_check_one(decl, measure=False)
                assert res.error is None, "failed %s: %r" % (decl.name.str(), res.error)
                decl.drop_checked_value()
                self.checked += 1
                return False

        rc = prescan_refcounts(StringIO(ndjson))
        builder = EnvironmentBuilder()
        builder.set_refcount(
            rc, compact_proofs=True, scratch_threshold=4,
            keep_binder_names=False,
        )
        try:
            dag = builder.dag
            assert dag is not None
            assert dag.compacting
            hook = CheckingHook(builder.env)
            builder.consume(StringIO(ndjson), hook=hook)
            assert hook.checked == 4
            # Scratch reset must have fired at least twice with threshold=4.
            assert dag.scratch_ie_base > 0
            # Live slab should hold far fewer nodes than total ie count (14)
            # because proof-only nodes (6, 7, 8, 9, 10, 13) were never promoted.
            assert 0 < dag.live_len < 14
            # All persistent decl type/value IDs live in [0, scratch_base).
            env = builder.env
            assert 0 <= env["id_prop1"].type_id < dag.scratch_base
            assert env["id_prop1"].kind.value_id == -1
            assert 0 <= env["id_def"].type_id < dag.scratch_base
            assert 0 <= env["id_def"].kind.value_id < dag.scratch_base
            # After release_pools() unmaps the scratch tail, live decls remain valid.
            builder.release_pools()
            assert not dag.compacting
            assert env.type_check_one(env["id_def"], measure=False).error is None
        finally:
            rc.free()
            builder.env.close()

    def test_parallel_compacting_dag_resets_scratch_between_waves(self, tmpdir):
        """ParallelRunner with compacting FlatDAG flushes waves synchronously
        at chunk boundaries and reclaims checked proof-only scratch nodes."""
        from rpython.rlib import streamio

        from rpylean._runner._batch import ParallelRunner
        from rpylean.display import BufferTokenWriter
        from rpylean.parser import (
            EnvironmentBuilder,
            prescan_refcounts,
            try_prescan_dag,
            validate_export_metadata,
        )

        # Build a multi-chunk (> 256 KB) stream with shared cross-wave proof
        # subexpressions, valid theorems, a persistent definition, and one
        # intentionally failing theorem.
        lines = [
            '{"meta":{"format":{"version":"3.2.0"}}}',
            '{"in":1,"str":{"pre":0,"str":"P"}}',
            '{"in":2,"str":{"pre":0,"str":"x"}}',
            '{"il":1,"succ":0}',
            '{"ie":0,"sort":0}',
            '{"bvar":0,"ie":1}',
            '{"bvar":1,"ie":2}',
            '{"forallE":{"binderInfo":"default","body":2,"name":2,"type":1},"ie":3}',
            '{"ie":4,"lam":{"binderInfo":"default","body":1,"name":2,"type":1}}',
            '{"forallE":{"binderInfo":"default","body":3,"name":1,"type":0},"ie":5}',
            # Shared proof body (ie=6) used across multiple waves, plus a
            # persistent definition promoted to the live slab:
            '{"ie":6,"lam":{"binderInfo":"default","body":4,"name":1,"type":0}}',
            '{"in":3,"str":{"pre":0,"str":"id_def"}}',
            '{"def":{"all":[3],"hints":{"regular":1},"levelParams":[],"name":3,"safety":"safe","type":5,"value":6}}',
        ]
        nidx = 4
        eidx = 7
        # Pad with enough theorems (each with its own proof wrapper) to span
        # multiple 256 KB stream chunks so `on_chunk_end()` triggers wave
        # flushes and `reset_scratch()` mid-file.
        n_thms = 1800
        for i in range(n_thms):
            tname = "thm_long_padding_name_for_chunk_boundary_%04d" % i
            lines.append('{"in":%d,"str":{"pre":0,"str":"%s"}}' % (nidx, tname))
            # Unique proof-only wrapper per theorem: (λ _ : Prop => ie6) Prop
            # Wait: simplest valid proof of `∀ P : Prop, ∀ x : P, P` is `ie6`,
            # or a fresh beta-equivalent lam: `λ P : Prop => λ x : P => x`.
            lines.append('{"ie":%d,"lam":{"binderInfo":"default","body":1,"name":2,"type":1}}' % eidx)
            lines.append('{"ie":%d,"lam":{"binderInfo":"default","body":%d,"name":1,"type":0}}' % (eidx + 1, eidx))
            val_id = 0 if i == 900 else (6 if i % 5 == 0 else eidx + 1)
            lines.append('{"thm":{"all":[%d],"levelParams":[],"name":%d,"type":5,"value":%d}}' % (nidx, nidx, val_id))
            nidx += 1
            eidx += 2
        lines.append("")
        p = tmpdir.join("parallel_compact.ndjson")
        p.write("\n".join(lines))

        # Verify max_parallel_bytes gate triggers fallback to None.
        f = streamio.open_file_as_stream(str(p), "r", 0)
        try:
            assert try_prescan_dag(f, jobs=2, min_parallel_bytes=1, max_parallel_bytes=1) is None
        finally:
            f.close()

        f1 = streamio.open_file_as_stream(str(p), "r", 0)
        try:
            validate_export_metadata(f1)
            rc = prescan_refcounts(f1)
        finally:
            f1.close()

        builder = EnvironmentBuilder()
        builder.set_refcount(
            rc, compact_proofs=True,
            scratch_threshold=64, parallel_compact=True,
            keep_binder_names=False,
        )
        outw = BufferTokenWriter()
        errw = BufferTokenWriter()
        runner = ParallelRunner(
            env=builder.env,
            stdoutw=outw,
            stderrw=errw,
            slow_secs=-1.0,
            filter_match=None,
            filter_names=None,
            abort_at=0,
            jobs=2,
            print_mode="none",
            batch_size=64,
            min_fork_decls=4,
        )
        f2 = streamio.open_file_as_stream(str(p), "r", 0)
        try:
            dag = builder.dag
            assert dag is not None
            assert dag.compacting
            validate_export_metadata(f2)
            builder.consume(f2, hook=runner)
            runner.finish()
            builder.release_pools()
            assert runner.n_checked == n_thms + 1
            assert runner.failures == 1
            # Scratch must have been reset between parallel waves!
            assert dag.scratch_ie_base > 0
            # Proof-only nodes stayed out of the live slab, while id_def stayed live.
            assert 0 < dag.live_len < 100
            env = builder.env
            assert 0 <= env["id_def"].kind.value_id < dag.scratch_base
            assert env.type_check_one(env["id_def"], measure=False).error is None
        finally:
            runner.abort()
            rc.free()
            builder.env.close()
            f2.close()

    def test_check_definition_after_lazy_value_materialization(self):
        from StringIO import StringIO

        from rpylean.parser import EnvironmentBuilder, prescan_refcounts

        # A Definition checked AFTER another declaration lazily materialized
        # its `wk.value` (while `decl.type` is still None with
        # `decl.type_id >= 0`) must still dispatch to `check_value_dag` instead
        # of calling `check_value(None, wk.value)`.
        ndjson = "\n".join([
            '{"in":1,"str":{"pre":0,"str":"P"}}',
            '{"in":2,"str":{"pre":0,"str":"x"}}',
            '{"in":3,"str":{"pre":0,"str":"id_def"}}',
            '{"ie":0,"sort":0}',
            '{"bvar":0,"ie":1}',
            '{"bvar":1,"ie":2}',
            '{"forallE":{"binderInfo":"default","body":2,"name":2,"type":1},"ie":3}',
            '{"ie":4,"lam":{"binderInfo":"default","body":1,"name":2,"type":1}}',
            '{"forallE":{"binderInfo":"default","body":3,"name":1,"type":0},"ie":5}',
            '{"ie":6,"lam":{"binderInfo":"default","body":4,"name":1,"type":0}}',
            '{"def":{"all":[3],"hints":{"regular":1},"levelParams":[],"name":3,"safety":"safe","type":5,"value":6}}',
            "",
        ])
        rc = prescan_refcounts(StringIO(ndjson))
        builder = EnvironmentBuilder()
        builder.set_refcount(rc, keep_binder_names=False)
        try:
            builder.consume(StringIO(ndjson))
            env = builder.env
            decl = env["id_def"]
            assert decl.type is None and decl.type_id == 5
            assert decl.kind.value is None and decl.kind.value_id == 6
            # Simulate a later declaration materializing `id_def`'s value first.
            val = env.dag.materialize(decl.kind.value_id)
            decl.kind.value = val
            assert val is not None
            assert decl.type is None
            assert env.type_check_one(decl, measure=False).error is None
        finally:
            rc.free()
            builder.env.close()

    def test_flat_names_deep_materialize_iterative_and_cycle_guard(self):
        depth = 5500
        fn = FlatNames(64)
        try:
            fn.set_str(1, 0, "root", 0, 4)
            for i in range(2, depth + 1):
                if i % 2 == 0:
                    fn.set_num(i, i - 1, i)
                else:
                    fn.set_str(i, i - 1, "s", 0, 1)
            names = [Name.ANONYMOUS]
            leaf = fn.materialize(depth, names)
            assert len(names) == depth + 1
            assert names[depth] is leaf
            assert names[1] is Name.simple("root")
            cur = leaf
            steps = 0
            while not cur.is_anonymous():
                cur = cur.parent
                steps += 1
            assert steps == depth

            # Out-of-order parent (parent_id > nidx) materializes cleanly.
            fn2 = FlatNames(64)
            try:
                fn2.set_str(10, 0, "Root", 0, 4)
                fn2.set_str(4, 10, "Child", 0, 5)
                names2 = [Name.ANONYMOUS]
                assert fn2.materialize(4, names2) == Name.simple("Root").child("Child")
                assert names2[10] == Name.simple("Root")

                # Self-loop, 2-cycle, and negative index raise OutOfOrderDAG.
                fn2.set_str(1, 1, "self", 0, 4)
                with pytest.raises(OutOfOrderDAG):
                    fn2.materialize(1, names2)
                fn2.set_str(2, 3, "a", 0, 1)
                fn2.set_str(3, 2, "b", 0, 1)
                with pytest.raises(OutOfOrderDAG):
                    fn2.materialize(2, names2)
                with pytest.raises(OutOfOrderDAG):
                    fn2.materialize(-1, names2)
            finally:
                fn2.free()
        finally:
            fn.free()

    def test_parallel_dag_preparse_remainder_record_kinds(self, tmpdir):
        """Exercise `consume_preparsed_dag` remainder-buffer parsing across
        compact rare records (`in`, `il`, `const2+`, `letE`, `proj`, `natVal`,
        `strVal`, `def`, `thm`, `opaque`) and general-fallback lines (escaped
        names, whitespace/reordered `app`/`lam`/`forallE`, `mdata`, `axiom`,
        `inductive`), both with and without a `DeclarationHook`."""
        from StringIO import StringIO

        from rpython.rlib import streamio

        from rpylean.parser import (
            DeclarationHook,
            EnvironmentBuilder,
            try_prescan_dag,
            validate_export_metadata,
        )

        body_lines = [
            '{"in":1,"str":{"pre":0,"str":"T"}}',
            '{"in":2,"str":{"pre":1,"str":"x"}}',
            '{"in":3,"num":{"i":9,"pre":1}}',
            '{"in":4,"str":{"pre":0,"str":"esc\\"name"}}',
            '{"in":5,"str":{"pre":0,"str":"u"}}',
            '{"in":6,"str":{"pre":0,"str":"v"}}',
            '{"in":7,"str":{"pre":0,"str":"ax1"}}',
            '{"in":8,"str":{"pre":0,"str":"d1"}}',
            '{"in":9,"str":{"pre":0,"str":"t1"}}',
            '{"in":10,"str":{"pre":0,"str":"op1"}}',
            '{"in":11,"str":{"pre":0,"str":"t2"}}',
            '{"il":1,"param":5}',
            '{"il":2,"param":6}',
            '{"il":3,"succ":1}',
            '{"il":4,"max":[1,2]}',
            '{"il":5,"imax":[3,4]}',
            '{"ie":0,"sort":0}',
            '{"ie":1,"sort":5}',
            '{"bvar":0,"ie":2}',
            '{"const":{"name":1,"us":[]},"ie":3}',
            '{"const":{"name":1,"us":[1]},"ie":4}',
            '{"const":{"name":1,"us":[1,2]},"ie":5}',
            '{"const":{"name":1,"us":[1,2,3]},"ie":6}',
            '{"app":{"arg":2,"fn":3},"ie":7}',
            # Non-canonical whitespace/reordered app, lam, forallE -> rem_buf
            ' { "ie" : 8 , "app" : { "fn" : 4 , "arg" : 7 } } ',
            ' { "ie" : 9 , "lam" : { "type" : 0 , "name" : 2 , "body" : 8 , "binderInfo" : "default" } } ',
            ' { "forallE" : { "type" : 0 , "name" : 2 , "body" : 9 , "binderInfo" : "implicit" } , "ie" : 10 } ',
            '{"ie":11,"letE":{"body":2,"name":2,"nondep":false,"type":0,"value":3}}',
            '{"ie":12,"proj":{"idx":0,"struct":7,"typeName":1}}',
            '{"ie":13,"natVal":"42"}',
            '{"ie":14,"strVal":"plain_str"}',
            '{"ie":15,"strVal":"esc \\"str\\""}',
            '{"ie":16,"mdata":{"data":{"k":1},"expr":10}}',
            '{"app":{"arg":6,"fn":5},"ie":17}',
            '{"app":{"arg":13,"fn":17},"ie":18}',
            '{"axiom":{"isUnsafe":false,"levelParams":[5,6],"name":7,"type":16}}',
            '{"def":{"all":[8],"hints":"abbrev","levelParams":[5],"name":8,"safety":"safe","type":1,"value":11}}',
            '{"thm":{"all":[9],"levelParams":[],"name":9,"type":0,"value":12}}',
            '{"opaque":{"all":[10],"isUnsafe":false,"levelParams":[],"name":10,"type":14,"value":15}}',
            '{"thm":{"levelParams":[],"name":11,"type":1,"value":18}}',
        ]
        body = "\n".join(body_lines) + "\n"
        full = '{"meta":{"format":{"version":"3.2.0"}}}\n' + body
        p = tmpdir.join("rem_kinds.ndjson")
        p.write(full)

        b_serial = EnvironmentBuilder(keep_binder_names=False, materialize_decls=False)
        b_serial.consume(StringIO(body))

        class CountingHook(DeclarationHook):
            def __init__(self):
                self.names = []

            def on_declaration(self, decl):
                self.names.append(decl.name)
                return False

        for use_hook in (False, True):
            f = streamio.open_file_as_stream(str(p), "r", 0)
            preparse = None
            b_par = EnvironmentBuilder(keep_binder_names=False, materialize_decls=False)
            try:
                preparse = try_prescan_dag(f, jobs=2, min_parallel_bytes=1)
                assert preparse is not None
                validate_export_metadata(f)
                hook = CountingHook() if use_hook else None
                b_par.consume_preparsed_dag(preparse, hook=hook)
                preparse.free()
                preparse = None
                assert len(b_par.declarations) == len(b_serial.declarations) == 5
                if hook is not None:
                    assert hook.names == [d.name for d in b_serial.declarations]
                assert b_par.levels == b_serial.levels
                assert b_par.get_name(3) == b_serial.get_name(3)
                assert b_par.get_name(4) == b_serial.get_name(4)
                for d_p, d_s in zip(b_par.declarations, b_serial.declarations):
                    assert d_p.name == d_s.name
                    assert d_p.levels == d_s.levels
                    assert syntactic_eq(
                        b_par.dag.materialize(d_p.type_id),
                        b_serial.dag.materialize(d_s.type_id),
                    )
                    if getattr(d_s.kind, "value_id", -1) >= 0:
                        assert syntactic_eq(
                            b_par.dag.materialize(d_p.kind.value_id),
                            b_serial.dag.materialize(d_s.kind.value_id),
                        )
            finally:
                if preparse is not None:
                    preparse.free()
                b_par.env.close()
                f.close()
        b_serial.env.close()

    def test_deduplicated_accessors_and_shared_mmap_constant(self):
        from rpylean._objects import _dag, _flat_names

        assert not hasattr(FlatDAG, "node_tag")
        assert not hasattr(FlatDAG, "node_lbr")
        assert not hasattr(FlatDAG, "node_binder_name")
        assert _dag._MMAP_MIN_BYTES == _flat_names._MMAP_MIN_BYTES

        x = Name.simple("x")
        dag = FlatDAG(8, [Name.ANONYMOUS, x], [LEVEL_ZERO])
        try:
            assert not dag.has_binder_names()
            dag.enable_binder_names()
            assert dag.has_binder_names()
            dag.set_sort(0, 0, False)
            dag.set_bvar(1, 0)
            dag.set_binder(2, DAG_LAM, _BINDER_DEFAULT, 1, 0, 1)
            assert dag.tag(2) == FlatDAG.TAG_LAM
            assert dag.loose_bvar_range(1) == 1
            assert dag.loose_bvar_range(2) == 0
            assert dag.binder_name(2) is x
        finally:
            dag.free()

    def test_mixin_surface_intern_roundtrip_and_has_bvar_lt(self):
        from rpylean._objects import _dag, _dag_expr, _dag_prop, _dag_tags

        assert _dag.DAG_APP == _dag_tags.DAG_APP
        assert _dag.DAG_SHARED_BIT == _dag_tags.DAG_SHARED_BIT
        assert hasattr(FlatDAG, "propagate_up_to")
        assert hasattr(FlatDAG, "free_prop_scratch")
        assert hasattr(FlatDAG, "intern_expr")
        assert hasattr(FlatDAG, "materialize")
        assert hasattr(FlatDAG, "has_bvar_lt")
        assert hasattr(_dag_prop._FlatDAGPropMixin, "propagate_up_to")
        assert hasattr(_dag_expr._FlatDAGExprMixin, "intern_expr")

        x = Name.simple("x")
        y = Name.simple("y")
        expr = Lambda(
            Binder(x, LEVEL_ZERO.sort(), style=_BINDER_IMPLICIT),
            Let(y, LEVEL_ZERO.sort(), _mk_bvar(0), App(_mk_bvar(0), _mk_bvar(1))),
        )
        dag = FlatDAG.new_interning(16)
        try:
            dag.enable_binder_names()
            nid = dag.intern_expr(expr)
            assert nid > 0
            assert not dag.has_bvar_lt(nid, 1)
            body_nid = dag.node_b(nid)
            assert dag.has_bvar_lt(body_nid, 1)
            assert not dag.has_bvar_lt(body_nid, 1, depth=1)
            mat = dag.materialize(nid)
            assert syntactic_eq(mat, expr)
            assert isinstance(mat, Lambda)
            assert mat.name == x
            assert isinstance(mat.body, Let)
            assert mat.body.name == y
        finally:
            dag.free()
