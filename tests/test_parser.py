"""
Tests of the lean4export NDJSON parser.

The parser now applies each line directly to an EnvironmentBuilder via
its ``register_*`` methods, so these tests assert on the resulting
builder state rather than on intermediate AST nodes.
"""

from StringIO import StringIO

from rpython.rlib.rbigint import rbigint
import pytest

from rpylean import parser
from rpylean.objects import (
    LEVEL_ZERO,
    SAFETY_PARTIAL,
    SAFETY_SAFE,
    SAFETY_UNSAFE,
    BVar,
    LitByteArray,
    LitNat,
    LitStr,
    Name,
)
from rpylean.parser import EnvironmentBuilder


def parse(source):
    """Parse an NDJSON snippet (no metadata header) into a fresh builder."""
    return parser.from_str(source)


def _reference_prescan(body):
    """Independent stdlib-json oracle computing saturating expression refcounts."""
    import json

    rc = parser.RefCountTable(64)
    for line in body.splitlines():
        line = line.strip()
        if not line:
            continue
        obj = json.loads(line)
        if "in" in obj or "il" in obj:
            continue
        if "ie" in obj:
            rc.ensure(obj["ie"])
            if "app" in obj:
                rc.bump(obj["app"]["fn"])
                rc.bump(obj["app"]["arg"])
            elif "lam" in obj:
                rc.bump(obj["lam"]["type"])
                rc.bump(obj["lam"]["body"])
            elif "forallE" in obj:
                rc.bump(obj["forallE"]["type"])
                rc.bump(obj["forallE"]["body"])
            elif "letE" in obj:
                rc.bump(obj["letE"]["type"])
                rc.bump(obj["letE"]["value"])
                rc.bump(obj["letE"]["body"])
            elif "proj" in obj:
                rc.bump(obj["proj"]["struct"])
            elif "mdata" in obj:
                rc.bump(obj["mdata"]["expr"])
        elif "thm" in obj or "def" in obj or "opaque" in obj:
            d = obj.get("thm") or obj.get("def") or obj.get("opaque")
            rc.bump(d["type"])
            rc.bump(d["value"])
        elif "axiom" in obj or "quot" in obj:
            d = obj.get("axiom") or obj.get("quot")
            rc.bump(d["type"])
        elif "inductive" in obj:
            ind = obj["inductive"]
            for t in ind.get("types", []):
                rc.bump(t["type"])
            for c in ind.get("ctors", []):
                rc.bump(c["type"])
            for r in ind.get("recs", []):
                rc.bump(r["type"])
                for rule in r.get("rules", []):
                    rc.bump(rule["rhs"])
        elif "rec" in obj:
            r = obj["rec"]
            rc.bump(r["type"])
            for rule in r.get("rules", []):
                rc.bump(rule["rhs"])
    return rc


def test_names():
    builder = parse(
        """
        {"in":1,"str":{"pre":0,"str":"MyTrue"}}
        {"in":2,"str":{"pre":1,"str":"intro"}}
        """,
    )
    assert builder.names == [
        Name.ANONYMOUS,
        Name.of(["MyTrue"]),
        Name.of(["MyTrue", "intro"]),
    ]


def test_sort_expr():
    builder = parse('{"ie":0,"sort":0}')
    assert builder.exprs == [LEVEL_ZERO.sort()]


def test_bvar_expr_disc_first():
    """Lines may emit the discriminator before ``"ie"`` — `{"bvar":N,"ie":N}`."""
    builder = parse('{"bvar":3,"ie":0}')
    assert builder.exprs == [BVar(id=3)]


def test_lambda_strict_implicit():
    builder = parse(
        """
        {"in":1,"str":{"pre":0,"str":"a"}}
        {"bvar":0,"ie":0}
        {"ie":1,"lam":{"binderInfo":"strictImplicit","body":0,"name":1,"type":0}}
        """,
    )
    assert builder.names[1] == Name.of(["a"])
    assert len(builder.exprs) == 2
    assert builder.exprs[0] == BVar(id=0)


def test_axiom():
    builder = parse(
        """
        {"in":1,"str":{"pre":0,"str":"ax"}}
        {"il":1,"succ":0}
        {"ie":0,"sort":1}
        {"axiom":{"levelParams":[1],"name":1,"type":0}}
        """,
    )
    assert len(builder.declarations) == 1
    decl = builder.declarations[0]
    assert decl.name == Name.of(["ax"])


def test_opaque():
    builder = parse(
        """
        {"in":1,"str":{"pre":0,"str":"foo"}}
        {"il":1,"succ":0}
        {"ie":0,"sort":1}
        {"ie":1,"sort":0}
        {"opaque":{"all":[1],"isUnsafe":false,"levelParams":[1],"name":1,"type":0,"value":1}}
        """,
    )
    assert len(builder.declarations) == 1
    assert builder.declarations[0].name == Name.of(["foo"])


def test_large_litnat():
    builder = parse('{"ie":0,"natVal":"18446744073709551616"}')
    assert builder.exprs == [
        LitNat(val=rbigint.fromlong(18446744073709551616)),
    ]


def test_empty():
    """An empty body parses to an empty builder."""
    builder = parse("")
    assert len(builder.names) == 1  # just Name.ANONYMOUS
    assert len(builder.exprs) == 0
    assert builder.levels == [LEVEL_ZERO]
    assert len(builder.declarations) == 0


def test_wrong_version():
    for v in ("2.0.0", "3.1.0"):
        with pytest.raises(parser.ExportVersionError):
            parser.validate_export_metadata(
                StringIO('{"meta":{"format":{"version":"%s"}}}\n' % v),
            )


def test_metadata_format_takes_precedence_over_exporter():
    # Key order must not let `exporter.version` (e.g. Lean 4.38.0) overwrite
    # `format.version` (3.2.0), nor let a matching `exporter.version` mask a
    # mismatched `format.version`.
    for line in (
        '{"meta":{"exporter":{"name":"leanexport","version":"4.38.0"},"format":{"version":"3.2.0"}}}\n',
        '{"meta":{"format":{"version":"3.2.0"},"exporter":{"name":"leanexport","version":"4.38.0"}}}\n',
        '{"meta":{"format":{},"exporter":{"name":"leanexport","version":"4.38.0"}}}\n',
        '{"meta":{"format":{"version":"3.2.0"},"exporter":"leanexport"}}\n',
        '{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"}}}\n',
        '{"meta":{}}\n',
        '{}\n',
    ):
        parser.validate_export_metadata(StringIO(line))

    for bad in (
        '{"meta":{"format":{"version":"2.0.0"},"exporter":{"name":"lean4export","version":"3.2.0"}}}\n',
        '{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"2.0.0"}}}\n',
        '{"meta":{"exporter":{"name":"lean4export","version":"2.0.0"}}}\n',
    ):
        with pytest.raises(parser.ExportVersionError) as exc:
            parser.validate_export_metadata(StringIO(bad))
        assert exc.value.got == "2.0.0"


def test_totally_empty():
    with pytest.raises(parser.ExportVersionError):
        parser.validate_export_metadata(StringIO(""))


def test_mdata_unwraps_inner_expr_and_prescans():
    body = "\n".join([
        '{"in":1,"str":{"pre":0,"str":"P"}}',
        '{"il":1,"succ":0}',
        '{"ie":0,"sort":1}',
        '{"ie":1,"mdata":{"data":{"float":1.5,"exp":-2e+3,"flag":true,"nil":null,"arr":[1,false],"nested":{"esc\\"k":"v"}},"expr":0}}',
        '{"mdata":{"expr":1,"data":{}},"ie":2}',
        '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":2}}',
    ]) + "\n"

    with _reference_prescan(body) as exp_rc, \
            parser.prescan_refcounts(StringIO(body)) as got_rc:
        assert got_rc == exp_rc

        b = EnvironmentBuilder()
        b.set_refcount(got_rc)
        b.consume(StringIO(body))
        assert len(b.declarations) == 1
        assert b.declarations[0].name == Name.simple("P")
        assert b.declarations[0].type == b.levels[1].sort()


def test_mdata_missing_expr_rejected():
    from rpylean.exceptions import MalformedLine

    with pytest.raises(MalformedLine):
        parse('{"ie":0,"mdata":{"data":{}}}')
    with pytest.raises(MalformedLine):
        parser.prescan_refcounts(StringIO('{"ie":0,"mdata":{"data":{}}}\n'))


class TestSafety(object):
    def test_definition_safety(self):
        builder = parse(
            """
            {"in":1,"str":{"pre":0,"str":"T"}}
            {"in":2,"str":{"pre":0,"str":"s"}}
            {"in":3,"str":{"pre":0,"str":"u"}}
            {"in":4,"str":{"pre":0,"str":"p"}}
            {"ie":0,"sort":0}
            {"const":{"name":1,"us":[]},"ie":1}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
            {"def":{"all":[2],"hints":"opaque","levelParams":[],"name":2,"safety":"safe","type":1,"value":1}}
            {"def":{"all":[3],"hints":"opaque","levelParams":[],"name":3,"safety":"unsafe","type":1,"value":1}}
            {"def":{"all":[4],"hints":"opaque","levelParams":[],"name":4,"safety":"partial","type":1,"value":1}}
            """,
        )
        env = builder.env
        assert env["s"].safety == SAFETY_SAFE
        assert env["u"].safety == SAFETY_UNSAFE
        assert env["p"].safety == SAFETY_PARTIAL
        assert env["s"].kind.all is None
        assert [env[n].index for n in ("T", "s", "u", "p")] == [0, 1, 2, 3]
        # An unsafe definition forms a block by itself; nothing else does.
        assert env["u"].group == 2
        assert env["s"].group == -1
        assert env["p"].group == -1

    def test_mutual_definition_block(self):
        builder = parse(
            """
            {"in":1,"str":{"pre":0,"str":"T"}}
            {"in":2,"str":{"pre":0,"str":"ping"}}
            {"in":3,"str":{"pre":0,"str":"pong"}}
            {"ie":0,"sort":0}
            {"const":{"name":1,"us":[]},"ie":1}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
            {"def":{"all":[2,3],"hints":"opaque","levelParams":[],"name":2,"safety":"partial","type":1,"value":1}}
            {"def":{"all":[2,3],"hints":"opaque","levelParams":[],"name":3,"safety":"partial","type":1,"value":1}}
            """,
        )
        env = builder.env
        assert env["ping"].kind.all == [Name.simple("ping"), Name.simple("pong")]
        assert env["ping"].group == env["pong"].group == 1

    def test_unsafe_axiom_and_opaque(self):
        builder = parse(
            """
            {"in":1,"str":{"pre":0,"str":"T"}}
            {"in":2,"str":{"pre":0,"str":"ax"}}
            {"in":3,"str":{"pre":0,"str":"op"}}
            {"ie":0,"sort":0}
            {"const":{"name":1,"us":[]},"ie":1}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
            {"axiom":{"isUnsafe":true,"levelParams":[],"name":2,"type":1}}
            {"opaque":{"all":[3],"isUnsafe":true,"levelParams":[],"name":3,"type":1,"value":1}}
            """,
        )
        env = builder.env
        assert env["ax"].is_unsafe()
        assert env["op"].is_unsafe()
        assert not env["T"].is_unsafe()

    def test_inductive_block_shares_a_group(self):
        builder = parse(
            """
            {"in":1,"str":{"pre":0,"str":"MyTrue"}}
            {"in":2,"str":{"pre":1,"str":"intro"}}
            {"in":3,"str":{"pre":1,"str":"rec"}}
            {"in":4,"str":{"pre":0,"str":"motive"}}
            {"in":5,"str":{"pre":0,"str":"t"}}
            {"ie":0,"sort":0}
            {"const":{"name":1,"us":[]},"ie":1}
            {"ie":2,"sort":0}
            {"bvar":0,"ie":3}
            {"forallE":{"binderInfo":"default","body":3,"name":5,"type":1},"ie":4}
            {"forallE":{"binderInfo":"default","body":4,"name":4,"type":2},"ie":5}
            {"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[],"name":3,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":5}],"types":[{"all":[1],"ctors":[2],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
            """,
        )
        env = builder.env
        groups = [env[n].group for n in ("MyTrue", "MyTrue.intro", "MyTrue.rec")]
        assert groups == [0, 0, 0]
        assert sorted(env[n].index for n in ("MyTrue", "MyTrue.intro", "MyTrue.rec")) == [0, 1, 2]


def test_prescan_refcounts_matches_scan_builder():
    body = "\n".join([
        '{"in":1,"str":{"pre":0,"str":"MyTrue"}}',
        '{"in":2,"str":{"pre":1,"str":"intro"}}',
        '{"in":3,"str":{"pre":1,"str":"rec"}}',
        '{"in":4,"str":{"pre":0,"str":"x"}}',
        '{"in":5,"str":{"pre":0,"str":"d"}}',
        '{"in":6,"str":{"pre":0,"str":"t"}}',
        '{"il":1,"succ":0}',
        '{"ie":0,"sort":0}',
        '{"const":{"name":1,"us":[]},"ie":1}',
        '{"bvar":0,"ie":2}',
        '{"app":{"arg":2,"fn":1},"ie":3}',
        '{"ie":4,"lam":{"binderInfo":"default","body":3,"name":4,"type":1}}',
        '{"forallE":{"binderInfo":"implicit","body":3,"name":4,"type":1},"ie":5}',
        '{"ie":6,"letE":{"body":2,"name":4,"nondep":false,"type":1,"value":3}}',
        '{"ie":7,"proj":{"idx":0,"struct":3,"typeName":1}}',
        '{"ie":8,"natVal":"42"}',
        '{"ie":9,"strVal":"hello \\"type\\":1"}',
        # Whitespace + reordered keys fallback
        ' { "ie" : 10 , "app" : { "fn" : 4 , "arg" : 5 } } ',
        '{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[],"name":3,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[{"ctor":2,"nfields":0,"rhs":4}],"type":5}],"types":[{"all":[1],"ctors":[2],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}',
        '{"def":{"all":[5],"hints":{"regular":1},"levelParams":[],"name":5,"safety":"safe","type":5,"value":6}}',
        '{"thm":{"levelParams":[],"name":6,"type":0,"value":7}}',
    ]) + "\n"
    with _reference_prescan(body) as exp_rc, \
            parser.prescan_refcounts(StringIO(body)) as got:
        assert got == exp_rc


class _TinyChunkStream(object):
    def __init__(self, data, step):
        self._data = data
        self._pos = 0
        self._step = step

    def read(self, n):
        end = self._pos + self._step
        if end > len(self._data):
            end = len(self._data)
        chunk = self._data[self._pos:end]
        self._pos = end
        return chunk


def test_chunked_consume_and_prescan_boundary_splits():
    body = (
        '{"in":1,"str":{"pre":0,"str":"P"}}\r\n'
        '{"ie":0,"sort":0}\r\n'
        '{"const":{"name":1,"us":[]},"ie":1}\n'
        '{"axiom":{"levelParams":[],"name":1,"type":0}}'
    )
    for step in (1, 2, 7, 19, 37, 4096):
        with parser.prescan_refcounts(_TinyChunkStream(body, step)) as rc:
            b = EnvironmentBuilder()
            b.set_refcount(rc)
            b.consume(_TinyChunkStream(body, step))
            assert len(b.declarations) == 1
            assert b.declarations[0].name == Name.simple("P")


def test_compact_fast_paths_all_record_kinds():
    """Verify word-matched compact parse and prescan match general parser across
    all canonical lean4export 3.2.0 record formats (including thm with 'all',
    def hints/safety/mutual, opaque, strVal, byteArrayVal, in:str/num, il,
    letE, proj, etc.)."""
    body = "\n".join([
        '{"in":1,"str":{"pre":0,"str":"T"}}',
        '{"in":2,"str":{"pre":1,"str":"x"}}',
        '{"in":3,"num":{"i":7,"pre":1}}',
        '{"in":4,"str":{"pre":0,"str":"d1"}}',
        '{"in":5,"str":{"pre":0,"str":"d2"}}',
        '{"in":6,"str":{"pre":0,"str":"d3"}}',
        '{"in":7,"str":{"pre":0,"str":"t1"}}',
        '{"in":8,"str":{"pre":0,"str":"t2"}}',
        '{"in":9,"str":{"pre":0,"str":"op1"}}',
        '{"in":10,"str":{"pre":0,"str":"op2"}}',
        '{"in":11,"str":{"pre":0,"str":"u"}}',
        '{"in":12,"str":{"pre":0,"str":"v"}}',
        '{"in":13,"str":{"pre":0,"str":"esc\\"name"}}',
        '{"il":1,"param":11}',
        '{"il":2,"param":12}',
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
        '{"ie":8,"lam":{"binderInfo":"default","body":7,"name":2,"type":0}}',
        '{"ie":9,"lam":{"binderInfo":"implicit","body":7,"name":2,"type":0}}',
        '{"ie":10,"lam":{"binderInfo":"instImplicit","body":7,"name":2,"type":0}}',
        '{"ie":11,"lam":{"binderInfo":"strictImplicit","body":7,"name":2,"type":0}}',
        '{"forallE":{"binderInfo":"default","body":7,"name":2,"type":0},"ie":12}',
        '{"forallE":{"binderInfo":"instImplicit","body":7,"name":2,"type":0},"ie":13}',
        '{"ie":14,"letE":{"body":2,"name":2,"nondep":false,"type":0,"value":3}}',
        '{"ie":15,"letE":{"body":2,"name":2,"nondep":true,"type":0,"value":3}}',
        '{"ie":16,"proj":{"idx":1,"struct":7,"typeName":1}}',
        '{"ie":17,"natVal":"123456"}',
        '{"ie":18,"strVal":"plain_text"}',
        '{"ie":19,"strVal":"escaped \\"quote\\""}',
        '{"byteArrayVal":"00abff","ie":20}',
        '{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":0,"value":8}}',
        '{"def":{"all":[5,6],"hints":{"regular":42},"levelParams":[11],"name":5,"safety":"partial","type":0,"value":9}}',
        '{"def":{"all":[5,6],"hints":"opaque","levelParams":[11,12],"name":6,"safety":"unsafe","type":0,"value":10}}',
        '{"thm":{"all":[7],"levelParams":[],"name":7,"type":0,"value":11}}',
        '{"thm":{"levelParams":[11],"name":8,"type":12,"value":13}}',
        '{"opaque":{"all":[9],"isUnsafe":false,"levelParams":[],"name":9,"type":14,"value":15}}',
        '{"opaque":{"isUnsafe":true,"levelParams":[11],"name":10,"type":16,"value":18}}',
    ]) + "\n"
    # Verify prescan_refcounts matches independent JSON oracle identically
    with _reference_prescan(body) as exp_rc, \
            parser.prescan_refcounts(StringIO(body)) as got_rc:
        assert got_rc == exp_rc

        # Verify compact-parsed builder matches general-parsed builder identically
        b_compact = EnvironmentBuilder()
        b_compact.set_refcount(got_rc)
        b_compact.consume(StringIO(body))

    b_general = EnvironmentBuilder()
    for line in body.splitlines():
        cur = parser.Cursor(line)
        parser.parse_cursor_general(cur, b_general)

    assert len(b_compact.declarations) == len(b_general.declarations) == 7
    assert b_compact.names == b_general.names
    assert b_compact.levels == b_general.levels
    for d1, d2 in zip(b_compact.declarations, b_general.declarations):
        assert d1.name == d2.name
        assert d1.levels == d2.levels
        assert d1.safety == d2.safety
        assert d1.type == d2.type
        assert d1.group == d2.group
    assert b_compact.env["d1"].kind.all is None
    assert b_compact.env["d2"].kind.all == [Name.simple("d2"), Name.simple("d3")]
    assert b_compact.env["d2"].kind.hint == 42
    assert b_compact.env["op1"].is_unsafe() is False
    assert b_compact.env["op2"].is_unsafe() is True
    assert b_general.exprs[18] == LitStr("plain_text")
    assert b_general.exprs[19] == LitStr('escaped "quote"')
    assert b_general.exprs[20] == LitByteArray("\x00\xab\xff")
    # Also verify every unescaped compact line (excluding rare byteArrayVal) stays on fast path
    unescaped_lines = [
        l for l in body.splitlines()
        if '\\' not in l and '"byteArrayVal"' not in l
    ]
    compact_chunk = "\n".join(unescaped_lines) + "\n"
    with parser.RefCountTable(64) as rc_fast:
        assert parser._prescan_chunk_fast(
            compact_chunk, 0, len(compact_chunk), rc_fast,
        ) == len(compact_chunk)
    b_fast = EnvironmentBuilder()
    assert parser._parse_chunk_fast(
        compact_chunk, 0, len(compact_chunk), b_fast, False,
    ) == len(compact_chunk)

    # Also verify byteArrayVal referenced by declarations (both key orders) matches general parser
    ba_body = "\n".join([
        '{"in":1,"str":{"pre":0,"str":"b1"}}',
        '{"in":2,"str":{"pre":0,"str":"b2"}}',
        '{"ie":0,"sort":0}',
        '{"byteArrayVal":"00abff","ie":1}',
        '{"ie":2,"byteArrayVal":"deadbeef"}',
        '{"thm":{"levelParams":[],"name":1,"type":0,"value":1}}',
        '{"thm":{"levelParams":[],"name":2,"type":0,"value":2}}',
    ]) + "\n"
    with _reference_prescan(ba_body) as exp_rc, \
            parser.prescan_refcounts(StringIO(ba_body)) as got_rc:
        assert got_rc == exp_rc
        ba_compact = EnvironmentBuilder()
        ba_compact.set_refcount(got_rc)
        ba_compact.consume(StringIO(ba_body))
    ba_general = EnvironmentBuilder()
    for line in ba_body.splitlines():
        parser.parse_cursor_general(parser.Cursor(line), ba_general)
    assert ba_compact.env["b1"].kind.value == ba_general.env["b1"].kind.value == LitByteArray("\x00\xab\xff")
    assert ba_compact.env["b2"].kind.value == ba_general.env["b2"].kind.value == LitByteArray("\xde\xad\xbe\xef")


def test_prescan_malformed_const_does_not_cross_newline():
    """Regression: malformed compact `const` missing `]` must fall back cleanly
    instead of scanning past `\\n` into the next line."""
    from rpylean.exceptions import MalformedLine

    bad = (
        '{"const":{"name":1,"us":[1}\n'
        '{"const":{"name":2,"us":[]},"ie":0}\n'
    )
    with pytest.raises(MalformedLine):
        parser.prescan_refcounts(StringIO(bad))


def test_mutual_inductive_wires_recursors():
    """Regression: mutual inductive block members must wire both constructors
    and recursors back onto each `Inductive`."""
    builder = parse(
        """
        {"in":1,"str":{"pre":0,"str":"Even"}}
        {"in":2,"str":{"pre":0,"str":"Odd"}}
        {"in":3,"str":{"pre":1,"str":"zero"}}
        {"in":4,"str":{"pre":2,"str":"succ"}}
        {"in":5,"str":{"pre":1,"str":"rec"}}
        {"ie":0,"sort":0}
        {"const":{"name":1,"us":[]},"ie":1}
        {"const":{"name":2,"us":[]},"ie":2}
        {"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":3,"numFields":0,"numParams":0,"type":1},{"cidx":0,"induct":2,"isUnsafe":false,"levelParams":[],"name":4,"numFields":0,"numParams":0,"type":2}],"recs":[{"all":[1,2],"isUnsafe":false,"k":false,"levelParams":[],"name":5,"numIndices":0,"numMinors":0,"numMotives":2,"numParams":0,"rules":[],"type":0}],"types":[{"all":[1,2],"ctors":[3],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":true,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0},{"all":[1,2],"ctors":[4],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":true,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
        """,
    )
    env = builder.env
    even = env["Even"].kind
    odd = env["Odd"].kind
    rec = env["Even.rec"]
    assert [c.name for c in even.constructors] == [Name.from_str("Even.zero")]
    assert [c.name for c in odd.constructors] == [Name.from_str("Odd.succ")]
    assert even.recursors == [rec]
    assert odd.recursors == [rec]


def test_disc_first_expr_with_spaces_around_colon():
    builder = parse(' { "bvar" : 3 , "ie" : 0 } ')
    assert builder.exprs == [BVar(id=3)]


def test_swar_read_and_skip_uint_edge_cases():
    # Cover 1..10 digits, leading zeros, all delimiter byte classes (<0x30,
    # 0x3A..0x7F, 0x80..0xFF), and near-EOF lengths (p + 8 > end).
    cases = [
        ("0,xxxxxxx", 0, 1),
        ("9}xxxxxxx", 9, 1),
        ("42,xxxxxx", 42, 2),
        ("123}xxxxx", 123, 3),
        ("9876,xxxx", 9876, 4),
        ("54321}xxx", 54321, 5),
        ("123456,xx", 123456, 6),
        ("7654321}x", 7654321, 7),
        ("12345678,", 12345678, 8),
        ("99999999}", 99999999, 8),
        ("123456789,", 123456789, 9),
        ("1234567890}", 1234567890, 10),
        ("0007,xxxx", 7, 4),
        # Near-EOF (< 8 bytes remaining)
        ("0", 0, 1),
        ("7}", 7, 1),
        ("1234567", 1234567, 7),
        ("12345678", 12345678, 8),
        # High-bit & low-byte delimiters right after digits
        ("5\x00xxxxxxx", 5, 1),
        ("5\x2fxxxxxxx", 5, 1),
        ("5\x3axxxxxxx", 5, 1),
        ("5\x7fxxxxxxx", 5, 1),
        ("5\x80xxxxxxx", 5, 1),
        ("5\xafxxxxxxx", 5, 1),
        ("5\xb0xxxxxxx", 5, 1),
        ("5\xffxxxxxxx", 5, 1),
        ("123\xff56789", 123, 3),
    ]
    for buf, expected_val, expected_pos in cases:
        val, pos = parser._read_uint(buf, 0, len(buf))
        assert (val, pos) == (expected_val, expected_pos), (buf, val, pos)
        spos = parser._skip_uint(buf, 0, len(buf))
        assert spos == expected_pos, (buf, spos)

    # Non-digit at offset 0 across every byte value outside '0'..'9'
    for b in range(256):
        if 48 <= b <= 57:
            continue
        buf = chr(b) + "12345678"
        assert parser._read_uint(buf, 0, len(buf)) == (-1, 0), hex(b)
        assert parser._skip_uint(buf, 0, len(buf)) == -1, hex(b)
    assert parser._read_uint("", 0, 0) == (-1, 0)
    assert parser._skip_uint("", 0, 0) == -1


def test_swar_find_nl_every_offset():
    for off in range(17):
        buf = ("a" * off) + "\n" + ("b" * 16)
        assert parser._find_nl(buf, 0, len(buf)) == off + 1
    buf_no_nl = "x" * 20
    assert parser._find_nl(buf_no_nl, 0, len(buf_no_nl)) == len(buf_no_nl)


def test_refcount_table_saturating_u8():
    with parser.RefCountTable(16) as rc:
        rc.ensure(10)
        assert rc.get(0) == 0
        assert rc.get(99) == 0
        # Exact count up to 254, then saturate at 255
        for _ in range(254):
            rc.bump(0)
        assert rc.get(0) == 254
        rc.bump(0)
        assert rc.get(0) == 255

        # Saturation at 255: stays pinned forever across further bumps
        for _ in range(300):
            rc.bump(1)
        assert rc.get(1) == 255
    assert rc._freed is True


def test_refcount_table_context_manager_frees_on_exception():
    with pytest.raises(RuntimeError), parser.RefCountTable(16) as rc:
        rc.bump(0)
        raise RuntimeError("boom")
    assert rc._freed is True


def test_from_export_str():
    text = (
        '{"meta":{"format":{"version":"3.2.0"}}}\n'
        '{"in":1,"str":{"pre":0,"str":"P"}}\n'
        '{"ie":0,"sort":0}\n'
        '{"axiom":{"levelParams":[],"name":1,"type":0}}\n'
    )
    env = parser.from_export_str(text)
    assert Name.simple("P") in env.declarations
    assert env["P"].type == LEVEL_ZERO.sort()


def test_streaming_prescan_with_saturated_and_dead_exprs():
    # Create an export where expr 0 (`Prop`) is referenced 270 times (saturated
    # at 255), expr 1 is dead (rc == 0), and 273 app nodes chain together.
    lines = [
        '{"in":1,"str":{"pre":0,"str":"P"}}',
        '{"in":2,"str":{"pre":0,"str":"x"}}',
        '{"ie":0,"sort":0}',
        '{"ie":1,"sort":0}',  # never referenced (rc == 0)
    ]
    prev = 0
    for ie in range(2, 275):
        lines.append(
            '{"app":{"arg":0,"fn":%d},"ie":%d}' % (prev, ie)
        )
        prev = ie
    lines.append(
        '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":%d}}' % prev
    )
    body = "\n".join(lines) + "\n"

    with _reference_prescan(body) as exp_rc, \
            parser.prescan_refcounts(StringIO(body)) as rc:
        assert rc == exp_rc
        assert rc.get(0) == 255
        assert rc.get(1) == 0

        b_rc = EnvironmentBuilder()
        b_rc.set_refcount(rc)
        b_rc.consume(StringIO(body))

        b_plain = EnvironmentBuilder()
        b_plain.consume(StringIO(body))
        assert b_rc.declarations[0].type == b_plain.declarations[0].type
        # Saturated expr 0 is marked shared; dead expr 1 was skipped;
        # single-use expr 2 is unshared in the FlatDAG.
        assert b_rc.dag.is_shared(0)
        assert b_rc.exprs[1] is None
        assert not b_rc.dag.is_shared(2)


@pytest.mark.parametrize(
    "line",
    [
        # Out-of-bounds level/name/expr references
        '{"ie":0,"sort":999}',
        '{"il":1,"succ":999}',
        '{"in":1,"str":{"pre":999,"str":"P"}}',
        '{"ie":0,"const":{"levels":[],"name":999}}',
        '{"ie":0,"app":{"arg":0,"fn":0}}',
        '{"ie":0,"app":{"arg":999,"fn":0}}',
        # Negative table indices (must not wrap or overwrite index 0)
        '{"in":-1,"str":{"pre":0,"str":"P"}}',
        '{"il":-1,"succ":0}',
        '{"ie":-1,"sort":0}',
        '{"ie":0,"sort":-1}',
        # Negative or >= 2^26-1 BVar indices
        '{"bvar":-1,"ie":0}',
        '{"bvar":67108863,"ie":0}',
        '{"bvar":67108864,"ie":0}',
        # Malformed unicode escape
        '{"ie":0,"strVal":"\\u-001"}',
        # 64-bit integer overflow (must not wrap to 0)
        '{"ie":0,"sort":18446744073709551616}',
        '{"ie":18446744073709551616,"sort":0}',
        # Invalid natVal literals
        '{"ie":0,"natVal":"-1"}',
        '{"ie":0,"natVal":"abc"}',
        '{"ie":0,"natVal":""}',
        # Negative proj field index
        '{"ie":0,"sort":0}\n{"ie":1,"proj":{"idx":-1,"struct":0,"type":0}}',
        # Invalid quotient kind
        '{"in":1,"str":{"pre":0,"str":"Q"}}\n{"ie":0,"sort":0}\n{"quot":{"kind":"bogus","levelParams":[],"name":1,"type":0}}',
        # Negative regular hint height
        '{"in":1,"str":{"pre":0,"str":"d"}}\n{"ie":0,"sort":0}\n{"def":{"all":[1],"hints":{"regular":-1},"levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}',
        # Negative inductive counts
        '{"in":1,"str":{"pre":0,"str":"I"}}\n{"ie":0,"sort":0}\n{"inductive":{"ctors":[],"recs":[],"types":[{"all":[1],"ctors":[],"isNested":false,"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":-1,"numNested":0,"numParams":0,"type":0}]}}',
        # Inductive record mixing separate `all` mutual blocks
        '{"in":1,"str":{"pre":0,"str":"A"}}\n{"in":2,"str":{"pre":0,"str":"B"}}\n{"ie":0,"sort":0}\n{"inductive":{"ctors":[],"recs":[],"types":[{"all":[1],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0},{"all":[2],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}',
        # Inductive record whose `all` length does not match `types`
        '{"in":1,"str":{"pre":0,"str":"A"}}\n{"in":2,"str":{"pre":0,"str":"B"}}\n{"ie":0,"sort":0}\n{"inductive":{"ctors":[],"recs":[],"types":[{"all":[1,2],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}',
        # Inductive record with duplicate entry in `all`
        '{"in":1,"str":{"pre":0,"str":"A"}}\n{"in":2,"str":{"pre":0,"str":"B"}}\n{"ie":0,"sort":0}\n{"inductive":{"ctors":[],"recs":[],"types":[{"all":[1,1],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0},{"all":[1,1],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}',
        # Inductive record with empty `types`
        '{"inductive":{"ctors":[],"recs":[],"types":[]}}',
        # Inductive record with duplicate type name in `types` (via distinct name indices),
        # with a constructor attached to ensure `builder.env` is not half-mutated on error.
        '{"in":1,"str":{"pre":0,"str":"A"}}\n{"in":2,"str":{"pre":0,"str":"B"}}\n{"in":3,"str":{"pre":0,"str":"A"}}\n{"in":4,"str":{"pre":1,"str":"mk"}}\n{"ie":0,"sort":0}\n{"const":{"name":1,"us":[]},"ie":1}\n{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":4,"numFields":0,"numParams":0,"type":1}],"recs":[],"types":[{"all":[1,2],"ctors":[4],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0},{"all":[1,2],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":3,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}',
        # Single-type inductive whose `all` names a different type
        '{"in":1,"str":{"pre":0,"str":"A"}}\n{"in":2,"str":{"pre":0,"str":"B"}}\n{"ie":0,"sort":0}\n{"inductive":{"ctors":[],"recs":[],"types":[{"all":[2],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}',
        # Mutual inductive record with permuted `all` across types
        '{"in":1,"str":{"pre":0,"str":"A"}}\n{"in":2,"str":{"pre":0,"str":"B"}}\n{"ie":0,"sort":0}\n{"inductive":{"ctors":[],"recs":[],"types":[{"all":[1,2],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0},{"all":[2,1],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}',
        # Negative Name.num index (small and huge bigint)
        '{"in":1,"num":{"i":-1,"pre":0}}',
        '{"in":1,"num":{"i":-18446744073709551616,"pre":0}}',
        # Empty non-metadata objects
        '{}',
        '{"ie":0,"app":{}}',
        '{"ie":0,"const":{}}',
        '{"in":1,"str":{}}',
        '{"in":1,"num":{}}',
        '{"axiom":{}}',
        '{"def":{}}',
        # Extra key or empty object in def.hints
        '{"in":1,"str":{"pre":0,"str":"d"}}\n{"ie":0,"sort":0}\n{"def":{"all":[1],"hints":{"regular":1,"extra":2},"levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}',
        '{"in":1,"str":{"pre":0,"str":"d"}}\n{"ie":0,"sort":0}\n{"def":{"all":[1],"hints":{},"levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}',
        # Wrong array lengths on il max/imax
        '{"il":1,"max":[0]}',
        '{"il":1,"imax":[0,0,0]}',
        # Trailing garbage after a valid JSON object
        '{"ie":0,"sort":0} garbage',
        # Duplicate top-level and nested object keys (including masking invalid values)
        '{"ie":0,"ie":1,"sort":0}',
        '{"ie":0,"sort":0,"sort":1}',
        '{"in":1,"str":{"pre":-1,"pre":0,"str":"A"}}',
        '{"ie":0,"sort":0}\n{"ie":1,"mdata":{"expr":-1,"expr":0}}',
        '{"in":1,"str":{"pre":0,"str":"d"}}\n{"ie":0,"sort":0}\n{"def":{"all":[1],"hints":{"regular":-1,"regular":1},"levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}',
        # Leading zero in JSON number (general path) and unescaped control character in string
        ' { "ie" : 00 , "sort" : 0 } ',
        '{"ie":0,"sort":0}\n{"ie":1,"mdata":{"data":00,"expr":0}}',
        '{"ie":0,"strVal":"a\x01b"}',
        # Malformed inductive atomicity: valid ctor 0 followed by malformed ctor 1 / rec / rule
        (
            '{"in":1,"str":{"pre":0,"str":"I"}}\n'
            '{"in":2,"str":{"pre":1,"str":"c0"}}\n'
            '{"in":3,"str":{"pre":1,"str":"c1"}}\n'
            '{"ie":0,"sort":0}\n'
            '{"const":{"name":1,"us":[]},"ie":1}\n'
            '{"inductive":{"ctors":['
            '{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1},'
            '{"cidx":1,"induct":1,"isUnsafe":false,"levelParams":[],"name":3,"numFields":-1,"numParams":0,"type":1}'
            '],"recs":[],"types":[{"all":[1],"ctors":[2,3],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}'
        ),
        (
            '{"in":1,"str":{"pre":0,"str":"I"}}\n'
            '{"in":2,"str":{"pre":1,"str":"c0"}}\n'
            '{"in":3,"str":{"pre":1,"str":"c1"}}\n'
            '{"ie":0,"sort":0}\n'
            '{"const":{"name":1,"us":[]},"ie":1}\n'
            '{"inductive":{"ctors":['
            '{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1},'
            '{"cidx":1,"induct":1,"isUnsafe":false,"levelParams":[-1],"name":3,"numFields":0,"numParams":0,"type":1}'
            '],"recs":[],"types":[{"all":[1],"ctors":[2,3],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}'
        ),
        (
            '{"in":1,"str":{"pre":0,"str":"I"}}\n'
            '{"in":2,"str":{"pre":1,"str":"c0"}}\n'
            '{"in":3,"str":{"pre":1,"str":"rec"}}\n'
            '{"ie":0,"sort":0}\n'
            '{"const":{"name":1,"us":[]},"ie":1}\n'
            '{"inductive":{"ctors":['
            '{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1}'
            '],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[],"name":3,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[{"ctor":-1,"nfields":0,"rhs":0}],"type":0}],'
            '"types":[{"all":[1],"ctors":[2],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}'
        ),
        (
            '{"in":1,"str":{"pre":0,"str":"I"}}\n'
            '{"in":2,"str":{"pre":1,"str":"c0"}}\n'
            '{"ie":0,"sort":0}\n'
            '{"const":{"name":1,"us":[]},"ie":1}\n'
            '{"inductive":{"ctors":['
            '{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1}'
            '],"recs":[],"types":[{"all":[1],"ctors":[2],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[-1],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}'
        ),
    ],
)
def test_malformed_export_lines_raise_malformed_line(line):
    from rpylean.exceptions import MalformedLine

    # Test both plain parse and prescan + refcount parse paths
    for with_rc in (False, True):
        builder = EnvironmentBuilder()
        if with_rc:
            try:
                rc = parser.prescan_refcounts(StringIO(line + "\n"))
            except MalformedLine:
                continue
            with rc:
                builder.set_refcount(rc)
                with pytest.raises(MalformedLine):
                    builder.consume(StringIO(line + "\n"))
                assert len(builder.env.declarations) == 0
        else:
            with pytest.raises(MalformedLine):
                builder.consume(StringIO(line + "\n"))
            assert len(builder.env.declarations) == 0


def test_parse_huge_name_num_bigint():
    huge = "123456789012345678901234567890"
    line = '{"in":1,"num":{"i":%s,"pre":0}}\n' % huge
    builder = EnvironmentBuilder()
    builder.consume(StringIO(line))
    assert builder.names[1].str() == huge


def test_read_uint_overflow_returns_minus_one():
    val, _ = parser._read_uint("18446744073709551616", 0, 20)
    assert val == -1
    val, _ = parser._read_uint("9223372036854775808", 0, 19)
    assert val == -1
    val, pos = parser._read_uint("9223372036854775807", 0, 19)
    assert val == 9223372036854775807 and pos == 19


def test_rc_shared_bit_and_dead_expr_skip():
    from rpylean.objects import App, ForAll, Lambda

    # Build a compact stream exercising:
    # - single-use App/Lambda/ForAll (rc == 1 -> is_shared() is False)
    # - shared App/Lambda/ForAll (rc >= 2 -> is_shared() is True)
    # - dead/unreferenced App (rc == 0 -> not retained in builder.exprs)
    lines = [
        '{"in":1,"str":{"pre":0,"str":"f"}}',
        '{"in":2,"str":{"pre":0,"str":"x"}}',
        '{"in":3,"str":{"pre":0,"str":"T"}}',
        '{"ie":0,"sort":0}',
        '{"bvar":0,"ie":1}',
        '{"const":{"name":1,"us":[]},"ie":2}',
        # ie 3: shared App (used twice below -> rc == 2)
        '{"app":{"arg":1,"fn":2},"ie":3}',
        # ie 4: single-use App consuming ie 3 (rc == 1)
        '{"app":{"arg":3,"fn":2},"ie":4}',
        # ie 5: single-use App consuming ie 3 (rc == 1)
        '{"app":{"arg":3,"fn":2},"ie":5}',
        # ie 6: single-use App consuming ie 5 and ie 4
        '{"app":{"arg":5,"fn":4},"ie":6}',
        # ie 7: shared Lambda (rc == 2)
        '{"ie":7,"lam":{"binderInfo":"default","body":6,"name":2,"type":0}}',
        # ie 8: single-use App using ie 7 twice (rc == 1)
        '{"app":{"arg":7,"fn":7},"ie":8}',
        # ie 9: single-use ForAll (rc == 1)
        '{"forallE":{"binderInfo":"default","body":8,"name":2,"type":0},"ie":9}',
        # ie 10: unreferenced App (rc == 0)
        '{"app":{"arg":0,"fn":2},"ie":10}',
        '{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":9}}',
    ]
    body = "\n".join(lines) + "\n"
    with parser.prescan_refcounts(StringIO(body)) as rc:
        b_rc = EnvironmentBuilder()
        b_rc.set_refcount(rc)
        b_rc.consume(StringIO(body))
    with parser.prescan_refcounts(StringIO(body)) as rc_dag:
        b_dag = EnvironmentBuilder()
        b_dag.set_refcount(rc_dag, keep_binder_names=False)
        b_dag.consume(StringIO(body))
    b_plain = EnvironmentBuilder()
    b_plain.consume(StringIO(body))

    ty_rc = b_rc.declarations[0].type
    ty_plain = b_plain.declarations[0].type
    assert ty_rc == ty_plain
    assert b_rc.exprs[10] is None
    # RC-parsed unique vs shared nodes in FlatDAG
    dag = b_dag.dag
    assert not dag.is_shared(9)   # single-use ForAll
    assert not dag.is_shared(8)   # single-use App
    assert dag.is_shared(7)       # shared Lambda
    assert not dag.is_shared(6)   # single-use App
    assert not dag.is_shared(5) and not dag.is_shared(4)
    assert dag.is_shared(3)       # shared App
    assert not dag.has_node(10)   # unreferenced App skipped
    # RC-parsed AST preserves object sharing
    assert isinstance(ty_rc, ForAll)
    app8 = ty_rc.body
    assert isinstance(app8, App)
    lam7 = app8.fn
    assert lam7 is app8.arg
    assert isinstance(lam7, Lambda)
    app6 = lam7.body
    assert isinstance(app6, App)
    shared_app3 = app6.fn.arg
    assert shared_app3 is app6.arg.arg
    b_dag.release_pools()


def test_swar_uint_exhaustive_non_digit_bytes():
    """Verify XOR+0x06/0xF0 SWAR digit detection rejects every non-digit byte
    (0x00..0xFF minus '0'..'9') at every lane 0..7 without cross-lane borrow."""
    from rpylean._parser._swar import _read_uint, _skip_uint
    for b in range(256):
        ch = chr(b)
        is_digit = 48 <= b <= 57
        # Lane 0 (byte 0): must fail for every non-digit, succeed for digits
        s0 = ch + "1234567,"
        v, q = _read_uint(s0, 0, len(s0))
        if is_digit:
            assert (v, q) == (int(ch + "1234567"), 8)
        else:
            assert (v, q) == (-1, 0)
        assert _skip_uint(s0, 0, len(s0)) == (8 if is_digit else -1)
        # Lanes 1..7: valid digits in 0..k-1 followed by test byte at lane k
        if not is_digit:
            for k in range(1, 8):
                prefix = "1234567"[:k]
                buf = prefix + ch + "99999999"
                expected = int(prefix)
                assert _read_uint(buf, 0, len(buf)) == (expected, k)
                assert _skip_uint(buf, 0, len(buf)) == k


def test_swar_rc_and_prescan_fast_app_and_tail_edge_cases():
    """Exercise the unchecked `pos + 64 <= end` App hot loop, the `< 64`-byte
    bounded tail, CRLF App lines, and `_read_uint_swar_u64` 1..11-digit cases."""
    from rpylean._parser._swar import (
        _parse_chunk_fast,
        _prescan_chunk_fast,
        _read_uint_swar_u64,
    )

    for s, exp in (
        ("0,xxxxxxxxxx", (0, 1)),
        ("42}xxxxxxxxx", (42, 2)),
        ("12345678,xxx", (12345678, 8)),
        ("123456789,xx", (123456789, 9)),
        ("1234567890}x", (1234567890, 10)),
    ):
        assert _read_uint_swar_u64(s, 0) == exp
    assert _read_uint_swar_u64("12345678901,", 0)[0] == -1
    assert _read_uint_swar_u64(",1234567890x", 0)[0] == -1

    # Multiple LF App lines (>= 64 bytes remaining -> unchecked loop), followed
    # by a CRLF App line in the middle and a final App line within < 64 bytes
    # of EOF (bounded tail).
    lines = [
        '{"in":1,"str":{"pre":0,"str":"f"}}\n',
        '{"in":2,"str":{"pre":0,"str":"x"}}\n',
        '{"const":{"name":1,"us":[]},"ie":0}\n',
        '{"const":{"name":2,"us":[]},"ie":1}\n',
        '{"app":{"arg":1,"fn":0},"ie":2}\n',
        '{"app":{"arg":1,"fn":2},"ie":3}\n',
        '{"app":{"arg":1,"fn":3},"ie":4}\r\n',
        '{"app":{"arg":1,"fn":4},"ie":5}\n',
        '{"app":{"arg":1,"fn":5},"ie":6}\n',
        '{"thm":{"levelParams":[],"name":1,"type":6,"value":6}}\n',
    ]
    chunk = "".join(lines)
    with parser.RefCountTable(16) as rc:
        assert _prescan_chunk_fast(chunk, 0, len(chunk), rc) == len(chunk)
        b_rc = EnvironmentBuilder()
        b_rc.set_refcount(rc)
        assert _parse_chunk_fast(chunk, 0, len(chunk), b_rc, False) == len(chunk)
    b_plain = parse(chunk)
    assert b_rc.declarations[0].type == b_plain.declarations[0].type
    assert b_rc.declarations[0].kind.value == b_plain.declarations[0].kind.value


def test_parallel_prescan_matches_serial_and_handles_edge_cases(tmpdir):
    """Parallel prescan must match serial prescan bit-for-bit, including
    saturating (>255) counts, CRLF lines, no trailing newline, sparse-index
    overflow fallback, and malformed lines."""
    from rpython.rlib import streamio

    lines = [
        '{"meta":{"format":{"version":"%s"}}}\n' % parser.EXPORT_VERSION,
        '{"in":1,"str":{"pre":0,"str":"f"}}\n',
        '{"in":2,"str":{"pre":0,"str":"x"}}\n',
        '{"const":{"name":1,"us":[]},"ie":0}\n',
        '{"const":{"name":2,"us":[]},"ie":1}\n',
    ]
    # 300 apps all referencing ie=0 (saturates at 255 across slices!) + chain
    prev = 1
    eidx = 2
    for i in range(300):
        eol = "\r\n" if (i % 7 == 0) else "\n"
        lines.append('{"app":{"arg":%d,"fn":0},"ie":%d}%s' % (prev, eidx, eol))
        prev = eidx
        eidx += 1
    # Final line without trailing newline
    lines.append('{"thm":{"levelParams":[],"name":1,"type":%d,"value":%d}}' % (prev, prev))

    normal_path = str(tmpdir.join("normal.ndjson"))
    with open(normal_path, "wb") as fp:
        fp.write("".join(lines))

    f1 = streamio.open_file_as_stream(normal_path, "r", 0)
    f2 = streamio.open_file_as_stream(normal_path, "r", 0)
    try:
        rc_serial = parser.try_prescan_refcounts(f1, jobs=1)
        rc_parallel = parser.try_prescan_refcounts(
            f2, jobs=4, min_parallel_bytes=0,
        )
        assert rc_serial is not None and rc_parallel is not None
        assert rc_parallel == rc_serial
        assert rc_parallel.get(0) == 255
        # Stream rewound to 0
        assert f2.tell() == 0
        rc_serial.free()
        rc_parallel.free()
    finally:
        f1.close()
        f2.close()

    # Sparse high expression index overflowing size_hint -> seamless serial fallback
    sparse_path = str(tmpdir.join("sparse.ndjson"))
    with open(sparse_path, "wb") as fp:
        fp.write('{"meta":{"format":{"version":"%s"}}}\n' % parser.EXPORT_VERSION)
        fp.write('{"in":1,"str":{"pre":0,"str":"f"}}\n')
        fp.write('{"const":{"name":1,"us":[]},"ie":10000}\n')
        fp.write('{"app":{"arg":10000,"fn":10000},"ie":10001}\n')
        fp.write('{"thm":{"levelParams":[],"name":1,"type":10001,"value":10001}}\n')
    f1 = streamio.open_file_as_stream(sparse_path, "r", 0)
    f2 = streamio.open_file_as_stream(sparse_path, "r", 0)
    try:
        rc_serial = parser.try_prescan_refcounts(f1, jobs=1)
        rc_parallel = parser.try_prescan_refcounts(
            f2, jobs=4, min_parallel_bytes=0,
        )
        assert rc_serial is not None and rc_parallel is not None
        assert rc_parallel == rc_serial
        assert rc_parallel.length == 10002
        assert rc_parallel.get(10000) == 2
        assert rc_parallel.get(10001) == 2
        rc_serial.free()
        rc_parallel.free()
    finally:
        f1.close()
        f2.close()

    # Malformed line in a later slice -> returns None and rewinds to 0
    bad_path = str(tmpdir.join("bad.ndjson"))
    with open(bad_path, "wb") as fp:
        fp.write("".join(lines[:150]))
        fp.write('{"not_valid_json"\n')
        fp.write("".join(lines[150:]))
    fb = streamio.open_file_as_stream(bad_path, "r", 0)
    try:
        assert parser.try_prescan_refcounts(fb, jobs=4, min_parallel_bytes=0) is None
        assert fb.tell() == 0
    finally:
        fb.close()


def test_pack_unpack_u64_le():
    from rpylean._rlib.rraw import IS_64BIT, pack_u64_le, unpack_u64_le

    values = [0, 1, 255, 0x12345678, 0x7FFFFFFF]
    if IS_64BIT:
        values.extend([
            0x80000000,
            0xFFFFFFFF,
            1 << 32,
            (1 << 48) + 0xABCDEF01,
            (1 << 62) | 0x123456789ABCDEF,
        ])
    for v in values:
        packed = pack_u64_le(v)
        assert len(packed) == 8
        assert unpack_u64_le(packed) == v
        assert unpack_u64_le("xx" + packed + "yy", 2) == v


def test_stream_raw_buf_overflow_guard(monkeypatch):
    from rpylean._parser import _stream
    from rpylean.exceptions import MalformedLine

    monkeypatch.setattr(_stream, "we_are_translated", lambda: True)
    monkeypatch.setattr(_stream, "_STREAM_BUF_CAP", 32)
    monkeypatch.setattr(_stream, "_MAX_CAP", 64)

    long_no_nl = "x" * 100
    with pytest.raises(MalformedLine):
        _stream._consume_stream(_TinyChunkStream(long_no_nl, 32), EnvironmentBuilder())
    with parser.RefCountTable(16) as rc, pytest.raises(MalformedLine):
        _stream._prescan_stream(_TinyChunkStream(long_no_nl, 32), rc)


def test_deep_json_nesting_and_metadata_edge_cases():
    from rpylean.exceptions import MalformedLine

    deep = "[" * 150 + "]" * 150
    deep_mdata = '{"ie":0,"sort":0}\n{"ie":1,"mdata":{"data":%s,"expr":0}}\n' % deep
    with pytest.raises(MalformedLine):
        parse(deep_mdata)
    with pytest.raises(MalformedLine):
        parser.prescan_refcounts(StringIO(deep_mdata))
    with pytest.raises(MalformedLine):
        parser.validate_export_metadata(StringIO('{"meta":{"extra":%s}}\n' % deep))

    # Non-object `format` and trailing garbage on metadata line are rejected.
    with pytest.raises(MalformedLine):
        parser.validate_export_metadata(StringIO('{"meta":{"format":"3.2.0"}}\n'))
    with pytest.raises(MalformedLine):
        parser.validate_export_metadata(StringIO('{"meta":{}} trailing\n'))

    # Escaped JSON keys decode identically in general parse and prescan.
    escaped = (
        '{"\\u0069e":0,"sort":0}\n'
        '{"ie":1,"app":{"\\u0066n":0,"arg":0}}\n'
    )
    with _reference_prescan(escaped) as exp_rc, \
            parser.prescan_refcounts(StringIO(escaped)) as got_rc:
        assert got_rc == exp_rc
    b = parse(escaped)
    assert len(b.exprs) == 2


def test_prescan_inductive_stream_parity_and_edge_cases():
    from rpylean.exceptions import MalformedLine

    # Compact {"inductive":{...}} hits _prescan_inductive_stream; leading space
    # hits the DOM _prescan_inductive path. Both must produce identical counts
    # across escaped keys, skipped fields, and defaulted missing fields.
    body_stream = (
        '{"ie":0,"sort":0}\n'
        '{"ie":1,"sort":0}\n'
        '{"ie":2,"sort":0}\n'
        '{"ie":3,"sort":0}\n'
        '{"inductive":{"\\u0074ypes":[{"\\u0074ype":1,"extra":[1,true,null,"ok"]},'
        '{"extra":0}],"ctors":[{"type":2}],"recs":[{"type":3,'
        '"\\u0072ules":[{"\\u0072hs":1,"nfields":0},{"nfields":1}]}],"ignored":{"k":1}}}\n'
    )
    body_dom = body_stream.replace('{"inductive":', ' {"inductive":')
    with parser.prescan_refcounts(StringIO(body_stream)) as rc_stream, \
            parser.prescan_refcounts(StringIO(body_dom)) as rc_dom:
        assert rc_stream == rc_dom
        # eidx 0 bumped twice (missing type + missing rhs), 1 twice, 2 once, 3 once.
        assert [rc_stream.get(i) for i in range(4)] == [2, 2, 1, 1]

    deep = "[" * 130 + "]" * 130
    for bad in (
        '{"inductive":{}}',
        '{"inductive":{"types":[{}]}}',
        '{"inductive":{"ctors":[{}]}}',
        '{"inductive":{"recs":[{}]}}',
        '{"inductive":{"recs":[{"type":0,"rules":[{}]}]}}',
        '{"inductive":{"types":[]},"extra":1}',
        '{"inductive":{"types":[],"types":[]}}',
        '{"inductive":{"types":[{"type":0,"type":1}]}}',
        '{"inductive":{"recs":[{"type":0,"rules":[],"rules":[]}]}}',
        '{"inductive":{"recs":[{"type":0,"rules":[{"rhs":0,"rhs":1}]}]}}',
        '{"inductive":{"extra":%s}}' % deep,
    ):
        for prefix in ("", " "):
            with pytest.raises(MalformedLine):
                parser.prescan_refcounts(StringIO(prefix + bad + "\n"))
