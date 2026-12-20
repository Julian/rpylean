"""
Tests for streaming `.ltar` / `LGZ` decoding (`rpylean._parser._ltar`) and
topological declaration ordering (`rpylean._parser._topo`).
"""

import struct

import pytest

from rpylean._objects._dag import FlatDAG
from rpylean._parser import _ltar, _topo
from rpylean._rlib import rzstd
from rpylean.environment import Environment
from rpylean.exceptions import CyclicDeclarations, LtarError
from rpylean.objects import (
    LEVEL_ONE,
    LEVEL_ZERO,
    PROP,
    SAFETY_SAFE,
    SAFETY_UNSAFE,
    Name,
    Quotient,
    level_imax,
    level_max,
)

# ---- Minimal LGZ + LTAR binary encoder for deterministic unit tests -------

class _LgzWriter(object):
    def __init__(self):
        self.buf = []
        self.next_bref = 0

    def emit(self, raw):
        self.buf.append(raw)

    def u8(self, v):
        self.buf.append(chr(v & 0xFF))

    def i64(self, v):
        if 0 <= v < 32:
            self.u8(0xD0 + v)
        elif -128 <= v <= 127:
            self.u8(0xF8)
            self.emit(struct.pack("<b", v))
        elif -32768 <= v <= 32767:
            self.u8(0xF9)
            self.emit(struct.pack("<h", v))
        elif -(1 << 31) <= v < (1 << 31):
            self.u8(0xFA)
            self.emit(struct.pack("<i", v))
        else:
            self.u8(0xFB)
            self.emit(struct.pack("<q", v))

    def bref(self, idx):
        if idx < 8:
            self.u8(0xF0 | idx)
        elif idx < 256:
            self.u8(0xFC)
            self.u8(idx)
        elif idx < 65536:
            self.u8(0xFD)
            self.emit(struct.pack("<H", idx))
        else:
            self.u8(0xFE)
            self.emit(struct.pack("<I", idx))

    def share(self, fn):
        self.u8(0xFF)
        fn()
        idx = self.next_bref
        self.next_bref += 1
        return idx

    def ctor_hdr(self, tag, num_objs, sc_words=0):
        if tag <= 12 and num_objs <= 7 and sc_words <= 1 and (num_objs > 0 or sc_words > 0):
            self.u8((tag << 4) | (num_objs << 1) | sc_words)
        else:
            self.u8(0x10)
            self.u8(tag)
            self.u8(num_objs)
            self.emit(struct.pack("<H", sc_words))

    def array_hdr(self, n):
        self.u8(0x00)
        self.i64(n)

    def cstr(self, s):
        self.u8(0x30)
        self.emit(s + "\x00")

    def explicit_str(self, s):
        self.u8(0xB0)
        self.i64(len(s))
        self.emit(s)

    def mpz(self, limbs):
        self.u8(0x40)
        self.i64(len(limbs))
        for limb in limbs:
            self.emit(struct.pack("<Q", limb))

    def exprish(self):
        self.u8(0x80)

    def name_str_e(self, parent_fn, suffix):
        self.u8(0x00)
        parent_fn()
        self.cstr(suffix)

    def name_num_e(self, parent_fn, val_fn):
        self.u8(0x01)
        parent_fn()
        val_fn()

    def build_lgz2(self, uncomp_size=4096):
        hdr = (
            "LGZ2"
            + struct.pack("<IQ", 0x1000, uncomp_size)
            + ("0" * 40)
            + "\x01"             # flags (use_gmp=1)
            + "\x04\x21\x01\xff" # Lean v4.33.1 release
        )
        return hdr + "".join(self.buf)

    def build_lgz3(self, uncomp_size=4096):
        hdr = (
            "LGZ3"
            + struct.pack("<IQ", 0x1000, uncomp_size)
            + ("0" * 40)
            + "\x01"
            + "\x04\x25\x00\x00"
        )
        return hdr + "".join(self.buf)


def _pack_ltar(
    entries, magic="LTR3", dep_hash=0x0123456789ABCDEF,
    has_hash=True, comments=None, dict_bytes=None,
):
    parts = [magic]
    if magic == "LTR4":
        if has_hash:
            parts.append("\x01" + struct.pack("<Q", dep_hash))
        else:
            parts.append("\x00")
    else:
        parts.append(struct.pack("<Q", dep_hash))

    # Entry 0: trace entry (no base_idx byte even in LTR3/LTR4).
    trace_z = rzstd.compress_bytes('{"depHash":"0"}')
    parts.append("test.trace\x00\x00" + struct.pack("<Q", len(trace_z)) + trace_z)

    v2plus = magic in ("LTR3", "LTR4")
    if comments:
        for c in comments:
            if v2plus:
                parts.append("\x00")
            parts.append("\x00" + c + "\x00")

    for entry in entries:
        kind = entry["kind"]
        if v2plus:
            parts.append("\x00")
        parts.append(entry["name"] + "\x00" + chr(kind))
        if kind == 5:
            for extra_name in entry["extra_names"]:
                if v2plus:
                    parts.append("\x00")
                parts.append(extra_name + "\x00")
        if kind == 0:
            z = rzstd.compress_bytes(entry["payload"])
            parts.append(struct.pack("<Q", len(z)) + z)
        elif kind in (1, 5):
            z = rzstd.compress_bytes(entry["payload"], dict_bytes=dict_bytes)
            parts.append(struct.pack("<Q", len(z)) + z)
        elif kind in (2, 3):
            parts.append("\x00" * 8)
        elif kind == 4:
            parts.append(("\x00" * 32) + "\x01" + ("\x00" * 8) + "\x06\x00")
        elif kind == 6:
            parts.append(("\x00" * 24) + "\x07\x00")
    return "".join(parts)


def _write_simple_module(w, const_names_fns, const_info_fns, extra_entries_fn=None):
    w.ctor_hdr(0, 5, 1)  # ModuleData (5 objs, 1 scalar word)
    # imports = []
    w.array_hdr(0)
    # constNames
    w.array_hdr(len(const_names_fns))
    for fn in const_names_fns:
        fn()
    # constants
    w.array_hdr(len(const_info_fns))
    for fn in const_info_fns:
        fn()
    # extraConstNames = []
    w.array_hdr(0)
    # entries
    if extra_entries_fn is not None:
        extra_entries_fn()
    else:
        w.array_hdr(0)
    w.emit("\x00" * 8)  # isModule scalar word


# ---- Tests for _ltar ------------------------------------------------------

class TestLtarDecoder(object):
    def test_is_ltar_magic(self):
        assert _ltar.is_ltar_magic("LTARxxxx")
        assert _ltar.is_ltar_magic("LTR2")
        assert _ltar.is_ltar_magic("LTR3\x00")
        assert _ltar.is_ltar_magic("LTR4")
        assert not _ltar.is_ltar_magic('{"meta":')
        assert not _ltar.is_ltar_magic("LTR")

    def test_synthetic_all_decl_kinds_and_opcodes(self, tmpdir):
        """Exercise all 8 ConstantInfo variants, LGZ opcodes, MPZ, mdata,
        0xff sharing, comments, skipped container kinds, and LTR4."""
        w = _LgzWriter()
        brefs = {}

        def _mk_simple_name(s):
            def _f():
                w.exprish()
                w.name_str_e(lambda: w.i64(0), s)
            return _f

        def _write_cval(name_bref, lvls_fn, type_fn):
            w.ctor_hdr(0, 3, 0)
            w.bref(name_bref)
            lvls_fn()
            type_fn()

        def _nil():
            w.i64(0)

        def _cons(hd_fn, tl_fn):
            w.ctor_hdr(1, 2, 0)
            hd_fn()
            tl_fn()

        def _write_mod():
            w.ctor_hdr(0, 5, 1)
            # imports = [] (shared as backref 0)
            brefs["empty_arr"] = w.share(lambda: w.array_hdr(0))

            # constNames: P (axiom), id_fn (defn), thm1 (thm), opq1 (opaque),
            #   Quot (quot), MyUnit (induct), MyUnit.mk (ctor), MyUnit.rec (rec)
            names = [
                "P", "id_fn", "thm1", "opq1",
                "Quot", "MyUnit", "MyUnit.mk", "MyUnit.rec",
            ]
            w.array_hdr(len(names))
            # Share a suffix string inside an mdata/name to verify 0xff strings.
            brefs["P"] = w.share(_mk_simple_name("P"))
            brefs["id_fn"] = w.share(_mk_simple_name("id_fn"))
            brefs["thm1"] = w.share(_mk_simple_name("thm1"))
            brefs["opq1"] = w.share(_mk_simple_name("opq1"))
            brefs["Quot"] = w.share(_mk_simple_name("Quot"))
            brefs["MyUnit"] = w.share(_mk_simple_name("MyUnit"))
            brefs["MyUnit.mk"] = w.share(lambda: (
                w.exprish(),
                w.name_str_e(lambda: w.bref(brefs["MyUnit"]), "mk"),
            ))
            brefs["MyUnit.rec"] = w.share(lambda: (
                w.exprish(),
                w.name_str_e(lambda: w.bref(brefs["MyUnit"]), "rec"),
            ))

            # constants (8 variants)
            w.array_hdr(8)

            # 0: Axiom P : Prop (unsafe=False), with mdata wrapping Prop and
            #    a 0xff-shared String + Name inside the skipped mdata KVMap!
            w.ctor_hdr(0, 1, 0)  # axiomInfo
            w.ctor_hdr(0, 1, 1)  # AxiomVal
            def _prop_with_mdata():
                w.exprish()
                w.u8(0x0C)  # mdata
                # KVMap holding a shared string we'll reference later!
                w.ctor_hdr(1, 2, 0)
                brefs["mdata_str"] = w.share(lambda: w.explicit_str("hello-mdata"))
                w.i64(0)
                # inner expr: 0xff-shared Sort(0) = Prop
                brefs["prop"] = w.share(lambda: (w.u8(0x0A), w.i64(0)))
            _write_cval(brefs["P"], _nil, _prop_with_mdata)
            w.emit("\x00" * 8)

            # 1: Definition id_fn.{u} : {α : Sort u} → α → α := fun {α} (x : α) => let y := x; y
            #    Uses regular(7) hints, safe, shared level u, binder styles.
            w.ctor_hdr(1, 1, 0)  # defnInfo
            w.ctor_hdr(0, 4, 1)  # DefinitionVal
            def _u_list():
                def _u_name():
                    brefs["u_name"] = w.share(_mk_simple_name("u"))
                _cons(_u_name, _nil)
            def _id_type():
                w.exprish()
                # forallE implicit α : Sort (param u)
                w.u8(0x1D)  # forallE + binderInfo=1 (implicit)
                w.name_str_e(lambda: w.i64(0), "α")
                w.u8(0x0A)  # sort
                brefs["lvl_u"] = w.share(lambda: (w.u8(0x05), w.bref(brefs["u_name"])))
                # forallE default _ : BVar 0 => BVar 1
                w.u8(0x1C)
                w.i64(0)
                w.u8(0x07); w.i64(0)
                w.u8(0x07); w.i64(1)
            _write_cval(brefs["id_fn"], _u_list, _id_type)
            # value: lam implicit α : Sort u => lam default x : BVar 0 => let y : BVar 1 := BVar 0 in BVar 0
            w.exprish()
            w.u8(0x19)  # lam + implicit
            w.name_str_e(lambda: w.i64(0), "α")
            w.u8(0x0A); w.bref(brefs["lvl_u"])
            w.u8(0x18)  # lam + default
            w.name_str_e(lambda: w.i64(0), "x")
            w.u8(0x07); w.i64(0)
            w.u8(0x0E)  # letE
            w.name_str_e(lambda: w.i64(0), "y")
            w.u8(0x07); w.i64(1)
            w.u8(0x07); w.i64(0)
            w.u8(0x07); w.i64(0)
            # hints: regular(7)
            w.ctor_hdr(2, 0, 1)
            w.emit(struct.pack("<II", 7, 0))
            _nil()  # all
            w.emit("\x01" + "\x00" * 7)  # safety = safe (1)

            # 2: Theorem thm1 : Prop := (id_fn.{1} Prop Prop)
            #    Uses fused const+app (0x42 = const + 2 args), shared List Level,
            #    Level.succ, and backref to Prop!
            w.ctor_hdr(2, 1, 0)  # thmInfo
            w.ctor_hdr(0, 3, 0)  # TheoremVal
            _write_cval(brefs["thm1"], _nil, lambda: w.bref(brefs["prop"]))
            w.exprish()
            w.u8(0x42)  # fused const + 2 args
            w.bref(brefs["id_fn"])
            # shared List Level [succ 0]
            brefs["lvls_1"] = w.share(lambda: _cons(
                lambda: (w.exprish(), w.u8(0x02), w.i64(0)),
                _nil,
            ))
            w.bref(brefs["prop"])
            w.bref(brefs["prop"])
            _nil()  # all

            # 3: Opaque opq1 : Prop := P (with 128-bit MPZ literal and mdata-backref'd string literal in app)
            w.ctor_hdr(3, 1, 0)  # opaqueInfo
            w.ctor_hdr(0, 3, 1)  # OpaqueVal
            _write_cval(brefs["opq1"], _nil, lambda: w.bref(brefs["prop"]))
            w.exprish()
            w.u8(0x22)  # 2-ary app: P (lit 2^64+5) (lit "hello-mdata")
            w.u8(0x40); w.bref(brefs["P"]); _nil()
            # lit natVal (MPZ: 2^64 + 5 = limbs [5, 1])
            w.u8(0x0B)
            w.ctor_hdr(0, 1, 0)
            w.mpz([5, 1])
            # lit strVal referencing brefs["mdata_str"] defined inside Axiom P's mdata!
            w.u8(0x0B)
            w.ctor_hdr(1, 1, 0)
            w.bref(brefs["mdata_str"])
            _nil()  # all
            w.emit("\x01" + "\x00" * 7)  # isUnsafe = True

            # 4: Quot (KIND_TYPE=0)
            w.ctor_hdr(4, 1, 0)  # quotInfo
            w.ctor_hdr(0, 1, 1)  # QuotVal
            _write_cval(brefs["Quot"], _nil, lambda: w.bref(brefs["prop"]))
            w.emit("\x00" * 8)  # kind = 0

            # 5: Inductive MyUnit : Type 0
            w.ctor_hdr(5, 1, 0)  # inductInfo
            w.ctor_hdr(0, 6, 1)  # InductiveVal
            _write_cval(brefs["MyUnit"], _nil, lambda: (w.exprish(), w.u8(0x0A), w.u8(0x02), w.i64(0)))
            w.i64(0)  # numParams
            w.i64(0)  # numIndices
            _cons(lambda: w.bref(brefs["MyUnit"]), _nil)  # all
            _cons(lambda: w.bref(brefs["MyUnit.mk"]), _nil)  # ctors
            w.i64(0)  # numNested
            w.emit("\x00\x00\x00\x00\x01\x01\x01\x00")  # isRec=0, isUnsafe=0, isImpred=0, isK=0, hasProj=1, hasEta=1, hasLargeElim=1

            # 6: Constructor MyUnit.mk : MyUnit
            w.ctor_hdr(6, 1, 0)  # ctorInfo
            w.ctor_hdr(0, 5, 1)  # ConstructorVal
            _write_cval(brefs["MyUnit.mk"], _nil, lambda: (w.exprish(), w.u8(0x40), w.bref(brefs["MyUnit"]), _nil()))
            w.bref(brefs["MyUnit"])  # induct
            w.i64(0)  # cidx
            w.i64(0)  # numParams
            w.i64(0)  # numFields
            w.emit("\x00" * 8)  # isUnsafe=0

            # 7: Recursor MyUnit.rec with 1 RecRule (using proj + Name.num + max/imax!)
            w.ctor_hdr(7, 1, 0)  # recInfo
            w.ctor_hdr(0, 7, 1)  # RecursorVal
            def _rec_ty():
                w.exprish()
                # Sort (max (imax 0 (succ 0)) 0)
                w.u8(0x0A)
                w.u8(0x03)  # max
                w.u8(0x04); w.i64(0); w.u8(0x02); w.i64(0)  # imax 0 1
                w.i64(0)
            _write_cval(brefs["MyUnit.rec"], _nil, _rec_ty)
            _cons(lambda: w.bref(brefs["MyUnit"]), _nil)  # all
            w.i64(0); w.i64(0); w.i64(1); w.i64(1)  # params, indices, motives, minors
            # rules = [RecRule(MyUnit.mk, 0, proj MyUnit 0 (bvar 0))]
            def _rule():
                w.ctor_hdr(0, 3, 0)
                w.bref(brefs["MyUnit.mk"])
                w.i64(0)
                w.exprish()
                w.u8(0x0D)  # proj
                w.bref(brefs["MyUnit"])
                w.i64(0)
                w.u8(0x07); w.i64(0)
            _cons(_rule, _nil)
            w.emit("\x01\x00" + "\x00" * 6)  # k=True, isUnsafe=False

            # extraConstNames = [], entries = []
            w.bref(brefs["empty_arr"])
            w.bref(brefs["empty_arr"])
            w.emit("\x00" * 8)

        _write_mod()
        lgz_bytes = w.build_lgz2()

        ltar_bytes = _pack_ltar(
            entries=[
                {"name": "skip.ir", "kind": 0, "payload": "ignored"},
                {"name": "skip2", "kind": 2},
                {"name": "skip4", "kind": 4},
                {"name": "skip6", "kind": 6},
                {"name": "Test.olean", "kind": 1, "payload": lgz_bytes},
            ],
            magic="LTR4",
            has_hash=False,
            comments=["a comment", "another comment"],
        )
        p = str(tmpdir.join("all_kinds.ltar"))
        with open(p, "wb") as f:
            f.write(ltar_bytes)
        assert _ltar.is_ltar_file(p)

        res = _ltar.load_ltar_path(p, keep_binder_names=True)
        try:
            assert len(res.declarations) == 8
            by_name = {d.name.str(): d.materialize(res.dag) for d in res.declarations}

            # Axiom P
            d_p = by_name["P"]
            assert d_p.type == PROP
            assert d_p.safety == SAFETY_SAFE

            # Definition id_fn
            d_id = by_name["id_fn"]
            assert [l.str() for l in d_id.levels] == ["u"]
            assert d_id.kind.hint == 7
            assert d_id.safety == SAFETY_SAFE
            assert d_id.type.binder.name.str() == "α"

            # Theorem thm1
            d_thm = by_name["thm1"]
            assert d_thm.type == PROP
            assert d_thm.kind.value.fn.fn.name.str() == "id_fn"
            assert d_thm.kind.value.fn.fn.levels == [LEVEL_ZERO.succ()]

            # Opaque opq1 (verifies 128-bit MPZ + string shared inside mdata!)
            d_opq = by_name["opq1"]
            assert d_opq.safety == SAFETY_UNSAFE
            assert d_opq.kind.value.arg.val == "hello-mdata"
            assert d_opq.kind.value.fn.arg.val.str() == str((1 << 64) + 5)

            # Quot
            d_q = by_name["Quot"]
            assert d_q.kind.kind == Quotient.KIND_TYPE

            # Inductive / Ctor / Recursor
            d_ind = by_name["MyUnit"]
            assert [c.str() for c in d_ind.kind.ctor_names] == ["MyUnit.mk"]
            assert d_ind.kind.has_projections is True
            assert d_ind.kind.has_eta is True
            assert d_ind.kind.has_large_elim is True
            assert d_ind.kind.is_impredicative is False
            assert d_ind.kind.is_k is False
            d_ctor = by_name["MyUnit.mk"]
            assert d_ctor.kind.induct.str() == "MyUnit"
            d_rec = by_name["MyUnit.rec"]
            assert d_rec.kind.k is True
            assert len(d_rec.kind.rules) == 1
            assert d_rec.kind.rules[0].ctor_name.str() == "MyUnit.mk"
            assert d_rec.type.level == level_max(level_imax(LEVEL_ZERO, LEVEL_ZERO.succ()), LEVEL_ZERO)
        finally:
            res.dag.free()

    def test_multipart_lgz3_constantval_backref_and_upgrade(self, tmpdir):
        """Verify kind=5 (3-part LGZ3) cross-part ConstantVal backrefs,
        entries with fvar/mvar in earlier parts, and private stub upgrades."""
        w = _LgzWriter()
        brefs = {}

        # Part 0 (.olean): exports A as Axiom, with 0xff-shared ConstantVal,
        # and an environment extension entry containing Expr.fvar + Level.mvar!
        def _part0():
            w.ctor_hdr(0, 5, 1)
            w.array_hdr(0)  # imports
            w.array_hdr(1)
            brefs["A"] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), "A")))
            w.array_hdr(1)
            w.ctor_hdr(0, 1, 0)  # axiomInfo stub
            w.ctor_hdr(0, 1, 1)
            def _cval():
                w.ctor_hdr(0, 3, 0)
                w.bref(brefs["A"])
                w.i64(0)
                w.exprish(); w.u8(0x0A); w.i64(0)  # Prop
            brefs["cval_A"] = w.share(_cval)
            w.emit("\x00" * 8)
            w.array_hdr(0)  # extraConstNames
            # entries containing a 0xff-shared Expr.fvar and Level.mvar (must be skipped cleanly!)
            w.array_hdr(1)
            w.share(lambda: (
                w.exprish(),
                w.u8(0x21),  # app(fvar, sort(mvar))
                w.u8(0x08), w.bref(brefs["A"]),
                w.u8(0x0A), w.u8(0x06), w.bref(brefs["A"]),
            ))
            w.emit("\x01" + "\x00" * 7)

        # Part 1 (.olean.server): empty
        def _part1():
            _write_simple_module(w, [], [])

        # Part 2 (.olean.private): upgrades A to a Theorem reusing cval_A!
        def _part2():
            w.ctor_hdr(0, 5, 1)
            w.array_hdr(0)
            w.array_hdr(1)
            w.bref(brefs["A"])
            w.array_hdr(1)
            w.ctor_hdr(2, 1, 0)  # thmInfo
            w.ctor_hdr(0, 3, 0)  # TheoremVal
            w.bref(brefs["cval_A"])
            w.exprish(); w.u8(0x0A); w.i64(0)  # value = Prop
            w.i64(0)  # all
            w.array_hdr(0)
            w.array_hdr(0)
            w.emit("\x01" + "\x00" * 7)

        _part0()
        _part1()
        _part2()
        lgz_bytes = w.build_lgz3()

        ltar_bytes = _pack_ltar(
            entries=[{
                "name": "Mod.olean",
                "kind": 5,
                "extra_names": ["Mod.olean.server", "Mod.olean.private"],
                "payload": lgz_bytes,
            }],
            magic="LTR3",
        )
        p = str(tmpdir.join("multi.ltar"))
        with open(p, "wb") as f:
            f.write(ltar_bytes)

        res = _ltar.load_ltar_path(p)
        try:
            assert len(res.declarations) == 1
            d = res.declarations[0].materialize(res.dag)
            assert d.name.str() == "A"
            assert d.kind.__class__.__name__ == "Theorem"
            assert d.type == PROP
        finally:
            res.dag.free()

    def test_multi_entry_and_error_handling(self, tmpdir):
        def _one_axiom_lgz(cname):
            w = _LgzWriter()
            b = [0]
            def _cn():
                b[0] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), cname)))
            def _ci():
                w.ctor_hdr(0, 1, 0)
                w.ctor_hdr(0, 1, 1)
                w.ctor_hdr(0, 3, 0)
                w.bref(b[0])
                w.i64(0)
                w.exprish(); w.u8(0x0A); w.i64(0)
                w.emit("\x00" * 8)
            _write_simple_module(w, [_cn], [_ci])
            return w.build_lgz2()

        ltar_bytes = _pack_ltar(
            entries=[
                {"name": "M1.olean", "kind": 1, "payload": _one_axiom_lgz("Ax1")},
                {"name": "M2.olean", "kind": 1, "payload": _one_axiom_lgz("Ax2")},
            ],
            magic="LTAR",
        )
        p = str(tmpdir.join("two.ltar"))
        with open(p, "wb") as f:
            f.write(ltar_bytes)

        res = _ltar.load_ltar_path(p)
        try:
            assert [d.name.str() for d in res.declarations] == ["Ax1", "Ax2"]
        finally:
            res.dag.free()

        bad = str(tmpdir.join("bad.ltar"))
        with open(bad, "wb") as f:
            f.write("NOPE12345678")
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(bad)

    def test_63bit_signed_shifted_scalar_nat_and_name_num(self, tmpdir):
        """leangz encodes Lean 63-bit tagged scalars via arithmetic shift
        `(w as i64) >> 1`, so values in `[2^62, 2^63 - 1]` decode as negative
        i64s (e.g. `-1` -> `2^63 - 1`, `-4369050681693175808` -> `0x435dc45555555500`)."""
        w = _LgzWriter()
        b = {}
        def _cn():
            # Name.num(Name.str(anon, "H"), 0x435dc45555555500)
            b["H"] = w.share(lambda: (
                w.exprish(),
                w.name_num_e(
                    lambda: w.name_str_e(lambda: w.i64(0), "H"),
                    lambda: w.i64(-4369050681693175808),
                ),
            ))
        def _ci():
            w.ctor_hdr(2, 1, 0)  # thmInfo
            w.ctor_hdr(0, 3, 0)
            w.ctor_hdr(0, 3, 0); w.bref(b["H"]); w.i64(0)
            w.exprish(); w.u8(0x0A); w.i64(0)
            # value: app (lit nat (-1 -> 2^63-1)) (lit nat (-4369050681693175808 -> 0x435dc45555555500))
            w.exprish()
            w.u8(0x21)
            w.u8(0x0B); w.ctor_hdr(0, 1, 0); w.i64(-1)
            w.u8(0x0B); w.ctor_hdr(0, 1, 0); w.i64(-4369050681693175808)
            w.i64(0)
        _write_simple_module(w, [_cn], [_ci])
        p = str(tmpdir.join("nat63.ltar"))
        with open(p, "wb") as f:
            f.write(_pack_ltar([{"name": "N63.olean", "kind": 1, "payload": w.build_lgz2()}]))
        res = _ltar.load_ltar_path(p)
        try:
            expected = (-4369050681693175808) & ((1 << 63) - 1)
            d = res.declarations[0].materialize(res.dag)
            assert d.name.str() == "H.%d" % expected
            assert d.kind.value.fn.val.str() == str((1 << 63) - 1)
            assert d.kind.value.arg.val.str() == str(expected)
        finally:
            res.dag.free()

    def test_multi_module_shared_names_and_levels_intern_and_check(self, tmpdir):
        """Loading an 8-module `.ltar` archive reuses `FlatDAG`'s persistent
        name and level interning maps across `.olean` entries (avoiding
        O(M * |names|) re-hashing), deduplicates shared names/levels, releases
        temporary intern maps on return, and type-checks cleanly."""
        num_chain = 7

        def _build_base_module():
            w = _LgzWriter()
            b = {}

            def _mk_base():
                b["Base"] = w.share(lambda: w.name_str_e(lambda: w.i64(0), "Base"))

            def _cn_ty():
                b["Base.Ty"] = w.share(lambda: (w.exprish(), w.name_str_e(_mk_base, "Ty")))

            def _cn_val():
                b["Base.val"] = w.share(lambda: (
                    w.exprish(), w.name_str_e(lambda: w.bref(b["Base"]), "val"),
                ))

            def _cn_u():
                b["Base.U"] = w.share(lambda: (
                    w.exprish(), w.name_str_e(lambda: w.bref(b["Base"]), "U"),
                ))

            def _ci_ty():
                w.ctor_hdr(0, 1, 0)
                w.ctor_hdr(0, 1, 1)
                w.ctor_hdr(0, 3, 0)
                w.bref(b["Base.Ty"])
                w.ctor_hdr(1, 2, 0)
                b["u"] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), "u")))
                w.i64(0)
                w.exprish()
                w.u8(0x0A)
                w.u8(0x02)
                b["lvl_u"] = w.share(lambda: (w.u8(0x05), w.bref(b["u"])))
                w.emit("\x00" * 8)

            def _ci_val():
                w.ctor_hdr(0, 1, 0)
                w.ctor_hdr(0, 1, 1)
                w.ctor_hdr(0, 3, 0)
                w.bref(b["Base.val"])
                w.ctor_hdr(1, 2, 0); w.bref(b["u"]); w.i64(0)
                w.exprish()
                w.u8(0x40)
                w.bref(b["Base.Ty"])
                w.ctor_hdr(1, 2, 0); w.bref(b["lvl_u"]); w.i64(0)
                w.emit("\x00" * 8)

            def _ci_u():
                w.ctor_hdr(0, 1, 0)
                w.ctor_hdr(0, 1, 1)
                w.ctor_hdr(0, 3, 0)
                w.bref(b["Base.U"])
                w.ctor_hdr(1, 2, 0); w.bref(b["u"]); w.i64(0)
                w.exprish()
                w.u8(0x0A)
                w.u8(0x03)  # max (param u) (succ 0)
                w.bref(b["lvl_u"])
                w.u8(0x02); w.i64(0)
                w.emit("\x00" * 8)

            _write_simple_module(w, [_cn_ty, _cn_val, _cn_u], [_ci_ty, _ci_val, _ci_u])
            return w.build_lgz2()

        def _build_chain_module(k):
            w = _LgzWriter()
            b = {}

            def _mk_chain():
                b["Chain"] = w.share(lambda: w.name_str_e(lambda: w.i64(0), "Chain"))

            def _cn_id():
                b["id"] = w.share(lambda: (w.exprish(), w.name_str_e(_mk_chain, "id_%d" % k)))

            def _cn_thm():
                b["thm"] = w.share(lambda: (
                    w.exprish(), w.name_str_e(lambda: w.bref(b["Chain"]), "thm_%d" % k),
                ))

            def _cn_uconst():
                b["uconst"] = w.share(lambda: (
                    w.exprish(), w.name_str_e(lambda: w.bref(b["Chain"]), "uconst_%d" % k),
                ))

            def _ci_id():
                w.ctor_hdr(1, 1, 0)  # defnInfo
                w.ctor_hdr(0, 4, 1)  # DefinitionVal
                w.ctor_hdr(0, 3, 0)  # ConstantVal
                w.bref(b["id"])
                def _u_name():
                    b["u"] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), "u")))
                b["u_list"] = w.share(lambda: (w.ctor_hdr(1, 2, 0), _u_name(), w.i64(0)))
                # type: ∀ {α : Sort (succ u)}, ∀ (x : #0), #1
                w.exprish()
                w.u8(0x1D)  # forallE implicit
                w.name_str_e(lambda: w.i64(0), "α")
                w.u8(0x0A)
                def _lvl_u():
                    b["lvl_u"] = w.share(lambda: (w.u8(0x05), w.bref(b["u"])))
                b["lvl_succ_u"] = w.share(lambda: (w.u8(0x02), _lvl_u()))
                w.u8(0x1C)  # forallE default
                w.name_str_e(lambda: w.i64(0), "x")
                w.u8(0x07); w.i64(0)
                w.u8(0x07); w.i64(1)
                # value: fun {α : Sort (succ u)} (x : #0) => #0
                w.exprish()
                w.u8(0x19)  # lam implicit
                w.name_str_e(lambda: w.i64(0), "α")
                w.u8(0x0A); w.bref(b["lvl_succ_u"])
                w.u8(0x18)  # lam default
                w.name_str_e(lambda: w.i64(0), "x")
                w.u8(0x07); w.i64(0)
                w.u8(0x07); w.i64(0)
                w.i64(1)  # abbrev
                w.i64(0)  # all
                w.emit("\x01" + "\x00" * 7)  # safe

            def _ci_thm():
                w.ctor_hdr(1, 1, 0)  # defnInfo
                w.ctor_hdr(0, 4, 1)  # DefinitionVal
                w.ctor_hdr(0, 3, 0)  # ConstantVal
                w.bref(b["thm"])
                w.bref(b["u_list"])
                def _base_name():
                    b["Base"] = w.share(lambda: w.name_str_e(lambda: w.i64(0), "Base"))
                def _base_ty_name():
                    b["Base.Ty"] = w.share(lambda: w.name_str_e(_base_name, "Ty"))
                def _lvls_u():
                    b["lvls_u"] = w.share(lambda: (
                        w.ctor_hdr(1, 2, 0), w.bref(b["lvl_u"]), w.i64(0),
                    ))
                b["Base.Ty_expr"] = w.share(lambda: (
                    w.exprish(), w.u8(0x40), _base_ty_name(), _lvls_u(),
                ))
                # value: Chain.id_k.{u} Base.Ty.{u} prev
                w.exprish()
                w.u8(0x42)
                w.bref(b["id"])
                w.bref(b["lvls_u"])
                w.bref(b["Base.Ty_expr"])
                w.u8(0x40)
                if k == 1:
                    w.name_str_e(lambda: w.bref(b["Base"]), "val")
                else:
                    w.name_str_e(lambda: w.bref(b["Chain"]), "thm_%d" % (k - 1))
                w.bref(b["lvls_u"])
                w.i64(1)  # abbrev
                w.i64(0)  # all
                w.emit("\x01" + "\x00" * 7)  # safe

            def _ci_uconst():
                w.ctor_hdr(1, 1, 0)  # defnInfo
                w.ctor_hdr(0, 4, 1)  # DefinitionVal
                w.ctor_hdr(0, 3, 0)  # ConstantVal
                w.bref(b["uconst"])
                w.bref(b["u_list"])
                w.exprish()
                w.u8(0x1C)
                w.name_str_e(lambda: w.i64(0), "T")
                w.u8(0x0A)
                b["lvl_max"] = w.share(lambda: (
                    w.u8(0x03), w.bref(b["lvl_u"]), w.u8(0x02), w.i64(0),
                ))
                w.u8(0x1C)
                w.name_str_e(lambda: w.i64(0), "x")
                w.u8(0x07); w.i64(0)
                w.u8(0x07); w.i64(1)
                w.exprish()
                w.u8(0x18)
                w.name_str_e(lambda: w.i64(0), "T")
                w.u8(0x0A); w.bref(b["lvl_max"])
                w.u8(0x18)
                w.name_str_e(lambda: w.i64(0), "x")
                w.u8(0x07); w.i64(0)
                w.u8(0x07); w.i64(0)
                w.i64(1)  # abbrev
                w.i64(0)  # all
                w.emit("\x01" + "\x00" * 7)  # safe

            _write_simple_module(
                w, [_cn_id, _cn_thm, _cn_uconst], [_ci_id, _ci_thm, _ci_uconst],
            )
            return w.build_lgz2()

        # Pack all 8 modules in reverse dependency order (Mod7 .. Mod0).
        entries = [
            {"name": "Mod%d.olean" % k, "kind": 1, "payload": _build_chain_module(k)}
            for k in range(num_chain, 0, -1)
        ]
        entries.append({"name": "Mod0.olean", "kind": 1, "payload": _build_base_module()})
        p = str(tmpdir.join("multi_mod.ltar"))
        with open(p, "wb") as f:
            f.write(_pack_ltar(entries, magic="LTR3"))

        for keep_binders in (False, True):
            res = _ltar.load_ltar_path(p, keep_binder_names=keep_binders)
            try:
                assert len(res.declarations) == 3 + 3 * num_chain
                # Temporary interning tables must be released after load_ltar_path.
                assert res.dag._intern_name_map is None
                assert res.dag._intern_level_map is None
                # Shared names and levels must be strictly deduplicated across entries.
                dag_name_strs = [nm.str() for nm in res.dag.names]
                assert len(dag_name_strs) == len(set(dag_name_strs))
                assert len(res.dag.levels) == len({id(lv) for lv in res.dag.levels})
                # Exactly 5 distinct levels across all 8 modules:
                # 0, succ 0, param u, succ (param u), max (param u) (succ 0).
                assert len(res.dag.levels) == 5
                if keep_binders:
                    for bname in ("α", "x", "T"):
                        assert dag_name_strs.count(bname) == 1
                else:
                    for bname in ("α", "x", "T"):
                        assert bname not in dag_name_strs

                ordered, groups = _topo.order_declarations(
                    res.declarations, res.dag, res.num_nodes,
                )
                env = Environment()
                env.set_dag(res.dag)
                try:
                    for i in range(len(ordered)):
                        env.register_declaration(ordered[i], group=groups[i], ordered=True)
                    for d in ordered:
                        assert env.check_decl(d) is None
                finally:
                    env.release_dag()
            finally:
                res.dag.free()

    def test_lean_abi_limbs_to_bigint_and_tables(self):
        from rpython.rlib.rarithmetic import r_ulonglong

        from rpylean._objects import _lean_abi
        from rpylean._rlib.rbigint import limbs_to_bigint
        from rpylean.objects import SAFETY_PARTIAL

        assert limbs_to_bigint([], 0, 0).str() == "0"
        cases = [
            [0],
            [42],
            [1 << 32],
            [(1 << 64) - 1],
            [0, 1],
            [0x123456789ABCDEF0, 0xFEDCBA9876543210, 0x0000000100000002],
            [(i * 0x0102030405060708 + 1) & 0xFFFFFFFFFFFFFFFF for i in range(10)],
        ]
        for vals in cases:
            limbs = [r_ulonglong(v) for v in vals]
            expected = 0
            for idx in range(len(vals) - 1, -1, -1):
                expected = (expected << 64) | vals[idx]
            assert limbs_to_bigint(limbs, 0, len(limbs)).str() == str(expected)

        # Sub-range slicing [2, 7)
        sub_vals = cases[-1]
        sub_limbs = [r_ulonglong(v) for v in sub_vals]
        sub_expected = 0
        for idx in range(6, 1, -1):
            sub_expected = (sub_expected << 64) | sub_vals[idx]
        assert limbs_to_bigint(sub_limbs, 2, 7).str() == str(sub_expected)

        # Binder style and safety tables
        for i in range(len(_lean_abi.BINDER_STYLES)):
            assert _lean_abi.binder_style_from_lean(i) == _lean_abi.BINDER_STYLES[i]
        assert _lean_abi.binder_style_from_lean(-1) == _lean_abi.BINDER_STYLES[0]
        assert _lean_abi.binder_style_from_lean(99) == _lean_abi.BINDER_STYLES[0]
        assert _lean_abi.SAFETY_FROM_LEAN == [SAFETY_UNSAFE, SAFETY_SAFE, SAFETY_PARTIAL]

        # Shared DefinitionVal.all normalization (`def_mutual_all`)
        a = Name.simple("A")
        b = Name.simple("B")
        for safety in (SAFETY_SAFE, SAFETY_PARTIAL, SAFETY_UNSAFE):
            assert _lean_abi.def_mutual_all(a, safety, []) is None
            assert _lean_abi.def_mutual_all(a, safety, [a, b]) == [a, b]
        assert _lean_abi.def_mutual_all(a, SAFETY_SAFE, [a]) is None
        assert _lean_abi.def_mutual_all(a, SAFETY_UNSAFE, [a]) is None
        assert _lean_abi.def_mutual_all(a, SAFETY_PARTIAL, [a]) == [a]
        assert _lean_abi.def_mutual_all(a, SAFETY_PARTIAL, [b]) is None

    def test_lgz_def_mutual_all_normalization(self, tmpdir):
        """LGZ uses `def_mutual_all`: keeps 1-element `all=[self]` only for
        `partial` defs, drops it for `safe` and mismatched `partial` defs."""
        w = _LgzWriter()
        b = {}

        def _cn(nm):
            def _f():
                b[nm] = w.share(lambda: (
                    w.exprish(), w.name_str_e(lambda: w.i64(0), nm),
                ))
            return _f

        def _def(nm, all_nm, safety_byte):
            def _f():
                w.ctor_hdr(1, 1, 0)  # defnInfo
                w.ctor_hdr(0, 4, 1)  # DefinitionVal
                w.ctor_hdr(0, 3, 0)  # ConstantVal
                w.bref(b[nm])
                w.i64(0)
                w.exprish()
                w.u8(0x0A)
                w.i64(0)
                w.exprish()
                w.u8(0x0A)
                w.i64(0)
                w.i64(0)  # opaque hint
                w.ctor_hdr(1, 2, 0)
                w.bref(b[all_nm])
                w.i64(0)
                w.emit(chr(safety_byte) + "\x00" * 7)
            return _f

        _write_simple_module(
            w,
            [_cn("p_self"), _cn("s_self"), _cn("p_other")],
            [
                _def("p_self", "p_self", 2),
                _def("s_self", "s_self", 1),
                _def("p_other", "s_self", 2),
            ],
        )
        p = str(tmpdir.join("def_mutual_all.ltar"))
        with open(p, "wb") as f:
            f.write(_pack_ltar([
                {"name": "D.olean", "kind": 1, "payload": w.build_lgz2()},
            ]))
        res = _ltar.load_ltar_path(p)
        try:
            by_name = {d.name.str(): d for d in res.declarations}
            assert by_name["p_self"].kind.all == [Name.simple("p_self")]
            assert by_name["s_self"].kind.all is None
            assert by_name["p_other"].kind.all is None
        finally:
            res.dag.free()

    def test_name_pool_single_intern_and_big_names_cache(self):
        """`_NamePool` interns each Name chain component exactly once and
        caches `to_dag[tid]` for both FlatNames entries and `big_names`."""
        from rpython.rlib.rbigint import rbigint

        from rpylean._parser._lgz_wire import _NamePool

        dag = FlatDAG.new_interning(64)
        pool = _NamePool(dag, initial_cap=64)
        try:
            intern_calls = [0]
            orig_intern = dag._intern_name

            def counting_intern(nm):
                intern_calls[0] += 1
                return orig_intern(nm)

            dag._intern_name = counting_intern

            # Anonymous fast paths
            assert pool.to_dag_idx(0) == 0
            assert pool.materialize_obj(0) is Name.ANONYMOUS
            assert intern_calls[0] == 0

            # Multi-component chain via to_dag_idx: each component interned once
            tid_a = pool.add_str(0, "A")
            tid_ab = pool.add_str(tid_a, "B")
            tid_abc = pool.add_str(tid_ab, "C")
            idx_abc = pool.to_dag_idx(tid_abc)
            assert intern_calls[0] == 3
            assert int(pool.to_dag[tid_a]) == pool.to_dag_idx(tid_a) + 1
            assert int(pool.to_dag[tid_ab]) == pool.to_dag_idx(tid_ab) + 1
            assert int(pool.to_dag[tid_abc]) == idx_abc + 1

            # Subsequent materialize_obj / to_dag_idx hit cache with 0 intern calls
            nm_abc = pool.materialize_obj(tid_abc)
            assert nm_abc is dag.names[idx_abc]
            assert nm_abc is Name.from_str("A.B.C")
            assert pool.to_dag_idx(tid_abc) == idx_abc
            assert intern_calls[0] == 3

            # materialize_obj called first on a fresh chain interns once & caches
            tid_x = pool.add_str(0, "X")
            tid_xy = pool.add_str(tid_x, "Y")
            nm_xy = pool.materialize_obj(tid_xy)
            assert intern_calls[0] == 5
            idx_xy = pool.to_dag_idx(tid_xy)
            assert intern_calls[0] == 5
            assert nm_xy is dag.names[idx_xy]
            assert nm_xy is Name.from_str("X.Y")
            assert int(pool.to_dag[tid_xy]) == idx_xy + 1

            # big_names (>64-bit Nat): to_dag_idx interns once & caches to_dag[tid]
            big1 = rbigint.fromstr("340282366920938463463374607431768211456")
            tid_big1 = pool.add_num_big(tid_a, big1)
            assert tid_big1 in pool.big_names
            assert int(pool.to_dag[tid_big1]) == 0
            idx_big1 = pool.to_dag_idx(tid_big1)
            assert intern_calls[0] == 6
            assert int(pool.to_dag[tid_big1]) == idx_big1 + 1
            nm_big1 = pool.materialize_obj(tid_big1)
            assert intern_calls[0] == 6
            assert nm_big1 is dag.names[idx_big1]
            assert nm_big1 is pool.big_names[tid_big1]

            # big_names ancestor walk + materialize_obj-first caching
            big2 = rbigint.fromstr("680564733841876926926749214863536422912")
            tid_big2 = pool.add_num_big(tid_a, big2)
            tid_big2_child = pool.add_str(tid_big2, "sub")
            nm_child = pool.materialize_obj(tid_big2_child)
            assert intern_calls[0] == 7
            idx_child = pool.to_dag_idx(tid_big2_child)
            assert intern_calls[0] == 7
            assert nm_child is dag.names[idx_child]
            assert nm_child is pool.big_names[tid_big2].child("sub")
            assert int(pool.to_dag[tid_big2_child]) == idx_child + 1

            nm_big2 = pool.materialize_obj(tid_big2)
            assert intern_calls[0] == 8
            idx_big2 = pool.to_dag_idx(tid_big2)
            assert intern_calls[0] == 8
            assert nm_big2 is dag.names[idx_big2]
            assert nm_big2 is pool.big_names[tid_big2]
            assert int(pool.to_dag[tid_big2]) == idx_big2 + 1

            # Hoisted _grow_to_dag across a chain extending past initial_cap=64
            cur = 0
            for i in range(70):
                cur = pool.add_str(cur, "n%d" % i)
            idx_deep = pool.to_dag_idx(cur)
            assert pool.to_dag_cap > cur
            assert int(pool.to_dag[cur]) == idx_deep + 1
            assert pool.materialize_obj(cur) is dag.names[idx_deep]

            # Uninitialized tid guard
            with pytest.raises(LtarError):
                pool.to_dag_idx(9999)
        finally:
            pool.free()
            dag.free()


# ---- Tests for _topo ------------------------------------------------------

def _intern_decls(decls):
    dag = FlatDAG.new_interning(64)
    out = []
    for d in decls:
        tid = dag.intern_expr(d.type)
        d.type_id = tid
        d.kind.intern_into(dag)
        out.append(d)
    return out, dag, dag._intern_next


class TestTopoOrder(object):
    def test_reverse_chain_ordered_and_checked(self):
        # C depends on B, B depends on a_pf, a_pf depends on A : Prop.
        # Pass in reverse order [C, B, a_pf, A].
        a = Name.simple("A").axiom(PROP)
        a_pf = Name.simple("a_pf").axiom(a.const())
        b = Name.simple("B").definition(type=a.const(), value=a_pf.const())
        c = Name.simple("C").theorem(type=a.const(), value=b.const())
        decls, dag, n = _intern_decls([c, b, a_pf, a])
        try:
            ordered, groups = _topo.order_declarations(decls, dag, n)
            assert [d.name.str() for d in ordered] == ["A", "a_pf", "B", "C"]
            env = Environment()
            env.set_dag(dag)
            for i in range(len(ordered)):
                env.register_declaration(ordered[i], group=groups[i], ordered=True)
            assert [d.index for d in ordered] == [0, 1, 2, 3]
            for d in ordered:
                assert env.check_decl(d) is None
        finally:
            dag.free()

    def test_shuffled_inductive_and_litnat_and_quotient(self):
        # Build Eq, Nat, Quot, Quot.mk, plus defs using LitNat(7).
        # Give them in completely scrambled reverse order and verify full kernel check!
        from rpython.rlib.rbigint import rbigint

        from rpylean._objects._exprs import _mk_litnat
        from rpylean.objects import BVar, ForAll, Lambda, Sort

        u = Name.simple("u")
        lu = u.as_level_param()
        su = Sort(lu)

        # Eq.{u} : {α : Sort u} → α → α → Prop
        eq_nm = Name.simple("Eq")
        eq_refl_nm = eq_nm.child("refl")
        eq_ty = ForAll(
            Name.simple("α").implicit_binder(su),
            ForAll(
                Name.simple("a").binder(BVar(0)),
                ForAll(Name.simple("b").binder(BVar(1)), PROP),
            ),
        )
        eq_refl_ty = ForAll(
            Name.simple("α").implicit_binder(su),
            ForAll(
                Name.simple("a").binder(BVar(0)),
                eq_nm.const([lu]).app(BVar(1), BVar(0), BVar(0)),
            ),
        )
        eq_decl = eq_nm.inductive(
            type=eq_ty, all=[eq_nm], num_params=2, num_indices=1,
            ctor_names=[eq_refl_nm], levels=[u],
        )
        eq_refl_decl = eq_refl_nm.constructor(
            type=eq_refl_ty, num_params=2, num_fields=0, cidx=0,
            induct=eq_nm, levels=[u],
        )

        # Nat : Type 0, Nat.zero : Nat, Nat.succ : Nat → Nat
        nat_nm = Name.simple("Nat")
        nat_zero_nm = nat_nm.child("zero")
        nat_succ_nm = nat_nm.child("succ")
        nat_decl = nat_nm.inductive(
            type=Sort(LEVEL_ZERO.succ()), all=[nat_nm],
            is_recursive=True, ctor_names=[nat_zero_nm, nat_succ_nm],
        )
        nat_zero_decl = nat_zero_nm.constructor(
            type=nat_nm.const(), num_params=0, num_fields=0, cidx=0, induct=nat_nm,
        )
        nat_succ_decl = nat_succ_nm.constructor(
            type=ForAll(Name.simple("n").binder(nat_nm.const()), nat_nm.const()),
            num_params=0, num_fields=1, cidx=1, induct=nat_nm,
        )

        # Quotient family
        q_nm = Name.simple("Quot")
        q_mk_nm = q_nm.child("mk")
        r_ty = ForAll(
            Name.simple("a").binder(BVar(0)),
            ForAll(Name.simple("b").binder(BVar(1)), PROP),
        )
        q_decl = q_nm.quotient(
            type=ForAll(
                Name.simple("α").implicit_binder(su),
                ForAll(Name.simple("r").binder(r_ty), LEVEL_ONE.max(lu).sort()),
            ),
            kind=Quotient.KIND_TYPE, levels=[u],
        )
        q_mk_decl = q_mk_nm.quotient(
            type=ForAll(
                Name.simple("α").implicit_binder(su),
                ForAll(
                    Name.simple("r").binder(r_ty),
                    ForAll(
                        Name.simple("a").binder(BVar(1)),
                        q_nm.const([lu]).app(BVar(2), BVar(1)),
                    ),
                ),
            ),
            kind=Quotient.KIND_CTOR, levels=[u],
        )
        # Def using LitNat(7) WITHOUT mentioning Nat explicitly in its value!
        seven = Name.simple("seven").definition(
            type=nat_nm.const(), value=_mk_litnat(rbigint.fromint(7)),
        )
        use_lit = Name.simple("use_lit").definition(
            type=ForAll(Name.simple("x").binder(nat_nm.const()), nat_nm.const()),
            value=Lambda(Name.simple("x").binder(nat_nm.const()), _mk_litnat(rbigint.fromint(42))),
        )

        scrambled = [
            use_lit, seven, q_mk_decl, q_decl,
            nat_succ_decl, nat_zero_decl, nat_decl,
            eq_refl_decl, eq_decl,
        ]
        decls, dag, n = _intern_decls(scrambled)
        try:
            ordered, groups = _topo.order_declarations(decls, dag, n)
            names = [d.name.str() for d in ordered]
            # Nat block must be contiguous in canonical order and precede seven/use_lit.
            i_nat = names.index("Nat")
            assert names[i_nat : i_nat + 3] == ["Nat", "Nat.zero", "Nat.succ"]
            assert groups[i_nat] == groups[i_nat + 1] == groups[i_nat + 2] >= 0
            assert i_nat + 2 < names.index("seven")
            assert i_nat + 2 < names.index("use_lit")
            # Quot must precede Quot.mk
            assert names.index("Quot") < names.index("Quot.mk")

            env = Environment()
            env.set_dag(dag)
            for i in range(len(ordered)):
                env.register_declaration(ordered[i], group=groups[i], ordered=True)
            for d in ordered:
                if d.name.str() in ("Nat", "Nat.zero", "Nat.succ", "Eq", "Eq.refl"):
                    continue  # minimal synthetic inductives without recursors
                assert env.check_decl(d) is None
        finally:
            dag.free()

    def test_litbytearray_depends_on_bytearray_not_string(self):
        from rpylean._objects._exprs import _mk_litbytearray

        ba_nm = Name.simple("ByteArray")
        ba_decl = ba_nm.axiom(type=LEVEL_ONE.sort())
        use_ba = Name.simple("use_ba").definition(
            type=ba_nm.const(), value=_mk_litbytearray("\x01\x02"),
        )
        # No `String` in decls; `use_ba` before `ByteArray` must reorder cleanly!
        decls, dag, n = _intern_decls([use_ba, ba_decl])
        try:
            ordered, _ = _topo.order_declarations(decls, dag, n)
            assert [d.name.str() for d in ordered] == ["ByteArray", "use_ba"]
        finally:
            dag.free()

    def test_detects_direct_mutual_and_shared_dag_cycles(self):
        # 1. Self-referential safe theorem -> CyclicDeclarations
        t_nm = Name.simple("loop_thm")
        t = t_nm.theorem(type=PROP, value=t_nm.const())
        decls, dag, n = _intern_decls([t])
        try:
            with pytest.raises(CyclicDeclarations):
                _topo.order_declarations(decls, dag, n)
        finally:
            dag.free()

        # 2. 2-cycle: A -> B -> A
        a_nm = Name.simple("A")
        b_nm = Name.simple("B")
        a = a_nm.definition(type=PROP, value=b_nm.const())
        b = b_nm.definition(type=PROP, value=a_nm.const())
        decls, dag, n = _intern_decls([a, b])
        try:
            with pytest.raises(CyclicDeclarations) as exc:
                _topo.order_declarations(decls, dag, n)
            cycle_names = [nm.str() for nm in exc.value.cycle]
            assert cycle_names[0] == cycle_names[-1]
            assert set(cycle_names) == {"A", "B"}
        finally:
            dag.free()

        # 3. Cycle between an unsafe block and a safe definition through a
        #    shared FlatDAG node (regression test for block-node marking!).
        u_nm = Name.simple("U")
        s_nm = Name.simple("S")
        shared_expr = u_nm.const().app(s_nm.const())
        u_def = u_nm.definition(type=PROP, value=shared_expr, safety=SAFETY_UNSAFE)
        s_def = s_nm.definition(type=PROP, value=shared_expr, safety=SAFETY_SAFE)
        decls, dag, n = _intern_decls([u_def, s_def])
        try:
            with pytest.raises(CyclicDeclarations):
                _topo.order_declarations(decls, dag, n)
        finally:
            dag.free()

    def test_allows_self_referencing_unsafe_def_and_recursor(self):
        # Unsafe definition referencing itself (and a theorem sharing that subterm).
        u_nm = Name.simple("u_rec")
        shared_app = u_nm.const().app(u_nm.const())
        u_def = u_nm.definition(type=PROP, value=shared_app, safety=SAFETY_UNSAFE)
        thm = Name.simple("uses_u").theorem(type=PROP, value=shared_app)
        decls, dag, n = _intern_decls([thm, u_def])
        try:
            ordered, groups = _topo.order_declarations(decls, dag, n)
            assert [d.name.str() for d in ordered] == ["u_rec", "uses_u"]
            assert groups[0] >= 0
            assert groups[1] < 0
        finally:
            dag.free()


# ---- CLI & facade integration tests ---------------------------------------

def _build_valid_ltar_bytes(reverse_order=True):
    """Build a small valid `.ltar` with:
      - Axiom A : Prop
      - Axiom a_pf : A
      - Definition id_prop (x : A) : A := x
      - Theorem thm_a : A := id_prop a_pf
    Optionally stored in reverse dependency order to verify topological sort."""
    w = _LgzWriter()
    brefs = {}

    def _mk_name(s):
        return lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), s))

    def _cval(name_bref, type_fn):
        w.ctor_hdr(0, 3, 0)
        w.bref(name_bref)
        w.i64(0)  # levelParams = []
        type_fn()

    def _const_a():
        w.exprish(); w.u8(0x40); w.bref(brefs["A"]); w.i64(0)

    def _prop():
        w.exprish(); w.u8(0x0A); w.i64(0)

    def _write_ax_a():
        w.ctor_hdr(0, 1, 0)  # axiomInfo
        w.ctor_hdr(0, 1, 1)
        _cval(brefs["A"], _prop)
        w.emit("\x00" * 8)

    def _write_ax_apf():
        w.ctor_hdr(0, 1, 0)
        w.ctor_hdr(0, 1, 1)
        _cval(brefs["a_pf"], _const_a)
        w.emit("\x00" * 8)

    def _write_def_id():
        w.ctor_hdr(1, 1, 0)  # defnInfo
        w.ctor_hdr(0, 4, 1)
        def _ty():
            w.exprish()
            w.u8(0x1C)  # forallE default
            w.name_str_e(lambda: w.i64(0), "my_arg")
            w.u8(0x40); w.bref(brefs["A"]); w.i64(0)
            w.u8(0x40); w.bref(brefs["A"]); w.i64(0)
        _cval(brefs["id_prop"], _ty)
        # value: fun (my_arg : A) => #0
        w.exprish()
        w.u8(0x18)  # lam default
        w.name_str_e(lambda: w.i64(0), "my_arg")
        w.u8(0x40); w.bref(brefs["A"]); w.i64(0)
        w.u8(0x07); w.i64(0)
        w.i64(1)  # hints = abbrev (scalar 1)
        w.i64(0)  # all = []
        w.emit("\x01" + "\x00" * 7)  # safe

    def _write_thm():
        w.ctor_hdr(2, 1, 0)  # thmInfo
        w.ctor_hdr(0, 3, 0)
        _cval(brefs["thm_a"], _const_a)
        w.exprish()
        w.u8(0x41)  # const + 1 arg: id_prop a_pf
        w.bref(brefs["id_prop"]); w.i64(0)
        w.u8(0x40); w.bref(brefs["a_pf"]); w.i64(0)
        w.i64(0)  # all

    names = ["A", "a_pf", "id_prop", "thm_a"]
    if reverse_order:
        order = ["thm_a", "id_prop", "a_pf", "A"]
    else:
        order = list(names)
    writers = {
        "A": _write_ax_a,
        "a_pf": _write_ax_apf,
        "id_prop": _write_def_id,
        "thm_a": _write_thm,
    }

    def _cn_fn(nm):
        def _f():
            brefs[nm] = w.share(_mk_name(nm))
        return _f

    _write_simple_module(
        w,
        [_cn_fn(nm) for nm in names],
        [writers[nm] for nm in order],
    )
    return _pack_ltar(
        entries=[{"name": "Demo.olean", "kind": 1, "payload": w.build_lgz2()}],
        magic="LTR3",
    )


def _run_cli(argv, expected_exit=0):
    from io import BytesIO

    from rpylean.cli import cli as rpylean_cli

    stdin = BytesIO()
    stdout, stderr = BytesIO(), BytesIO()
    got = rpylean_cli.main(argv, (stdin, stdout, stderr))
    assert got == expected_exit, stderr.getvalue()
    return stdout.getvalue(), stderr.getvalue()


class TestLtarCLI(object):
    def test_check_serial_and_parallel(self, tmpdir):
        p = str(tmpdir.join("demo.ltar"))
        with open(p, "wb") as f:
            f.write(_build_valid_ltar_bytes(reverse_order=True))

        _, err = _run_cli(["rpylean", "check", "-j", "1", p], expected_exit=0)
        assert "summary: 4/4 decls checked" in err

        _, err2 = _run_cli(["rpylean", "check", "-j", "2", p], expected_exit=0)
        assert "summary: 4/4 decls checked" in err2

    def test_dump_and_export_roundtrip_and_repl(self, tmpdir):
        from rpylean.parser import from_export_str

        p = str(tmpdir.join("demo.ltar"))
        with open(p, "wb") as f:
            f.write(_build_valid_ltar_bytes(reverse_order=True))

        # Pretty dump preserves binder names ("my_arg")!
        out, _ = _run_cli(["rpylean", "dump", "--color", "no", p], expected_exit=0)
        assert "axiom A" in out
        assert "def id_prop" in out
        assert "my_arg" in out
        assert "theorem thm_a" in out

        # `dump --export` emits valid lean4export NDJSON that type-checks!
        ndjson, _ = _run_cli(["rpylean", "dump", "--export", p], expected_exit=0)
        env = from_export_str(ndjson)
        try:
            assert len(env.declarations) == 4
            for decl in env.all():
                assert env.check_decl(decl) is None
        finally:
            env.close()

        # `repl --command` loads `.ltar` directly!
        rout, _ = _run_cli(
            ["rpylean", "repl", "--color", "no", "--command", "print thm_a", p],
            expected_exit=0,
        )
        assert "thm_a" in rout

    def test_check_reports_cycles_unknown_quotient_and_corrupt_ltar(self, tmpdir):
        # 1. Cyclic `.ltar` -> exit 1 with cycle diagnostic
        w = _LgzWriter()
        b = {}
        def _cn(nm):
            def _f():
                b[nm] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), nm)))
            return _f
        def _thm(nm, target_nm):
            def _f():
                w.ctor_hdr(2, 1, 0)
                w.ctor_hdr(0, 3, 0)
                w.ctor_hdr(0, 3, 0); w.bref(b[nm]); w.i64(0); w.exprish(); w.u8(0x0A); w.i64(0)
                w.exprish(); w.u8(0x40); w.bref(b[target_nm]); w.i64(0)
                w.i64(0)
            return _f
        _write_simple_module(w, [_cn("X"), _cn("Y")], [_thm("X", "Y"), _thm("Y", "X")])
        cyc_path = str(tmpdir.join("cycle.ltar"))
        with open(cyc_path, "wb") as f:
            f.write(_pack_ltar([{"name": "C.olean", "kind": 1, "payload": w.build_lgz2()}]))
        _, err = _run_cli(["rpylean", "check", "--color", "no", "-j", "1", cyc_path], expected_exit=1)
        assert "Cyclic declaration dependency" in err

        # 2. Unknown quotient name -> exit 1
        w2 = _LgzWriter()
        b2 = {}
        def _cn2():
            b2["BadQ"] = w2.share(lambda: (w2.exprish(), w2.name_str_e(lambda: w2.i64(0), "BadQ")))
        def _q():
            w2.ctor_hdr(4, 1, 0)
            w2.ctor_hdr(0, 1, 1)
            w2.ctor_hdr(0, 3, 0); w2.bref(b2["BadQ"]); w2.i64(0); w2.exprish(); w2.u8(0x0A); w2.i64(0)
            w2.emit("\x00" * 8)
        _write_simple_module(w2, [_cn2], [_q])
        q_path = str(tmpdir.join("badq.ltar"))
        with open(q_path, "wb") as f:
            f.write(_pack_ltar([{"name": "Q.olean", "kind": 1, "payload": w2.build_lgz2()}]))
        _, err2 = _run_cli(["rpylean", "check", "--color", "no", "-j", "1", q_path], expected_exit=1)
        assert "Unknown quotient declaration" in err2

        # 3. Truncated/corrupt `.ltar` -> exit 1 with LtarError
        bad_path = str(tmpdir.join("corrupt.ltar"))
        with open(bad_path, "wb") as f:
            f.write("LTR3\x00\x00")
        _, err3 = _run_cli(["rpylean", "check", "--color", "no", "-j", "1", bad_path], expected_exit=1)
        assert "Invalid ltar archive" in err3


# ---- Soundness & adversarial-input regression tests -----------------------

class TestLtarSoundnessAndSafety(object):
    def test_cross_kind_all_cannot_merge_safe_recursors_into_cycle(self):
        """Soundness C1: an unsafe/partial Definition with all=[A, B] must not
        merge Inductive A and Inductive B so A.rec <-> B.rec forms a safe cycle."""
        a = Name.simple("A")
        b = Name.simple("B")
        a_rec = a.child("rec")
        b_rec = b.child("rec")
        bridge = Name.simple("bridge").definition(
            type=PROP, value=PROP, safety=SAFETY_UNSAFE, all=[a, b],
        )
        ind_a = a.inductive(type=PROP, all=[a], ctor_names=[])
        ind_b = b.inductive(type=PROP, all=[b], ctor_names=[])
        rec_a = a_rec.recursor(type=b_rec.const(), all=[a], rules=[])
        rec_b = b_rec.recursor(type=a_rec.const(), all=[b], rules=[])
        decls, dag, n = _intern_decls([bridge, ind_a, ind_b, rec_a, rec_b])
        try:
            with pytest.raises(CyclicDeclarations):
                _topo.order_declarations(decls, dag, n)
        finally:
            dag.free()

    def test_forged_partial_all_rejected_and_safe_cannot_use_partial_loop(self):
        """Soundness C2: forged all=[Ghost, loop] cannot form a block; even a
        valid 1-element partial mutualDefnDecl cannot be referenced by safe code."""
        from rpylean.objects import SAFETY_PARTIAL

        ghost = Name.simple("Ghost")
        loop = Name.simple("loop")
        forged = loop.definition(
            type=PROP, value=loop.const(), safety=SAFETY_PARTIAL,
            all=[ghost, loop],
        )
        decls, dag, n = _intern_decls([forged])
        try:
            with pytest.raises(CyclicDeclarations):
                _topo.order_declarations(decls, dag, n)
        finally:
            dag.free()

        # Valid 1-element partial self-loop (like Lean 4's `_unsafe_rec`) may
        # check on its own, but any safe theorem referencing it fails kernel check.
        p_loop = loop.definition(
            type=PROP, value=loop.const(), safety=SAFETY_PARTIAL, all=[loop],
        )
        safe_thm = Name.simple("bad_thm").theorem(type=PROP, value=loop.const())
        decls2, dag2, n2 = _intern_decls([safe_thm, p_loop])
        try:
            ordered, groups = _topo.order_declarations(decls2, dag2, n2)
            env = Environment()
            env.set_dag(dag2)
            for i in range(len(ordered)):
                env.register_declaration(ordered[i], group=groups[i], ordered=True)
            assert env.check_decl(env[loop]) is None
            assert env.check_decl(env[Name.simple("bad_thm")]) is not None
        finally:
            dag2.free()

    def test_duplicate_inductive_all_rejected(self):
        """Soundness H3: Inductive with duplicate all=[T, T] is rejected."""
        t = Name.simple("T")
        ind = t.inductive(type=PROP, all=[t, t], ctor_names=[])
        env = Environment.having([ind])
        err = env.check_decl(ind)
        assert err is not None
        assert "more than once" in str(err)

    def test_nonkernel_fvar_inside_ctor_expr_cannot_oob_or_poison(self, tmpdir):
        """Soundness C3 / Systems C1: 0xFF + 0x20 + fvar inside mdata must not
        write dag.nodes[-3] or poison kernel expressions with 0xFFFFFFFF."""
        w = _LgzWriter()
        b = {}
        def _cn():
            b["P"] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), "P")))
        def _ci_ok():
            # Axiom P : mdata(kv_with_fvar_inside_0x20, Prop)
            w.ctor_hdr(0, 1, 0)
            w.ctor_hdr(0, 1, 1)
            w.ctor_hdr(0, 3, 0); w.bref(b["P"]); w.i64(0)
            w.exprish(); w.u8(0x0C)  # mdata
            # Embed `0xFF 0x80 0x21 0x20 0xFF 0x80 0x08 0xD0 0x0A 0xD0` in KVMap!
            w.u8(0xFF); w.u8(0x80); w.u8(0x21); w.u8(0x20)
            w.u8(0xFF); w.u8(0x80); w.u8(0x08); w.i64(0)  # fvar 0 -> -1
            w.u8(0x0A); w.i64(0)
            # Valid inner expr: Prop
            w.u8(0x0A); w.i64(0)
            w.emit("\x00" * 8)
        _write_simple_module(w, [_cn], [_ci_ok])
        p = str(tmpdir.join("nonkernel_fvar.ltar"))
        with open(p, "wb") as f:
            f.write(_pack_ltar([{"name": "NK.olean", "kind": 1, "payload": w.build_lgz2()}]))
        res = _ltar.load_ltar_path(p)
        try:
            assert len(res.declarations) == 1
            assert res.declarations[0].materialize(res.dag).type == PROP
        finally:
            res.dag.free()

    def test_rejects_bvar_proj_overflow_empty_all_negative_mpz_and_bad_ctor(self, tmpdir):
        """Soundness H1, H2, M1, M2 & Systems C4: rejects out-of-range bvar/proj,
        empty Inductive all, negative MPZ in Name.num, and truncated Ctor Expr."""
        def _load_one(name, write_ci):
            w = _LgzWriter()
            b = {}
            def _cn():
                b["X"] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), "X")))
            _write_simple_module(w, [_cn], [lambda: write_ci(w, b)])
            p = str(tmpdir.join(name + ".ltar"))
            with open(p, "wb") as f:
                f.write(_pack_ltar([{"name": "T.olean", "kind": 1, "payload": w.build_lgz2()}]))
            return _ltar.load_ltar_path(p)

        # 1. bvar = 2^63 - 1 (signed scalar -1) -> LtarError
        def _bad_bvar(w, b):
            w.ctor_hdr(0, 1, 0); w.ctor_hdr(0, 1, 1)
            w.ctor_hdr(0, 3, 0); w.bref(b["X"]); w.i64(0)
            w.exprish(); w.u8(0x07); w.i64(-1)
            w.emit("\x00" * 8)
        with pytest.raises(LtarError):
            _load_one("bad_bvar", _bad_bvar)

        # 2. proj fidx = 1 << 32 -> LtarError (must not truncate to 0!)
        def _bad_proj(w, b):
            w.ctor_hdr(0, 1, 0); w.ctor_hdr(0, 1, 1)
            w.ctor_hdr(0, 3, 0); w.bref(b["X"]); w.i64(0)
            w.exprish(); w.u8(0x0D); w.bref(b["X"]); w.i64(1 << 32); w.u8(0x0A); w.i64(0)
            w.emit("\x00" * 8)
        with pytest.raises(LtarError):
            _load_one("bad_proj", _bad_proj)

        # 3. Empty Inductive all=[] -> LtarError
        def _empty_all(w, b):
            w.ctor_hdr(5, 1, 0); w.ctor_hdr(0, 6, 1)
            w.ctor_hdr(0, 3, 0); w.bref(b["X"]); w.i64(0); w.exprish(); w.u8(0x0A); w.i64(0)
            w.i64(0); w.i64(0); w.i64(0); w.i64(0); w.i64(0)
            w.emit("\x00" * 8)
        with pytest.raises(LtarError):
            _load_one("empty_all", _empty_all)

        # 4. Malformed shared Ctor (tag=8 letE with 0 fields) referenced as Expr -> LtarError
        def _bad_ctor(w, b):
            w.ctor_hdr(0, 1, 0); w.ctor_hdr(0, 1, 1)
            w.ctor_hdr(0, 3, 0); w.bref(b["X"]); w.i64(0)
            # Plain Ctor tag=8, num_objs=0, sc_words=1
            w.ctor_hdr(8, 0, 1); w.emit("\x00" * 8)
            w.emit("\x00" * 8)
        with pytest.raises(LtarError):
            _load_one("bad_ctor", _bad_ctor)

        # 5. Negative MPZ in Name.num -> LtarError
        w_neg = _LgzWriter()
        def _bad_num_cn():
            w_neg.exprish()
            w_neg.u8(0x01)
            w_neg.i64(0)
            w_neg.u8(0x40)
            w_neg.i64(0x80000001)  # bit 31 = negative, 1 limb
            w_neg.emit(struct.pack("<Q", 5))
        _write_simple_module(w_neg, [_bad_num_cn], [])
        p_neg = str(tmpdir.join("neg_mpz_name.ltar"))
        with open(p_neg, "wb") as f:
            f.write(_pack_ltar([{"name": "N.olean", "kind": 1, "payload": w_neg.build_lgz2()}]))
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(p_neg)

    def test_hostile_oom_recursion_dag_bomb_and_truncated_skip(self, tmpdir):
        """Systems C2, C3, M1: reject huge lengths/MPZ without OOM, reject deep
        nesting without stack overflow, memoize DAG-bomb Ctors, and catch
        truncated kind=0 entries instead of seeking past EOF."""
        # 1. Hostile huge explicit string length (1 << 40) -> LtarError (no OOM)
        w1 = _LgzWriter()
        def _huge_str():
            w1.exprish(); w1.u8(0x00); w1.i64(0); w1.u8(0xB0); w1.i64(1 << 40)
        _write_simple_module(w1, [_huge_str], [])
        p1 = str(tmpdir.join("huge_str.ltar"))
        with open(p1, "wb") as f:
            f.write(_pack_ltar([{"name": "S.olean", "kind": 1, "payload": w1.build_lgz2()}]))
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(p1)

        # 2. Hostile MPZ limb count (0x7FFFFFFF) -> LtarError (no 17 GiB alloc)
        w2 = _LgzWriter()
        def _huge_mpz():
            w2.exprish(); w2.u8(0x01); w2.i64(0); w2.u8(0x40); w2.i64(-1)
        _write_simple_module(w2, [_huge_mpz], [])
        p2 = str(tmpdir.join("huge_mpz.ltar"))
        with open(p2, "wb") as f:
            f.write(_pack_ltar([{"name": "M.olean", "kind": 1, "payload": w2.build_lgz2()}]))
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(p2)

        # 3. Deep 0xFF nesting (40000 deep) -> LtarError (no StackOverflow crash)
        w3 = _LgzWriter()
        w3.emit("\xff" * 40000 + "\xd0")
        p3 = str(tmpdir.join("deep.ltar"))
        with open(p3, "wb") as f:
            f.write(_pack_ltar([{"name": "D.olean", "kind": 1, "payload": w3.build_lgz2()}]))
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(p3)

        # 4. Exponential DAG-bomb (40 shared Ctor Expr.app(bref i, bref i)) -> O(40) via memo!
        w4 = _LgzWriter()
        b4 = {}
        def _cn4():
            b4["B"] = w4.share(lambda: (w4.exprish(), w4.name_str_e(lambda: w4.i64(0), "B")))
        def _ci4():
            w4.ctor_hdr(0, 1, 0); w4.ctor_hdr(0, 1, 1)
            w4.ctor_hdr(0, 3, 0); w4.bref(b4["B"]); w4.i64(0)
            # Build 40 shared Ctor apps inside mdata KVMap, then reference top!
            w4.exprish(); w4.u8(0x0C)
            # First shared Ctor: Sort 0 (tag=3, 1 obj)
            w4.array_hdr(41)
            prev = w4.share(lambda: (w4.ctor_hdr(3, 1, 0), w4.i64(0)))
            for _ in range(40):
                p_idx = prev
                prev = w4.share(lambda p_idx=p_idx: (
                    w4.ctor_hdr(5, 2, 0), w4.bref(p_idx), w4.bref(p_idx),
                ))
            # Reference the 40-deep shared Ctor DAG as the axiom's type!
            w4.bref(prev)
            w4.emit("\x00" * 8)
        _write_simple_module(w4, [_cn4], [_ci4])
        p4 = str(tmpdir.join("dagbomb.ltar"))
        with open(p4, "wb") as f:
            f.write(_pack_ltar([{"name": "B.olean", "kind": 1, "payload": w4.build_lgz2()}]))
        res4 = _ltar.load_ltar_path(p4)
        try:
            assert len(res4.declarations) == 1
            assert res4.num_nodes < 100  # O(40), NOT 2^40!
        finally:
            res4.dag.free()

        # 5. Truncated kind=0 entry (claims 1 MiB, file ends after 5 bytes) -> LtarError
        p5 = str(tmpdir.join("trunc_skip.ltar"))
        with open(p5, "wb") as f:
            f.write(
                "LTR3" + ("\x00" * 8)
                + "t.trace\x00\x00" + struct.pack("<Q", 0)
                + "\x00big.ir\x00\x00" + struct.pack("<Q", 1 << 20) + "short"
            )
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(p5)

        # 6. DAG_SHARED_BIT is set on reused shared plain-Ctor Exprs
        w6 = _LgzWriter()
        b6 = {}
        def _cn6():
            b6["S"] = w6.share(lambda: (w6.exprish(), w6.name_str_e(lambda: w6.i64(0), "S")))
        def _ci6():
            w6.ctor_hdr(0, 1, 0); w6.ctor_hdr(0, 1, 1)
            w6.ctor_hdr(0, 3, 0); w6.bref(b6["S"]); w6.i64(0)
            w6.exprish(); w6.u8(0x0C)
            # Share a Sort 0 plain Ctor once, then apply it to itself twice
            s0 = w6.share(lambda: (w6.ctor_hdr(3, 1, 0), w6.i64(0)))
            w6.u8(0x21); w6.bref(s0); w6.bref(s0)
            w6.emit("\x00" * 8)
        _write_simple_module(w6, [_cn6], [_ci6])
        p6 = str(tmpdir.join("shared_ctor_bit.ltar"))
        with open(p6, "wb") as f:
            f.write(_pack_ltar([{"name": "S.olean", "kind": 1, "payload": w6.build_lgz2()}]))
        res6 = _ltar.load_ltar_path(p6)
        try:
            from rpylean._objects._dag import DAG_SHARED_BIT
            root_id = res6.declarations[0].type_id
            fn_id = res6.dag.node_a(root_id)
            assert fn_id == res6.dag.node_b(root_id)
            assert (int(res6.dag.nodes[fn_id * 3]) & DAG_SHARED_BIT) != 0
        finally:
            res6.dag.free()

    def test_short_files_lgz_versions_depth_bypass_vsc_and_multilimb_mpz(self, tmpdir):
        """Round 2 fixes: <4-byte files in is_ltar_file, all LGZ! .. LGZ3
        header layouts (including b0==0 34-byte version), 0x20/0x80 ping-pong
        & flat Level.succ depth bounds, vsc validation, and multi-limb MPZ."""
        # 1. is_ltar_file on 0-, 1-, 3-byte files returns False without crashing
        for sz in (0, 1, 3):
            p = tmpdir.join("short_%d.bin" % sz)
            p.write("L" * sz)
            assert _ltar.is_ltar_file(str(p)) is False

        # 2. All LGZ header versions (LGZ!, LGZ1, LGZ2 tuple, LGZ3 b0==0 string)
        w_body = _LgzWriter()
        _write_simple_module(w_body, [], [])
        body = "".join(w_body.buf)
        headers = [
            "LGZ!" + struct.pack("<IQ", 0, 1024),
            "LGZ1" + struct.pack("<IQ", 0, 1024) + ("a" * 40),
            "LGZ2" + struct.pack("<IQ", 0, 1024) + ("b" * 40) + "\x00\x04\x1e\x00\x00",
            "LGZ3" + struct.pack("<IQ", 0, 1024) + ("c" * 40) + "\x01\x00" + ("v" * 33),
        ]
        for idx, hdr in enumerate(headers):
            p = str(tmpdir.join("lgz_ver_%d.ltar" % idx))
            with open(p, "wb") as f:
                f.write(_pack_ltar([{"name": "V.olean", "kind": 1, "payload": hdr + body}]))
            res = _ltar.load_ltar_path(p)
            try:
                assert len(res.declarations) == 0
            finally:
                res.dag.free()

        # 3. 0x20/0x80 ping-pong depth bomb (> _MAX_LGZ_DEPTH) -> LtarError
        w_pp = _LgzWriter()
        def _cn_pp():
            w_pp.exprish(); w_pp.name_str_e(lambda: w_pp.i64(0), "P")
        def _ci_pp():
            w_pp.ctor_hdr(0, 1, 0); w_pp.ctor_hdr(0, 1, 1)
            w_pp.ctor_hdr(0, 3, 0)
            w_pp.exprish(); w_pp.name_str_e(lambda: w_pp.i64(0), "P")
            w_pp.i64(0)
            w_pp.emit("\x80\x20" * 20000 + "\x80\x0a\xd0")
            w_pp.emit("\x00" * 8)
        _write_simple_module(w_pp, [_cn_pp], [_ci_pp])
        p_pp = str(tmpdir.join("pingpong.ltar"))
        with open(p_pp, "wb") as f:
            f.write(_pack_ltar([{"name": "P.olean", "kind": 1, "payload": w_pp.build_lgz2()}]))
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(p_pp)

        # 4. Flat stream of 4500 chained Level.succ Ctor objs -> LtarError
        w_lv = _LgzWriter()
        def _cn_lv():
            w_lv.exprish(); w_lv.name_str_e(lambda: w_lv.i64(0), "L")
        def _ci_lv():
            w_lv.ctor_hdr(0, 1, 0); w_lv.ctor_hdr(0, 1, 1)
            w_lv.ctor_hdr(0, 3, 0)
            w_lv.exprish(); w_lv.name_str_e(lambda: w_lv.i64(0), "L")
            w_lv.i64(0)
            w_lv.exprish(); w_lv.u8(0x0C)
            chain = 4500
            w_lv.array_hdr(chain + 1)
            prev = w_lv.share(lambda: w_lv.i64(0))
            for _ in range(chain):
                p_idx = prev
                prev = w_lv.share(lambda p_idx=p_idx: (
                    w_lv.ctor_hdr(1, 1, 0), w_lv.bref(p_idx),
                ))
            w_lv.u8(0x0A); w_lv.bref(prev)
            w_lv.emit("\x00" * 8)
        _write_simple_module(w_lv, [_cn_lv], [_ci_lv])
        p_lv = str(tmpdir.join("flat_level_chain.ltar"))
        with open(p_lv, "wb") as f:
            f.write(_pack_ltar([{"name": "L.olean", "kind": 1, "payload": w_lv.build_lgz2()}]))
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(p_lv)

        # 5. Malformed AxiomVal with vsc == 0 and TheoremVal with vsc == 1 -> LtarError
        w_vsc0 = _LgzWriter()
        def _cn_a():
            w_vsc0.exprish(); w_vsc0.name_str_e(lambda: w_vsc0.i64(0), "A")
        def _ci_a():
            w_vsc0.ctor_hdr(0, 1, 0); w_vsc0.ctor_hdr(0, 1, 0)  # vsc == 0 invalid!
            w_vsc0.ctor_hdr(0, 3, 0)
            w_vsc0.exprish(); w_vsc0.name_str_e(lambda: w_vsc0.i64(0), "A")
            w_vsc0.i64(0); w_vsc0.exprish(); w_vsc0.u8(0x0A); w_vsc0.i64(0)
        _write_simple_module(w_vsc0, [_cn_a], [_ci_a])
        p_vsc0 = str(tmpdir.join("axiom_vsc0.ltar"))
        with open(p_vsc0, "wb") as f:
            f.write(_pack_ltar([{"name": "A.olean", "kind": 1, "payload": w_vsc0.build_lgz2()}]))
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(p_vsc0)

        w_vsc1 = _LgzWriter()
        def _cn_t():
            w_vsc1.exprish(); w_vsc1.name_str_e(lambda: w_vsc1.i64(0), "T")
        def _ci_t():
            w_vsc1.ctor_hdr(2, 1, 0); w_vsc1.ctor_hdr(0, 3, 1)  # TheoremVal vsc==1 invalid!
            w_vsc1.ctor_hdr(0, 3, 0)
            w_vsc1.exprish(); w_vsc1.name_str_e(lambda: w_vsc1.i64(0), "T")
            w_vsc1.i64(0); w_vsc1.exprish(); w_vsc1.u8(0x0A); w_vsc1.i64(0)
            w_vsc1.exprish(); w_vsc1.u8(0x0A); w_vsc1.i64(0)
            w_vsc1.i64(0); w_vsc1.emit("\x00" * 8)
        _write_simple_module(w_vsc1, [_cn_t], [_ci_t])
        p_vsc1 = str(tmpdir.join("thm_vsc1.ltar"))
        with open(p_vsc1, "wb") as f:
            f.write(_pack_ltar([{"name": "T.olean", "kind": 1, "payload": w_vsc1.build_lgz2()}]))
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(p_vsc1)

        # 6. Multi-limb MPZ (10 limbs = 640-bit int) decoded exactly via divide-and-conquer
        limbs = [0x0123456789ABCDEF + i * 0x1111111111111111 for i in range(10)]
        expected = 0
        for i in range(len(limbs) - 1, -1, -1):
            expected = (expected << 64) | (limbs[i] & 0xFFFFFFFFFFFFFFFF)
        w_mpz = _LgzWriter()
        def _cn_mpz():
            w_mpz.exprish(); w_mpz.name_str_e(lambda: w_mpz.i64(0), "Big")
        def _ci_mpz():
            w_mpz.ctor_hdr(0, 1, 0); w_mpz.ctor_hdr(0, 1, 1)
            w_mpz.ctor_hdr(0, 3, 0)
            w_mpz.exprish(); w_mpz.name_str_e(lambda: w_mpz.i64(0), "Big")
            w_mpz.i64(0)
            w_mpz.exprish(); w_mpz.u8(0x0B)  # Expr.lit
            w_mpz.ctor_hdr(0, 1, 0)          # Literal.natVal
            w_mpz.u8(0x40); w_mpz.i64(len(limbs))
            for lm in limbs:
                w_mpz.emit(struct.pack("<Q", lm & 0xFFFFFFFFFFFFFFFF))
            w_mpz.emit("\x00" * 8)
        _write_simple_module(w_mpz, [_cn_mpz], [_ci_mpz])
        p_mpz = str(tmpdir.join("big_mpz.ltar"))
        with open(p_mpz, "wb") as f:
            f.write(_pack_ltar([{"name": "M.olean", "kind": 1, "payload": w_mpz.build_lgz2()}]))
        res_mpz = _ltar.load_ltar_path(p_mpz)
        try:
            lit_expr = res_mpz.dag.materialize(res_mpz.declarations[0].type_id)
            assert lit_expr.val.str() == str(expected)
        finally:
            res_mpz.dag.free()

        # 7. Multi-part ModuleData.constants backref to earlier part succeeds,
        #    while backref to non-empty skipped imports Array raises LtarError
        w_ok = _LgzWriter()
        b_ok = {}
        def _part0_ok():
            w_ok.ctor_hdr(0, 6, 1)
            w_ok.array_hdr(0)  # imports
            w_ok.array_hdr(1); b_ok["K"] = w_ok.share(lambda: (w_ok.exprish(), w_ok.name_str_e(lambda: w_ok.i64(0), "K")))
            b_ok["cs"] = w_ok.share(lambda: (
                w_ok.array_hdr(1),
                w_ok.ctor_hdr(0, 1, 0), w_ok.ctor_hdr(0, 1, 1),
                w_ok.ctor_hdr(0, 3, 0), w_ok.bref(b_ok["K"]), w_ok.i64(0),
                w_ok.exprish(), w_ok.u8(0x0A), w_ok.i64(0),
                w_ok.emit("\x00" * 8),
            ))
            w_ok.array_hdr(0); w_ok.array_hdr(0); w_ok.i64(0); w_ok.emit("\x00" * 8)
        def _part1_ok():
            w_ok.ctor_hdr(0, 6, 1)
            w_ok.array_hdr(0)  # imports
            w_ok.array_hdr(0)  # constNames
            w_ok.bref(b_ok["cs"])  # shared ModuleData.constants from part 0
            w_ok.array_hdr(0); w_ok.array_hdr(0); w_ok.i64(0); w_ok.emit("\x00" * 8)
        _part0_ok()
        _part1_ok()
        _write_simple_module(w_ok, [], [])
        p_ok = str(tmpdir.join("shared_constants_ok.ltar"))
        with open(p_ok, "wb") as f:
            f.write(_pack_ltar([{
                "name": "M.olean", "kind": 5,
                "extra_names": ["M.olean.server", "M.olean.private"],
                "payload": w_ok.build_lgz3(),
            }]))
        res_ok = _ltar.load_ltar_path(p_ok)
        try:
            assert len(res_ok.declarations) == 1
        finally:
            res_ok.dag.free()

        w_bad = _LgzWriter()
        w_bad.ctor_hdr(0, 6, 1)
        imp_bref = w_bad.share(lambda: (w_bad.array_hdr(1), w_bad.i64(0)))
        w_bad.array_hdr(0)
        w_bad.bref(imp_bref)  # forged non-empty skipped Array as constants!
        w_bad.array_hdr(0); w_bad.array_hdr(0); w_bad.i64(0); w_bad.emit("\x00" * 8)
        p_bad = str(tmpdir.join("shared_constants_bad.ltar"))
        with open(p_bad, "wb") as f:
            f.write(_pack_ltar([{"name": "B.olean", "kind": 1, "payload": w_bad.build_lgz2()}]))
        with pytest.raises(LtarError):
            _ltar.load_ltar_path(p_bad)

    def test_topo_unshared_fast_path_stack_growth_and_cycles(self):
        from rpylean._objects._dag import DAG_FORALL, DAG_LAM, DAG_SHARED_BIT, FlatDAG
        from rpylean.objects import LitNat

        a = Name.simple("A")
        b = Name.simple("B")
        c = Name.simple("C")
        s = Name.simple("S")
        nat = Name.simple("Nat")

        def _mk_ax(nm, tid):
            d = nm.axiom(PROP)
            d.type_id = tid
            return d

        def _mk_thm(nm, tid, vid):
            d = nm.theorem(PROP, PROP)
            d.type_id = tid
            d.kind.value_id = vid
            return d

        # 1. Deep unshared App chain (> _TopoStack initial cap 16384 via
        #    right-child pushes) + Let/Proj/Lam/ForAll/Lit/Const dependencies.
        depth = 17000
        dag = FlatDAG(depth * 2 + 64, [Name.ANONYMOUS, a, b, c, s, nat], [LEVEL_ZERO])
        try:
            dag.set_sort(1, 0, False, 0)
            dag.set_bvar(2, 0, 0)
            dag.set_const0(3, 1, 0)  # A (unshared)
            dag.set_const0(4, 2, 0)  # B (unshared)
            dag.set_const0(5, 3, 0)  # C (unshared)
            dag.set_lit(6, LitNat.int(1), 0)  # LitNat -> depends on Nat
            dag.set_proj(7, 4, 0, 6, 0)  # Proj(S, 0, 1) -> depends on S and Nat
            dag.set_let(8, 0, 1, 3, 7, 0)  # let _ : Prop := A in Proj(S, 0, 1)
            dag.set_binder(9, DAG_LAM, 0, 0, 1, 8, 0)
            dag.set_binder(10, DAG_FORALL, 0, 0, 1, 9, 0)
            cur = 10
            nid = 11
            for _ in range(depth):
                dag.set_app(nid, cur, 5, 0)  # b = C (inline unshared Const)
                cur = nid
                nid += 1
            cur2 = cur
            for _ in range(depth):
                dag.set_app(nid, cur2, 9, 0)  # b = 9 (unshared Lam) -> forces stack grow!
                cur2 = nid
                nid += 1
            root_id = cur2

            d_nat = _mk_ax(nat, 1)
            d_s = _mk_ax(s, 1)
            d_a = _mk_ax(a, 1)
            d_c = _mk_ax(c, 1)
            d_b = _mk_thm(b, 1, root_id)
            ordered, _ = _topo.order_declarations(
                [d_b, d_c, d_a, d_s, d_nat], dag, nid,
            )
            names = [d.name for d in ordered]
            b_pos = names.index(b)
            assert names.index(a) < b_pos
            assert names.index(c) < b_pos
            assert names.index(s) < b_pos
            assert names.index(nat) < b_pos
            assert b_pos == len(names) - 1
        finally:
            dag.free()

        # 2. Cycle through unshared `b`-child `DAG_CONST` in `DAG_APP` and
        #    through unshared `DAG_PROJ` must still raise `CyclicDeclarations`.
        dag2 = FlatDAG(16, [Name.ANONYMOUS, a, b], [LEVEL_ZERO])
        try:
            dag2.set_sort(1, 0, False, 0)
            dag2.set_const0(2, 1, 0)  # A (unshared)
            dag2.set_const0(3, 2, 0)  # B (unshared)
            dag2.set_app(4, 1, 3, 0)  # App(Prop, B) -> unshared b-child Const cycle!
            dag2.set_proj(5, 1, 0, 1, 0)  # Proj(A, 0, Prop) -> unshared Proj cycle!
            da = _mk_thm(a, 1, 4)
            db = _mk_thm(b, 1, 5)
            with pytest.raises(CyclicDeclarations):
                _topo.order_declarations([da, db], dag2, 6)
        finally:
            dag2.free()

        # 3. Even if a node referenced by two decls lacks `DAG_SHARED_BIT`,
        #    cycle detection still catches A -> B -> A soundly!
        dag3 = FlatDAG(16, [Name.ANONYMOUS, a, b], [LEVEL_ZERO])
        try:
            dag3.set_sort(1, 0, False, 0)
            dag3.set_const0(2, 1, 0)  # A (sbit=0)
            dag3.set_const0(3, 2, 0)  # B (sbit=0)
            dag3.set_app(4, 2, 3, 0)  # shared by both decls with sbit=0!
            da = _mk_thm(a, 1, 4)
            db = _mk_thm(b, 1, 4)
            with pytest.raises(CyclicDeclarations):
                _topo.order_declarations([da, db], dag3, 5)
            # And with `DAG_SHARED_BIT` set properly, same cycle is caught too.
            dag3.set_app(4, 2, 3, DAG_SHARED_BIT)
            with pytest.raises(CyclicDeclarations):
                _topo.order_declarations([da, db], dag3, 5)
        finally:
            dag3.free()

    def test_lgz_emit_const_interns_arities_0_to_3_and_preserves_distinct_levels(self, tmpdir):
        w = _LgzWriter()
        b = {}

        def _cn_f():
            b["F"] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), "F")))

        def _cn_g():
            b["G"] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), "G")))

        def _cn_u():
            b["u"] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), "u")))

        def _cn_v():
            b["v"] = w.share(lambda: (w.exprish(), w.name_str_e(lambda: w.i64(0), "v")))

        def _lvl0():
            w.exprish(); w.i64(0)

        def _lvl_param(nm_key):
            w.exprish(); w.u8(0x05); w.bref(b[nm_key])  # Level.param

        def _lvl_list(fns):
            for fn in fns:
                w.ctor_hdr(1, 2, 0)  # List.cons
                fn()
            w.i64(0)  # List.nil

        def _const_app0(nm_key, lvl_fns):
            # _EOP_CONST_APP_BASE (0x40) | 0 = 0-arg Const in exprish
            w.u8(0x40)
            w.bref(b[nm_key])
            _lvl_list(lvl_fns)

        def _ci_f():
            # Axiom F.{u, v} : Prop
            w.ctor_hdr(0, 1, 0)
            w.ctor_hdr(0, 1, 1)
            w.ctor_hdr(0, 3, 0); w.bref(b["F"])
            w.ctor_hdr(1, 2, 0); w.bref(b["u"])
            w.ctor_hdr(1, 2, 0); w.bref(b["v"])
            w.i64(0)
            w.exprish(); w.u8(0x0A); w.i64(0)
            w.emit("\x00" * 8)

        def _ci_g():
            # Axiom G.{u, v} :
            #   App(F.[], F.[]) applied to duplicate arity 1, 2, 3, 4 consts
            #   AND distinct level list F.[v] vs F.[u].
            w.ctor_hdr(0, 1, 0)
            w.ctor_hdr(0, 1, 1)
            w.ctor_hdr(0, 3, 0); w.bref(b["G"])
            w.ctor_hdr(1, 2, 0); w.bref(b["u"])
            w.ctor_hdr(1, 2, 0); w.bref(b["v"])
            w.i64(0)
            w.exprish()
            # 12-arg app: F.[] applied to 12 args
            # 0: F.[] (dup of head!)
            # 1: F.[u], 2: F.[u] (dup arity 1)
            # 3: F.[v] (distinct arity 1)
            # 4: F.[u, v], 5: F.[u, v] (dup arity 2)
            # 6: F.[v, u] (reversed arity 2 -> distinct!)
            # 7: F.[0] (LEVEL_ZERO arity 1 -> k2 == 0 in PairMap)
            # 8: F.[u, v, 0], 9: F.[u, v, 0] (dup arity 3)
            # 10: F.[u, v, 0, 0], 11: F.[u, v, 0, 0] (arity 4 fallback)
            w.u8(0x40 | 12)  # _EOP_CONST_APP with n=12
            w.bref(b["F"]); _lvl_list([])
            _const_app0("F", [])
            _const_app0("F", [lambda: _lvl_param("u")])
            _const_app0("F", [lambda: _lvl_param("u")])
            _const_app0("F", [lambda: _lvl_param("v")])
            _const_app0("F", [lambda: _lvl_param("u"), lambda: _lvl_param("v")])
            _const_app0("F", [lambda: _lvl_param("u"), lambda: _lvl_param("v")])
            _const_app0("F", [lambda: _lvl_param("v"), lambda: _lvl_param("u")])
            _const_app0("F", [_lvl0])
            _const_app0("F", [lambda: _lvl_param("u"), lambda: _lvl_param("v"), _lvl0])
            _const_app0("F", [lambda: _lvl_param("u"), lambda: _lvl_param("v"), _lvl0])
            _const_app0("F", [lambda: _lvl_param("u"), lambda: _lvl_param("v"), _lvl0, _lvl0])
            _const_app0("F", [lambda: _lvl_param("u"), lambda: _lvl_param("v"), _lvl0, _lvl0])
            w.emit("\x00" * 8)

        _write_simple_module(w, [_cn_f, _cn_g, _cn_u, _cn_v], [_ci_f, _ci_g])
        p = str(tmpdir.join("const_intern.ltar"))
        with open(p, "wb") as f:
            f.write(_pack_ltar([{"name": "CI.olean", "kind": 1, "payload": w.build_lgz2()}]))
        res = _ltar.load_ltar_path(p)
        try:
            dag = res.dag
            g_decl = [d for d in res.declarations if d.name == Name.simple("G")][0]
            # Unwind the 12-arg App spine to inspect the raw `FlatDAG` node IDs!
            args = []
            cur = g_decl.type_id
            for _ in range(12):
                args.append(dag.node_b(cur))
                cur = dag.node_a(cur)
            args.reverse()
            head_id = cur
            # Arity 0: head and arg 0 share exact same `nid` with `DAG_SHARED_BIT`!
            assert args[0] == head_id
            assert dag.is_shared(head_id)
            # Arity 1: arg 1 == arg 2 (shared), distinct from arg 3 & arg 7 (LEVEL_ZERO)!
            assert args[1] == args[2]
            assert dag.is_shared(args[1])
            assert args[3] != args[1]
            assert not dag.is_shared(args[3])
            assert args[7] != args[1] and args[7] != args[3]
            # Arity 2: arg 4 == arg 5 (shared), reversed arg 6 distinct!
            assert args[4] == args[5]
            assert dag.is_shared(args[4])
            assert args[6] != args[4]
            assert not dag.is_shared(args[6])
            # Arity 3: arg 8 == arg 9 (shared)!
            assert args[8] == args[9]
            assert dag.is_shared(args[8])
            # Arity 4: both materialize identically with all 4 levels intact.
            assert dag.materialize(args[10]) == dag.materialize(args[11])
            assert len(dag.materialize(args[10]).levels) == 4
        finally:
            dag.free()

    def test_lgz_byte_array_literal_and_shared_438_bignat(self, tmpdir):
        """Decode Lean 4.38 `Literal.byteArrayVal`, `_OP_BYTE_ARRAY`-encoded
        big `Nat` literals, and shared `_BK_BYTES` `Nat` backrefs via both
        `_nat_bigint_from_kv` and `_nat_int_from_kv`."""
        from rpylean.objects import LitByteArray, LitNat, Proj

        w = _LgzWriter()

        def _bytes_op(raw):
            w.u8(0x20)  # _OP_BYTE_ARRAY
            w.i64(len(raw))
            w.emit(raw)

        def _cn():
            w.exprish()
            w.name_str_e(lambda: w.i64(0), "B")

        def _ci():
            # TheoremVal: type = Prop; value = App (App (LitByteArray "\x00\xab") (LitNat 2^64)) (Proj B 42 (BVar 0))
            w.ctor_hdr(2, 1, 0)  # thmInfo
            w.ctor_hdr(0, 3, 0)  # TheoremVal
            w.ctor_hdr(0, 3, 0)  # ConstantVal
            _cn()
            w.i64(0)  # levelParams = []
            w.exprish(); w.u8(0x0A); w.i64(0)  # Prop
            # value: App(App(lit_ba, lit_big), proj_shared_nat)
            w.exprish()
            w.u8(0x22)  # _EOP_APP arity 2 (fn + arg0 + arg1)
            # fn = Lit(byteArrayVal "\x00\xab")
            w.u8(0x0B)  # _EOP_LIT
            w.ctor_hdr(2, 1, 0)  # LIT_TAG_BYTE_ARRAY
            _bytes_op("\x00\xab")
            # arg0 = Lit(natVal (shared 2^64 via _OP_BYTE_ARRAY))
            w.u8(0x0B)  # _EOP_LIT
            w.ctor_hdr(0, 1, 0)  # LIT_TAG_NAT
            w.share(lambda: _bytes_op("\x00" * 8 + "\x01"))
            # arg1 = Proj B (shared 42 via _OP_BYTE_ARRAY -> _nat_int_from_kv) (BVar 0)
            w.u8(0x0D)  # _EOP_PROJ
            w.name_str_e(lambda: w.i64(0), "B")
            w.share(lambda: _bytes_op("\x2a"))
            w.u8(0x07); w.i64(0)  # BVar 0
            w.i64(0)  # all = []

        _write_simple_module(w, [_cn], [_ci])
        p = str(tmpdir.join("v438_bytes_nat.ltar"))
        with open(p, "wb") as f:
            f.write(_pack_ltar([{"name": "B.olean", "kind": 1, "payload": w.build_lgz2()}]))
        res = _ltar.load_ltar_path(p)
        try:
            decl = res.declarations[0]
            val = res.dag.materialize(decl.kind.value_id)
            assert val.fn.fn == LitByteArray("\x00\xab")
            assert val.fn.arg == LitNat.long(1 << 64)
            assert isinstance(val.arg, Proj)
            assert val.arg.field_index == 42
        finally:
            res.dag.free()
