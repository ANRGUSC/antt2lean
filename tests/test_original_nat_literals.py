from pathlib import Path
import shutil
import unittest
from unittest.mock import patch

from antt2lean.check import Candidate, screen
from antt2lean.cli import dependency_order, original_failures
from antt2lean.export import Export, Term
from antt2lean.translate import NATIVE_NAT, Renderer, Unsupported, _candidates, ident, translate
from bench.std_nat_original import audited


def literal(payload):
    return Term(52, ("nat", payload))


def renderer():
    r = Renderer([NATIVE_NAT], original_names=[NATIVE_NAT])
    r.native_nat_dependency = True
    return r


class LiteralTest(unittest.TestCase):
    def test_payload(self):
        for payload, number in [(b"", 0), (b"\1", 1), (b"d", 100), (b"\1\2", 513),
                                ((999999999999).to_bytes(5, "little"), 999999999999)]:
            index = f"({number} : Nat)"
            self.assertEqual(Renderer().term(literal(payload)), index)
            term = renderer().term(literal(payload))
            self.assertIn("Nat.rec", term)
            self.assertIn(index, term)
            self.assertLess(len(term), 500)
        for payload in (b"\1\0", b"\1" * 257):
            with self.assertRaises(Unsupported):
                renderer().term(literal(payload))

    def test_unavailable(self):
        for known in ([], [NATIVE_NAT]):
            with self.assertRaises(Unsupported):
                Renderer(known, original_names=[NATIVE_NAT]).term(literal(b""))


@unittest.skipUnless(Path("native.bin").exists(), "requires native export")
class OriginalTest(unittest.TestCase):
    targets = ["native.Rat.Frac.Frac", "native.OmegaExamples.Earlier", "native.Examples.Boxed"]

    @classmethod
    def setUpClass(cls):
        cls.export = Export.read(Path("native.bin"))
        cls.names = dependency_order(cls.export, cls.targets)

    def test_declarations(self):
        candidates, _, _ = _candidates(self.export, self.names, False, self.names)
        code = {c.name: c.code for c in candidates}
        for name, value in zip(self.targets, (0, 100, 999999999999)):
            self.assertIn("Nat.rec", code[ident(name)])
            self.assertIn(f"({value} : Nat)", code[ident(name)])
        with patch("antt2lean.translate.NATIVE_NAT_DIGEST", "wrong"):
            _, rows, _ = _candidates(self.export, self.names, False, self.names)
            for row in rows:
                if row["name"] in self.targets:
                    self.assertEqual(row["status"], "unsupported")

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_checked_closure(self):
        _, rows = translate(self.export, self.names, reprove=False, original_names=self.names)
        self.assertEqual([r["name"] for r in rows], list(self.names))
        self.assertFalse(original_failures(rows))
        for row in rows:
            self.assertTrue(audited(row, {"native.Examples.Boxed": ["native.Examples.box"]}), row)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_reduction(self):
        cs, _, _ = _candidates(self.export, [NATIVE_NAT], False, [NATIVE_NAT])
        nat = ident(NATIVE_NAT)
        zero = nat + "." + ident("Prim.Native.Nat.zero")
        suc = nat + "." + ident("Prim.Native.Nat.suc")
        for name, payload, expected in [("litZero", b"", zero), ("litOne", b"\1", suc + " " + zero)]:
            term = renderer().term(literal(payload))
            cs.append(Candidate(name, f"theorem {name} : {term} = {expected} := rfl", "proof_term"))
        _, deps, failures = screen(cs, "lean", 180)
        self.assertFalse(failures)
        for name in ("litZero", "litOne"):
            self.assertEqual(deps["Antt." + name], [])
