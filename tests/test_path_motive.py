"""Sort-zero replay is explicit, limited to paths and never a reproof."""
import os
from pathlib import Path
import shutil
import unittest

from antt2lean.cli import dependency_order, original_failures
from antt2lean.export import Term
from antt2lean.source import module
from antt2lean.translate import Renderer, Unsupported, ident, negative_path, translate

ROOT = Path(os.environ["ANTT_ROOT"]) if os.environ.get("ANTT_ROOT") else None
NAT = "std.Nat.ℕ"
ADD = "std.Nat.◌+◌"
ZERO_ADD = "std.Nat.zero-add"
PATH = "std.Path.◌≡◌"
MARKER = "core:prop-valued-path-motive"


def apply(head, *args):
    for arg in args:
        head = Term(8, args=(head, arg))
    return head


class PathMotive(unittest.TestCase):
    def test_indexed_family_parameters_and_motive_universe(self):
        original = {"Prim.Id", PATH}
        r = Renderer(known=original, original_names=original)
        r.local_eliminators.add("Prim.Id")
        r.direct_recursors.add("Prim.Id")
        r.recursor_parameters["Prim.Id"] = 2
        head = Term(14, "Prim.Id", levels=((1, ()), (2, ())))
        a, x = Term(1, 1), Term(1, 0)
        path = apply(Term(2, PATH), Term(1, 3), Term(1, 2), Term(1, 1))
        motive = Term(7, args=(Term(7, args=(path,)),))
        ctx = ("A", "x")
        for args in ((a, x), (motive, a, x)):
            self.assertIn("_elim.{1, 2}", r.term(apply(head, *args), ctx))
        self.assertEqual(r.interpretations, set())
        self.assertIn(".rec.{0, 1} A x", r.term(apply(head, a, x, motive), ctx))
        self.assertEqual(r.interpretations, {MARKER})

    def test_lifted_empty_retains_witness(self):
        original = {"Prim.absurd", NAT, PATH}
        zero = Term(15, (NAT, "std.Nat.zero"))
        target = apply(Term(2, PATH), Term(13, NAT), zero, zero)

        def render(ty, level=0):
            r = Renderer(known=original, original_names=original)
            head = Term(2, "Prim.absurd", levels=((level, ()),))
            term = apply(head, ty, Term(1, 0))
            return r.term(term, ("witness",)), r.interpretations

        code, mappings = render(target)
        self.assertIn(f"(PLift.down ({ident('Prim.absurd')}.{{0}} (PLift ", code)
        self.assertTrue(code.endswith(" witness))"))
        self.assertEqual(mappings, {"core:lifted-empty-path"})
        self.assertFalse(render(Term(13, NAT))[1])
        self.assertFalse(render(target, level=1)[1])

    def test_sort_zero_requires_compatible_local_recursor_and_path(self):
        def render(direct, prop):
            r = Renderer(known={NAT, PATH}, original_names={NAT, PATH})
            r.local_eliminators.add(NAT)
            if direct:
                r.direct_recursors.add(NAT)
            n = Term(13, NAT)
            x = Term(1, 0)
            ty = Term(2, PATH)
            for a in (n, x, x):
                ty = Term(8, args=(ty, a))
            motive = Term(7, args=(ty if prop else n,))
            elim = Term(14, NAT, levels=((0, ()),))
            return r.term(Term(8, args=(elim, motive))), r.interpretations

        for direct, prop in ((False, True), (True, False), (False, False)):
            code, mappings = render(direct, prop)
            self.assertIn(ident(NAT) + "_elim.{0}", code)
            self.assertNotIn(MARKER, mappings)
        code, mappings = render(True, True)
        self.assertIn(ident(NAT) + ".rec.{0}", code)
        self.assertEqual(mappings, {MARKER})

    def test_only_supported_squares_and_families(self):
        var = lambda i: Term(1, i)
        tube = lambda t: Term(31, args=(t,))
        point = lambda i: Term(37, args=(var(i), var(0)))
        face = lambda end: Term(24, args=(var(0), Term(end)))
        square = (Term(21), Term(22), var(4), var(3),
                  face(21), tube(point(2)), face(22), tube(var(4)))
        def reverse(parts):
            return Renderer().term(Term(36, args=(Term(43, args=parts),)), ("A", "a", "b", "p"))
        self.assertIn("Eq.symm p", reverse(square))
        for i, bad in ((2, var(0)), (4, face(22)), (5, tube(point(1))), (7, tube(var(3)))):
            with self.assertRaises(Unsupported):
                reverse(square[:i] + (bad,) + square[i + 1:])

        def subst(family, witness):
            line = tube(Term(8, args=(family, witness)))
            coe = Term(42, args=(Term(21), Term(22), line, var(0)))
            return Renderer().term(coe, ("P", "p", "u"))
        self.assertEqual(subst(var(3), point(2)), "(anttTransport p P u)")
        for family, witness in ((var(0), point(2)), (var(3), point(0)),
                                (var(3), Term(37, args=(var(2), var(1))))):
            with self.assertRaises(Unsupported):
                subst(family, witness)

    @unittest.skipUnless(
        ROOT and shutil.which("lean") and all(
            (ROOT / "target/release" / t).is_file() for t in ("antt", "antt-core", "antt-export")
        ), "requires upstream tools and Lean",
    )
    def test_checked_original_nat_addition(self):
        e = module("""from std.Nat use ℕ, ◌≤◌, zero-add, sub-le

abbrev pub relation : ℕ → ℕ → Type 0
relation n result = result ≤ n
""", ROOT, both=True, extensions=())
        arithmetic = dependency_order(e, ["sample.relation", "std.Nat.sub-le"])
        names = dependency_order(e, ["sample.relation", "std.Nat.sub-le", "std.Nat.add_comm",
                                     "std.Path.subst", "std.Path.subst⁻¹",
                                     "std.Nat.suc-ne-zero", "std.Nat.le_of_eq"])
        self.assertFalse(any(e.assumptions[n] for n in names))
        src, rows = translate(e, names, reprove=False, original_names=names)
        by_name = {row["name"]: row for row in rows}
        self.assertEqual(len(arithmetic), 18)
        self.assertFalse(original_failures([by_name[n] for n in arithmetic]))
        for row in rows:
            self.assertIn(row["status"], {"inductive", "definition", "structure"}, row)
            self.assertEqual(row["axioms"], [])
        self.assertNotIn("set_level_interpretations", by_name[ADD])
        self.assertEqual(by_name[ZERO_ADD]["set_level_interpretations"], [MARKER])
        for name, label in (("std.Path.◌∙◌", "core:path-composition"),
                            ("std.Path.sym", "core:path-reversal"),
                            ("std.Path.subst", "core:path-substitution"),
                            ("std.Path.subst⁻¹", "core:path-substitution")):
            self.assertEqual(by_name[name]["set_level_interpretations"], [label])
        negative = e.items["std.Logic.◌≢◌"]
        self.assertEqual(by_name[negative.name]["set_level_interpretations"],
                         ["core:negative-path-type-zero"])
        self.assertIn(negative.name, original_failures(rows))
        with self.assertRaisesRegex(Unsupported, "negation body"):
            negative_path(negative.signature(), negative.body(), Term(1, 0))
        self.assertIn(ZERO_ADD, original_failures(rows))
        self.assertIn(ident(NAT) + ".rec.{0}", src)
