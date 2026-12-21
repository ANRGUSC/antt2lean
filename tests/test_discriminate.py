"""The restricted coe rule for constructor discrimination, with both polarities."""

import shutil
import unittest

from antt2lean.check import Candidate, screen
from antt2lean.export import Term
from antt2lean.translate import Renderer, Unsupported


def make_line(family, parameters, binds, reverse=False, dim=0):
    yes, no = Term(16, "Prim.Unit", levels=((0, ()),)), Term(13, "Prim.⊥")
    if reverse:
        yes, no = no, yes
    for _ in range(binds):
        no = Term(7, args=(no,))
    motive = Term(7, args=(Term(5, (0, ())),))
    path = Term(37, args=(Term(1, 1), Term(1, dim)))
    line = Term(14, family)
    for arg in (*parameters, motive, yes, no, path):
        line = Term(8, args=(line, arg))
    return Term(31, args=(line,))


def transport(line, source=Term(10, ())):
    return Term(42, args=(Term(21), Term(22), line, source))


class Discrimination(unittest.TestCase):
    def test_other_coercions_stay_unsupported(self):
        ordinary = make_line("std.Bool.Bool", (), 0)
        for coe in (
            transport(ordinary, Term(1, 0)),
            transport(make_line("std.Bool.Bool", (), 0, dim=1)),
            transport(make_line("user.Bool", (), 0)),
            transport(make_line("std.Option.Option", (Term(1, 2),), 0)),
            transport(Term(31, args=(Term(37, args=(Term(1, 1), Term(1, 0))),))),
        ):
            with self.assertRaises(Unsupported):
                Renderer().term(coe, ("A", "p"))

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_transport_uses_original_path_and_discriminator(self):
        rows = []
        for i, (family, n, lhs, rhs) in enumerate([
            ("std.Bool.Bool", 0, "false", "true"),
            ("Prim.Native.Nat.ℕ", 2, "0", "(Nat.succ x)"),
            ("std.Option.Option", 1, "none", "some x"),
            ("std.List.Defs.List", 3, "[]", "[x]"),
        ]):
            params = (Term(13, "Prim.Native.Nat.ℕ"),) if i > 1 else ()
            for reverse in (False, True):
                a, b = (rhs, lhs) if reverse else (lhs, rhs)
                counter = transport(make_line(family, params, n, reverse))
                r = Renderer()
                proof = r.term(counter, ("x", "p"))
                self.assertIn("core:constructor-discrimination", r.interpretations)
                for case, source, target in [("good", a, b), ("bad", b, a)]:
                    name = f"{case}{i}{int(reverse)}"
                    rows.append(Candidate(name,
                        f"theorem {name} (x : Nat) (p : {source} = {target}) : False := {proof}",
                        case))
        _, audits, failed = screen(rows)
        self.assertEqual(set(failed), {r.name for r in rows if r.kind == "bad"}, failed)
        self.assertTrue(all(axioms == [] for axioms in audits.values()))
