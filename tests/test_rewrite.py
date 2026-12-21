"""Transport must preserve the source witness, direction and motive."""

import shutil
import unittest

from antt2lean.check import Candidate, screen
from antt2lean.export import Term
from antt2lean.translate import Renderer, Unsupported

nat = Term(13, "Prim.Native.Nat.ℕ")


def apply(f, *args):
    for x in args:
        f = Term(8, args=(f, x))
    return f


def rewrite(start, stop, primitive, *, family=nat, goal=None, dimension=0):
    witness = Term(37, args=(Term(1, 2), Term(1, dimension)))
    body = goal or apply(Term(2, "std.Path.◌≡◌"), nat, Term(1, 0), Term(52, ("nat", b"")))
    line = Term(3, args=(family, witness, body))
    args = (Term(start), Term(stop), Term(32 if primitive else 31, args=(line,)), Term(1, 0))
    if primitive:
        return apply(Term(2, "Prim.coerced"), *args)
    return Term(42, args=args)


class Rewriting(unittest.TestCase):
    def test_references_checked_coercion_and_preserves_direction(self):
        for start, stop in ((21, 22), (22, 21)):
            r = Renderer(known={"Prim.coerced"})
            line = r.term(rewrite(start, stop, True), ("p", "h"))
            self.assertIn("dPrim_2e_coerced (congrArg", line)
            self.assertEqual("Eq.symm" in line, start == 22)
            self.assertIn("core:equality-indexed-coercion", r.interpretations)


    def test_refuses_bare_cast_and_interval_dependencies(self):
        for t in (rewrite(21, 22, False, family=Term(5, (0, ()))),
                  rewrite(21, 22, True, goal=Term(1, 0)),
                  rewrite(21, 22, True, dimension=1),
                  rewrite(21, 22, True, family=Term(1, 0))):
            with self.assertRaises(Unsupported):
                Renderer().term(t, ("p", "h"))

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_both_directions(self):
        rows = []
        for i, (r, s, a, b) in enumerate([(21, 22, "a", "b"), (22, 21, "b", "a")]):
            for j, prim in enumerate([True, False]):
                renderer = Renderer()
                proof = renderer.term(rewrite(r, s, prim), ("p", "h"))
                self.assertIn("core:rewrite-transport", renderer.interpretations)
                for kind, end in [("good", "0"), ("bad", "1")]:
                    name = f"{kind}{i}{j}"
                    rows.append(Candidate(name, f"theorem {name} (a b : Nat) (p : a = b) "
                                          f"(h : {a} = 0) : {b} = {end} := {proof}", kind))
        _, audits, failed = screen(rows)
        self.assertEqual(set(failed), {r.name for r in rows if r.kind == "bad"}, failed)
        self.assertTrue(all(not axioms for axioms in audits.values()))
