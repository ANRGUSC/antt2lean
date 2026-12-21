"""Unfolding permissions and the path rules used by compiler-generated list lemmas."""

import shutil
import unittest

from antt2lean.check import Candidate, screen
from antt2lean.export import Term
from antt2lean.translate import Renderer, Unsupported, guard_symbols, ident


def path(i):
    return Term(37, args=(Term(1, i), Term(1, 0)))


class GuardedCalls(unittest.TestCase):
    def test_helper_requires_all_permissions_and_arguments(self):
        a, b = Term(53, "A"), Term(53, "B")
        conjunction = Term(25, args=(a, b))
        self.assertEqual(guard_symbols([Term(25, args=(a, conjunction))]), {a, b})
        name = "sample.@call-1"
        r = Renderer(known={name})
        r.guarded_helpers = {name: (a, b)}
        partial = Term(8, args=(Term(2, name), Term(30)))
        full = Term(8, args=(partial, Term(30)))
        r.active_guards = (conjunction,)
        self.assertEqual(r.term(full), ident(name))
        self.assertEqual(r.interpretations, {"core:guarded-helper-call"})
        for guards, call in [
            ((), full), ((b,), full), ((Term(26, args=(a, b)),), full),
            ((a, b), partial), ((a, b), Term(8, args=(partial, Term(1, 0)))),
        ]:
            r.active_guards = guards
            with self.assertRaises(Unsupported):
                r.term(call)

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_constructor_reversal_and_binary_congruence(self):
        r = Renderer()
        nat = Term(13, "Prim.Native.Nat.ℕ")
        zero = Term(52, ("nat", b""))
        tube = lambda t: Term(31, args=(t,))
        face = lambda t: Term(24, args=(Term(1, 0), t))
        a, b = Term(21), Term(22)
        square = (a, b, nat, zero, face(a), tube(path(2)), face(b), tube(zero))
        reverse = r.constructor_path(Term(43, args=square), ("p",))
        for i, bad in [(5, tube(path(1))), (6, face(a)), (7, tube(Term(52, ("nat", b"\x01"))))]:
            with self.assertRaises(Unsupported):
                r.constructor_path(Term(43, args=square[:i] + (bad,) + square[i + 1:]), ("p",))
        cons = Term(15, ("std.List.Defs.List", "std.List.Defs.◌∷◌"), (path(2), path(1)))
        congr = r.term(Term(36, args=(cons,)), ("p", "q"))
        self.assertIn("core:binary-constructor-congruence", r.interpretations)
        rows = []
        for status, n, ys in [("yes", "0", "ys"), ("no", "1", "xs")]:
            rev, both = "reverse_" + status, "both_" + status
            rows.extend([
                Candidate(rev, f"theorem {rev} (b : Nat) (p : 0 = b) : b = {n} := {reverse}", status),
                Candidate(both, f"theorem {both} (a b : Nat) (xs ys : List Nat) "
                                f"(p : a = b) (q : xs = ys) : a :: xs = b :: {ys} := {congr}", status)
            ])
        _, audits, failed = screen(rows)
        self.assertEqual(set(failed), {"reverse_no", "both_no"}, failed)
        self.assertTrue(all(axioms == [] for axioms in audits.values()))
