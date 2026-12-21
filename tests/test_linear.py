"""Check the native arithmetic certificate interpretation and its failure modes."""

import shutil
import unittest

from antt2lean.check import Candidate, screen
from antt2lean.export import Term
from antt2lean.linear import ARITH
from antt2lean.translate import Renderer, Unsupported, ident


def lit(n):
    return Term(52, ("nat", n.to_bytes((n.bit_length()+7)//8, "little")))


def con(family, tag, *args):
    return Term(15, (ARITH + family, ARITH + tag), args=args)


def call(name, *args):
    result = Term(2, ARITH + name)
    for arg in args:
        result = Term(8, args=(result, arg))
    return result


def atom(i):
    return con("Ex", "at", lit(i))


def up(x):
    return con("Ex", "up", x)


x, y = atom(1), atom(2)
env, h, p = Term(1, 2), Term(1, 1), Term(1, 0)
z = Term(15, ("Prim.Native.Nat.◌≤◌", "Prim.Native.Nat.zero-le"), (lit(0),))
start = con("Sum", "start")
fact = con("Sum", "le", lit(1), x, y, h, start)
decs = (ARITH + "look",)


class ArithmeticCertificate(unittest.TestCase):
    def test_only_explicit_linear_certificates(self):
        for a, facts in (
            (con("Ex", "mul", x, y), fact),
            (atom(100000), fact),
            (x, h),
            (x, con("Sum", "le", x)),
            (x, con("Sum", "start", h)),
        ):
            with self.assertRaises(Unsupported):
                t = call("follows", env, lit(1), a, y, facts, z)
                Renderer(decs).term(t, ("ρ", "h", "p"))

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_weighted_facts_and_cancellation(self):
        look = ident(ARITH + "look")
        rows = [Candidate(look, f"def {look} (ρ : Nat → Nat) := ρ", "test")]
        partial = con("Sum", "le", lit(1), up(x), y, h, start)
        eq = con("Sum", "eq", lit(0), lit(1), x, y, p, partial)
        no_weight = con("Sum", "eq", lit(0), lit(0), x, y, p, partial)
        two = con("Ex", "num", lit(2))
        scale = lambda a: con("Ex", "mul", two, a)
        double = con("Sum", "le", lit(2), x, y, h, start)
        for name, term, goal in [
            ("same", call("follows", env, lit(1), x, y, fact, z), "ρ 1 ≤ ρ 2"),
            ("succPlus", call("same", env, con("Ex", "add", up(x), y),
                              up(con("Ex", "add", x, y)), z), "(ρ 1 + 1) + ρ 2 = (ρ 1 + ρ 2) + 1"),
            ("badEq", call("same", env, x, y, z), "ρ 1 = ρ 2"),
            ("twice", call("follows", env, lit(1), scale(x), scale(y), double, z), "2 * ρ 1 ≤ 2 * ρ 2"),
            ("badGoal", call("follows", env, lit(1), y, x, fact, z), "ρ 2 ≤ ρ 1"),
            ("badFact", call("follows", env, lit(1), x, y, start, z), "ρ 1 ≤ ρ 2"),
            ("conflict", call("clash", env, eq, z), "False"),
            ("badWeight", call("clash", env, no_weight, z), "False"),
        ]:
            r = Renderer(decs)
            proof = r.term(term, ("ρ", "h", "p"))
            self.assertIn("core:linear-certificate", r.interpretations)
            assumptions = "(h : ρ 1 < ρ 2) (p : ρ 1 = ρ 2)" if goal == "False" else "(h : ρ 1 ≤ ρ 2)"
            rows.append(Candidate(name,
                f"theorem {name} (ρ : Nat → Nat) {assumptions} : {goal} := {proof}", "test"))
        _, audits, failed = screen(rows)
        self.assertEqual(set(failed), {"badGoal", "badFact", "badWeight", "badEq"}, failed)
        for name in ("same", "twice", "conflict", "succPlus"):
            self.assertEqual(audits["Antt." + name], [])
