"""Replay constructor congruence and native order elimination into Prop."""

import shutil
import unittest

from antt2lean.check import Candidate, screen
from antt2lean.export import Term
from antt2lean.translate import Renderer, Unsupported

NAT = "Prim.Native.Nat."
LE = NAT + "◌≤◌"
NUM = NAT + "ℕ"
unit = Term(16, "Prim.Unit", levels=((0, ()),))
tt = Term(2, "Prim.tt", levels=((0, ()),))
false = Term(13, "Prim.⊥")


def var(n):
    return Term(1, n)


def lam(n, x):
    for _ in range(n):
        x = Term(7, args=(x,))
    return x


def app(f, *args):
    for a in args:
        f = Term(8, args=(f, a))
    return f


def at(p):
    return Term(37, args=(p, var(0)))


def move(a, b):
    rel = app(Term(13, LE), at(a), at(b))
    return Term(42, args=(Term(22), Term(21), Term(31, args=(rel,)), var(0)))


def succ(t):
    return Term(15, (NUM, NAT + "suc"), (t,))


def nat_cases(z, s, t):
    return app(Term(14, NUM), lam(1, Term(5, (0, ()))), z, lam(2, s), t)


class Orders(unittest.TestCase):
    def test_rejects_interval_and_nonlinear_expansion(self):
        with self.assertRaises(Unsupported):
            Renderer().term(move(var(0), var(2)), ("p", "q", "h"))
        expr = at(var(1))
        for _ in range(18):
            expr = Term(15, ("arbitrary", "fork"), (expr, expr))
        with self.assertRaisesRegex(Unsupported, "expansion limit"):
            Renderer().term(Term(36, args=(expr,)), ("p",))

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_native_order_primitives(self):
        r = Renderer()
        body = move(var(3), var(2))
        proof = r.term(body, ("p", "q", "h"))
        self.assertIn("core:order-transport", r.interpretations)
        test = nat_cases(unit, nat_cases(false, unit, var(3)), var(2))
        rec = app(Term(14, LE), lam(3, test), lam(1, tt), lam(4, tt),
                  succ(var(1)), Term(52, ("nat", b"")), var(0))
        absent = r.term(rec, ("x", "h"))
        self.assertIn("core:order-discrimination", r.interpretations)
        path = r.term(Term(36, args=(succ(at(var(1))),)), ("p",))
        sig = "(a b c d : Nat) (p : a = c) (q : b = d) (h : c ≤ d)"
        _, audits, errors = screen([
            Candidate("good", f"theorem good {sig} : a ≤ b := {proof}", "test"),
            Candidate("bad", f"theorem bad {sig} : b ≤ a := {proof}", "negative"),
            Candidate("absurdNat", f"theorem absurdNat (x : Nat) (h : x < 0) : False := {absent}", "test"),
            Candidate("succEq", f"theorem succEq (x y : Nat) (p : x = y) : x.succ = y.succ := {path}", "test"),
        ])
        self.assertEqual(set(errors), {"bad"}, errors)
        for name in ("good", "absurdNat", "succEq"):
            self.assertEqual(audits["Antt." + name], [])
