"""Sort-polymorphic std.Logic connectives used by abstract Nat structures."""

import shutil
import unittest

from antt2lean.check import Candidate, screen
from antt2lean.export import Term
from antt2lean.translate import Renderer, isprop, ident


def apply(name, *args):
    t = Term(2, name)
    for arg in args:
        t = Term(8, args=(t, arg))
    return t


NAT = Term(13, "Prim.Native.Nat.ℕ")
ZERO = Term(52, ("nat", b""))
EQ = apply("std.Path.◌≡◌", NAT, ZERO, ZERO)
IFF = "std.Logic.◌↔◌"
OR = "std.Logic.◌∨₁◌"


class SortLogic(unittest.TestCase):
    def test_propositional_shortcuts_need_two_propositions(self):
        for op, name, key in [(IFF, "AnttMaps", "core:bidirectional-maps"),
                              (OR, "AnttTrunc", "core:truncated-sum")]:
            for pair in ((NAT, NAT), (NAT, EQ), (EQ, NAT)):
                t = apply(op, *pair)
                self.assertFalse(isprop(t))
                self.assertFalse(isprop(apply(IFF, EQ, t)))
                r = Renderer()
                self.assertIn(name, r.term(t))
                self.assertEqual(r.interpretations & {op, key}, {op, key})
            self.assertFalse(isprop(apply(op, EQ)))
            both = apply(op, EQ, EQ)
            self.assertTrue(isprop(both))
            self.assertNotIn(name, Renderer().term(both))
            self.assertTrue(isprop(apply(IFF, EQ, both)))

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_maps_do_not_discard_witnesses_and_sum_is_truncated(self):
        r = Renderer()
        maps = r.term(apply(IFF, NAT, EQ))
        either = r.term(apply(OR, NAT, EQ))
        iff = r.term(apply(IFF, EQ, EQ))
        pair = r.term(Term(9, ("0", "1"), (EQ, NAT)))
        intro = r.term(Term(10, ("0", "1"), (
            Term(7, args=(apply("std.Path.refl", NAT, ZERO),)),
            Term(7, args=(Term(52, ("nat", bytes([7]))),)),
        )))
        def project(which, name):
            return r.term(Term(11, which, (Term(1, 0),)), (name,))

        _, audits, failed = screen([
            Candidate("maps", f"def maps : {maps} := {intro}", "test"),
            Candidate("fstMap", f"theorem fstMap : 0 = 0 := {project('0', 'maps')} 4", "test"),
            Candidate("sndMap", f"theorem sndMap : {project('1', 'maps')} rfl = 7 := rfl", "test"),
            Candidate("wrong", f"theorem wrong : {project('1', 'maps')} rfl = 8 := rfl", "negative"),
            Candidate("propIff", f"theorem propIff : {iff} := anttPair%[id,id]", "test"),
            Candidate("iffMP", f"theorem iffMP : 0 = 0 := {project('0', 'propIff')} rfl", "test"),
            Candidate("iffMPR", f"theorem iffMPR : 0 = 0 := {project('1', 'propIff')} rfl", "test"),
            Candidate("proofFirst", f"def proofFirst : {pair} := anttPair%[rfl,1]", "test"),
            Candidate("total", f"def total : {either} := ⟨⟨⟨.inl 4⟩⟩⟩", "test"),
            Candidate("extract", f"def extract (x : {either}) : PSum Nat (0=0) := "
                      "x.down.down.elim id", "negative"),
        ])
        self.assertEqual(set(failed), {"wrong", "extract"}, failed)
        self.assertTrue(all(not axioms for axioms in audits.values()), audits)

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_fiber_universe_and_lifted_order_field(self):
        r = Renderer()
        # A : Type u, B : Type v, f : A → B, b : B.
        # The second field of the fiber has one more variable (the witness).
        fx = Term(8, args=(Term(1, 2), Term(1, 0)))
        eq = apply("std.Path.◌≡◌", Term(1, 3), fx, Term(1, 1))
        fiber = r.term(Term(9, ("0", "1"), (Term(1, 3), eq)), ("A", "B", "f", "b"))
        self.assertIn("core:universe-path-pair", r.interpretations)
        label = "◌≤◌"
        record = r.term(Term(10, (label,), (Term(13, "std.Nat." + label),)))
        self.assertIn("core:lifted-nat-order-field", r.interpretations)
        prop = r.term(apply("Prim.IsProp", Term(1, 0)), ("A",))
        is_set = r.term(apply("Prim.IsSet", Term(1, 0)), ("A",))
        _, audits, failed = screen([
            Candidate("fiber", "def fiber (A : Type u) (B : Type v) "
                      f"(f : A → B) (b : B) : Type (max u v) := {fiber}", "test"),
            Candidate("fiberProj", "theorem fiberProj (A : Type u) (B : Type v) "
                      "(f : A → B) (b : B) (p : fiber A B f b) : f p.fst = b := p.snd", "test"),
            Candidate("order", f"structure order where\n  {ident(label)} : Nat → Nat → Type", "test"),
            Candidate("concrete", f"def concrete : order := {record}", "test"),
            Candidate("lift", f"def lift : concrete.{ident(label)} 2 3 := ⟨by decide⟩", "test"),
            Candidate("drop", "theorem drop : 2 ≤ 3 := lift.down", "test"),
            Candidate("reverse", f"def reverse : concrete.{ident(label)} 3 2 := lift", "negative"),
            Candidate("isPropFn", f"theorem isPropFn (A : Type u) (h : {prop}) "
                      "(x y : A) : x = y := h x y", "test"),
            Candidate("isSetFn", f"theorem isSetFn (A : Type u) (h : {is_set}) "
                      "(x y : A) (p q : x = y) : p = q := h x y p q", "test"),
        ])
        self.assertEqual(set(failed), {"reverse"}, failed)
        self.assertTrue(all(not axioms for axioms in audits.values()), audits)
