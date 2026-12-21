"""Declaration-local replay overrides cannot fall back to a mapped primitive."""
from types import SimpleNamespace
import shutil
import unittest

from antt2lean.export import Term
from antt2lean.translate import Renderer, Unsupported, ident, isprop, translate


class OriginalNames(unittest.TestCase):
    def test_fail_closed_and_local(self):
        family = "std.Nat.ℕ"
        nat = Term(13, family)
        zero = Term(15, (family, "zero"))
        elim = Term(14, family)
        original = Renderer(original_names=[family])
        for term in (nat, zero, elim):
            with self.assertRaises(Unsupported):
                original.term(term)
        original.known.add(family)
        original.local_eliminators.add(family)
        self.assertEqual(original.term(nat), ident(family))
        self.assertEqual(original.term(zero), ident(family) + ".dzero")
        self.assertEqual(original.term(elim), "@" + ident(family) + "_elim")
        self.assertFalse(original.interpretations)
        self.assertTrue(original.requires_kernel_reduction)
        normal = Renderer()
        self.assertEqual(normal.term(nat), "Nat")
        self.assertEqual(normal.term(zero), "Nat.zero")
        self.assertEqual(normal.term(elim), "@Nat.rec")
        order = Term(13, "std.Nat.◌≤◌")
        self.assertTrue(isprop(order))
        self.assertFalse(isprop(order, [order.value]))
        with self.assertRaisesRegex(ValueError, "outside translation"):
            translate(None, [], original_names=[family])

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_no_synthesis_even_when_globally_enabled(self):
        name = "native.Nat.le_refl"
        nat, x = Term(13, "Prim.Native.Nat.ℕ"), Term(1, 0)
        le = Term(2, "Prim.Native.Nat.◌≤◌")
        ty = Term(6, args=(nat, Term(8, args=(Term(8, args=(le, x)), x))))
        def item(body):
            return SimpleNamespace(kind=1, arity=0, form="antt def iface",
                                   signature=lambda: ty, body=lambda: body, digests=lambda: [])
        names = [name, "consumer"]
        for body in (Term(42), Term(7, args=(nat,))):
            export = SimpleNamespace(items={name: item(body), "consumer": item(Term(2, name))},
                                     assumptions={n: set() for n in names})
            _, rows = translate(export, names, original_names=names)
            self.assertTrue(all(r["status"] in ("unsupported", "lean_failed") for r in rows), rows)

    def test_missing_original_cannot_be_satisfied_by_mapping(self):
        name = "native.Nat.le_refl"
        exported = Renderer(known=[name], original_names=[name])
        self.assertEqual(exported.term(Term(2, name)), ident(name))
        self.assertEqual(Renderer().term(Term(2, name)), "Nat.le_refl")
        with self.assertRaisesRegex(Unsupported, "unavailable"):
            Renderer(original_names=[name]).term(Term(2, name))

    def test_order_field_keeps_original_relation(self):
        name = "std.Nat.◌≤◌"
        field = Term(10, ("◌≤◌",), (Term(2, name),))
        strict = Renderer(known=[name], original_names=[name])
        self.assertIn(ident(name), strict.term(field))
        self.assertFalse(strict.interpretations)
        normal = Renderer()
        self.assertIn("PLift", normal.term(field))
        self.assertIn("core:lifted-nat-order-field", normal.interpretations)
