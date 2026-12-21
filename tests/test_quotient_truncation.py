"""Checks for the optional, named quotient interpretation."""
import shutil
from types import SimpleNamespace
import unittest

from antt2lean import set_model
from antt2lean.check import Candidate, screen
from antt2lean.export import Term
from antt2lean.translate import Renderer, Unsupported, _candidates
from antt2lean.truncation import DIGEST, FAMILY, MODEL, POINT, SQUASH, validate


def apply(head, *args):
    for arg in args:
        head = Term(8, args=(head, arg))
    return head


class QuotientTruncation(unittest.TestCase):
    def test_explicit_interpretation_requires_exact_data_declaration(self):
        item = SimpleNamespace(name=FAMILY, kind=2, digests=lambda: [DIGEST], mentions=())
        e = SimpleNamespace(items={FAMILY: item}, assumptions={FAMILY: set()})
        validate(e, [FAMILY], set())
        for selected, original in (([], set()), ([FAMILY], {FAMILY})):
            with self.assertRaises(ValueError):
                validate(e, selected, original)
        item.digests = lambda: ["changed"]
        with self.assertRaises(ValueError):
            validate(e, [FAMILY], set())

    def test_lifted_paths_are_explicit_and_require_original_replay(self):
        r = Renderer()
        path = Term(36, args=(Term(1, 1),))
        self.assertEqual(r.term(path, ("x",)), "(Eq.refl x)")
        r.lifted_paths = True
        self.assertEqual(r.term(path, ("x",)), "(AnttPath.mk (Eq.refl x))")
        self.assertIn("core:universe-path-carrier", r.interpretations)
        for reprove, originals in ((True, ["x"]), (False, [])):
            with self.assertRaisesRegex(ValueError, "lifted paths"):
                _candidates(None, ["x", FAMILY], reprove, originals,
                            quotient_truncation=True, lifted_paths=True)

    def test_lifted_paths_reject_omitted_or_late_dependencies(self):
        e = SimpleNamespace(items={FAMILY: SimpleNamespace(mentions=()),
                                   "x": SimpleNamespace(mentions=("Prim.coerced",)),
                                   "Prim.coerced": SimpleNamespace(mentions=())})
        for names in ([FAMILY, "x"], [FAMILY, "x", "Prim.coerced"], [FAMILY, FAMILY]):
            with self.assertRaisesRegex(ValueError, "selection"):
                _candidates(e, names, False, set(names) - {FAMILY},
                            quotient_truncation=True, lifted_paths=True)

    def test_squash_and_point(self):
        ctx = ("A", "x", "y")
        intro = Term(15, POINT, args=(Term(1, 0),))
        r = Renderer()
        with self.assertRaises(Unsupported):
            r.term(intro, ctx)
        r.quotient_truncation = True
        self.assertEqual(r.term(intro, ctx), "(anttTruncate y)")
        head = Term(17, SQUASH, levels=((0, ()),))
        def squash(*indices):
            body = apply(head, *(Term(1, i) for i in indices))
            return r.term(Term(36, args=(body,)), ctx)
        self.assertEqual(squash(3, 2, 1, 0), "(anttSquash.{0} A x y)")
        self.assertEqual(r.interpretations, {FAMILY})
        for indices in ((3, 2, 1, 1), (3, 2, 0, 0), (3, 2, 1)):
            with self.assertRaises(Unsupported):
                squash(*indices)

    def test_only_constant_motives_keep_both_methods(self):
        ctx = ("A", "B", "point", "coherence", "t")
        elim = Term(14, FAMILY, levels=((0, ()), (1, ())))
        args = (Term(1, 4), Term(7, args=(Term(1, 4),)), Term(1, 2), Term(1, 1), Term(1, 0))
        r = Renderer()
        with self.assertRaises(Unsupported):
            r.term(apply(elim, *args), ctx)
        r.quotient_truncation = True
        self.assertEqual(r.term(apply(elim, *args), ctx),
                         "(anttTruncRec.{0, 1} A B point coherence t)")
        self.assertEqual(r.interpretations, {FAMILY})
        dependent = Term(7, args=(apply(Term(1, 4), Term(1, 0)),))
        for bad in (args[:-1], (args[0], dependent, *args[2:])):
            with self.assertRaises(Unsupported):
                r.term(apply(elim, *bad), ctx)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_kernel_checks_rules_and_refuses_representative_extraction(self):
        extract = Candidate("extract", """def extract (t : AnttQuotTrunc Nat) : Nat :=
  anttTruncRec Nat Nat id (fun _ _ _ _ => rfl) t""", "negative")
        _, audits, failed = screen([set_model.MODEL, extract])
        self.assertEqual(set(failed), {"extract"}, failed)
        for name in (MODEL.name, *set_model.MODEL.additional_audits):
            expected = ["Quot.sound"] if name in {"anttSquash", "anttTruncSquashBeta"} else []
            self.assertEqual(audits["Antt." + name], expected)
