"""Negative controls for the additional std.Nat interpretation benchmark."""
from types import SimpleNamespace
import unittest

from antt2lean import boundary
from antt2lean.translate import Renderer, Unsupported, ident
from antt2lean.export import Term
from bench.std_nat_quotient import MODELED, QUOTIENT_TARGETS, validate_row


class QuotientBenchmark(unittest.TestCase):
    def test_exact_boundary_messages(self):
        self.assertEqual(len(MODELED), 8)
        self.assertFalse(any(name.startswith("std.Nat.") for name in MODELED))
        for name, digests in boundary.DIGESTS.items():
            item = SimpleNamespace(name=name, form="antt def iface", digests=lambda: digests)
            self.assertEqual(boundary.candidate(item, ident).kind, "interpretation")
            for i in range(2):
                bad = list(digests)
                bad[i] = "changed"
                item.digests = lambda: bad
                with self.assertRaises(ValueError):
                    boundary.candidate(item, ident)

    def test_reports_reject_extra_interpretations_or_axioms(self):
        def verify(name, **changes):
            item = SimpleNamespace(kind=1, digests=lambda: ["ok"], mentions=())
            export = SimpleNamespace(items={name: item}, assumptions={name: set()})
            row = dict(name=name, status="definition", digests=item.digests(), axioms=[])
            row.update(changes)
            validate_row(export, row, {}, {})

        self.assertEqual(len(QUOTIENT_TARGETS), 31)
        name = "std.Nat.dvd_trans"
        verify(name, axioms=["Quot.sound"])
        for change in ({"status": "reproved"}, {"status": "interpretation"},
                       {"axioms": ["Classical.choice"]}, {"axioms": None},
                       {"set_level_interpretations": ["std.Nat.◌∣◌"]},
                       {"set_level_interpretations": ["core:equality-indexed-coercion"]},
                       {"set_level_interpretations": ["std.Path.conn"]}):
            with self.assertRaises(ValueError):
                verify(name, **change)
        with self.assertRaisesRegex(ValueError, "misreported boundary"):
            verify("std.Path.conn")

    def test_lines_reject_dimension_use_outside_witness(self):
        r = Renderer()
        r.lifted_paths = True
        var = lambda i: Term(1, i)
        witness = Term(37, args=(var(1), var(0)))
        line = lambda f: Term(32, args=(Term(8, args=(f, witness)),))
        self.assertIn("anttLine p", r.term(line(var(2)), ("B", "p")))
        with self.assertRaises(Unsupported):
            r.term(line(var(0)), ("B", "p"))
