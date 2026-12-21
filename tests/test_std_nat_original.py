"""Controls for the std.Nat original-body benchmark."""

import json
from types import SimpleNamespace
import unittest

from antt2lean.export import Item
from bench.std_nat_original import ROSTER, check_minima, counts, fingerprint, measure


class StdNatOriginal(unittest.TestCase):
    def setUp(self):
        items = {
            "Prim.D": Item("Prim.D", 2, 1, "", 0, (b"d",), ()),
            "std.Nat.n": Item("std.Nat.n", 1, 1, "", 0, (b"n",), ("Prim.D",)),
        }
        self.export = SimpleNamespace(items=items, assumptions={n: set() for n in items})
        self.roster = dict(closure_sha256=fingerprint(self.export, items),
                           constructors={"Prim.D": ["Prim.c"]}, targets={"std.Nat.n": [0, 3]})
        self.data, self.target = [
            dict(name=n, digests=item.digests(), status="definition", axioms=[])
            for n, item in items.items()
        ]
        self.data.update(status="inductive",
                         eliminators=[dict(family="Prim.D", status="definition", axioms=[])],
                         iota_rules=[dict(constructor="Prim.c", status="proof_term", axioms=[])])

    def level(self):
        return measure(self.export, [self.data, self.target], self.roster)["std.Nat.n"]

    def test_distinct_thresholds(self):
        self.assertEqual(self.level(), 3)
        self.data["set_level_interpretations"] = ["core:path-with-constant-family"]
        self.assertEqual(self.level(), 2)
        self.data["status"] = "unsupported"
        self.assertEqual(self.level(), 1)
        self.target["axioms"] = ["propext"]
        self.assertEqual(self.level(), 0)

    def test_missing_audits_and_missing_computations(self):
        del self.data["eliminators"][0]["axioms"]
        self.assertEqual(self.level(), 1)
        self.data["eliminators"][0]["axioms"] = []
        self.data["iota_rules"].clear()
        self.assertEqual(self.level(), 1)
        del self.target["axioms"]
        self.assertEqual(self.level(), 0)

    def test_replacement_in_dependency_is_fatal(self):
        self.data["status"] = "reproved"
        with self.assertRaisesRegex(ValueError, "replacement"):
            self.level()
        self.data.update(status="definition", set_level_interpretations=["std.Path.sym"])
        with self.assertRaisesRegex(ValueError, "named interpretation"):
            self.level()

    def test_population_and_edges(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            measure(self.export, [self.data, self.target, self.target], self.roster)
        self.export.items["std.Nat.n"].mentions = ()
        with self.assertRaisesRegex(ValueError, "fingerprint"):
            self.level()

    def test_swapped_targets_do_not_cancel_regression(self):
        roster = json.loads(ROSTER.read_text())
        self.assertEqual(len(roster["targets"]), 280)
        initial, minima = zip(*roster["targets"].values())
        self.assertEqual(counts(initial), dict(accepted=80, closed=45, strict=44))
        self.assertEqual(counts(minima), dict(accepted=216, closed=71, strict=44))
        levels = dict(zip(roster["targets"], minima))
        check_minima(levels, roster)
        levels["std.Nat.sub-le"], levels["std.Nat.add_comm"] = 2, 3
        self.assertEqual(counts(levels.values()), counts(minima))
        with self.assertRaisesRegex(ValueError, "sub-le"):
            check_minima(levels, roster)
