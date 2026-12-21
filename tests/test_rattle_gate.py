"""Negative controls for the pinned downstream coverage gate."""

import unittest

from bench.rattle_gate import CASE_NAMES, PROOF_NAMES, REQUIRED_RULES, check


def report():
    return {
        "reprove": False,
        "items": [
            {"name": "RattleLists.Cases." + name, "role": "requested", "axioms": [],
             "status": "proof_term" if name in PROOF_NAMES else "definition",
             "set_level_interpretations": sorted(REQUIRED_RULES.get(name, ()))}
            for name in sorted(CASE_NAMES)
        ],
    }


class RattleGate(unittest.TestCase):
    def test_full_replay(self):
        self.assertEqual(check(report()), 15)
        self.assertEqual(len(PROOF_NAMES), 6)

    def test_rejects_replacement_proof_even_in_dependency(self):
        r = report()
        r["items"].append({"name": "helper", "role": "dependency", "status": "reproved"})
        with self.assertRaisesRegex(ValueError, "Unexpected synthesized proof"):
            check(r)
        r = report()
        r["reprove"] = True
        with self.assertRaisesRegex(ValueError, "reproof disabled"):
            check(r)

    def test_rejects_missing_case_and_coverage_loss(self):
        r = report()
        r["items"][-1]["name"] += "_replacement"
        with self.assertRaisesRegex(ValueError, "selection differs"):
            check(r)
        for row in report()["items"]:
            with self.subTest(name=row["name"]):
                r = report()
                actual = next(item for item in r["items"] if item["name"] == row["name"])
                actual["status"] = "definition" if row["status"] == "proof_term" else "lean_failed"
                with self.assertRaisesRegex(ValueError, "no longer replays"):
                    check(r)

    def test_rejects_missing_witness_or_axiom_audit(self):
        r = report()
        row = next(item for item in r["items"] if item["name"].endswith(".same_or_not"))
        row["set_level_interpretations"].remove("core:linear-certificate")
        with self.assertRaisesRegex(ValueError, "Missing original witness"):
            check(r)
        for axioms in (None, ["propext"], ["sorryAx"]):
            r = report()
            r["items"][0]["axioms"] = axioms
            with self.assertRaisesRegex(ValueError, "empty axiom audit"):
                check(r)
