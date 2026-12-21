"""Negative controls for the pinned downstream coverage gate."""

import unittest

from bench.rattle_gate import CASE_NAMES, PROOF_NAMES, check


def report():
    cases = sorted(CASE_NAMES - PROOF_NAMES)
    return {
        "reprove": False,
        "items": [
            {"name": "RattleLists.Cases." + name, "role": "requested",
             "status": status}
            for names, status in ((sorted(PROOF_NAMES), "proof_term"),
                                  (cases[:9], "definition"),
                                  (cases[9:], "unsupported"))
            for name in names
        ],
    }


class RattleGate(unittest.TestCase):
    def test_accepts_baseline_and_gain(self):
        r = report()
        self.assertEqual(check(r), 11)
        r["items"][-1]["status"] = "proof_term"
        self.assertEqual(check(r), 12)

    def test_rejects_replacement_proof_even_in_dependency(self):
        r = report()
        r["items"].append({"name": "helper", "role": "dependency", "status": "reproved"})
        with self.assertRaisesRegex(ValueError, "Unexpected synthesized proof"):
            check(r)

    def test_rejects_missing_case_and_coverage_loss(self):
        r = report()
        r["items"][-1]["name"] += "_replacement"
        with self.assertRaisesRegex(ValueError, "selection differs"):
            check(r)
        r = report()
        r["items"][2]["status"] = "lean_failed"
        with self.assertRaisesRegex(ValueError, "below 11/15"):
            check(r)

    def test_rejects_lost_named_proof_even_when_count_is_recovered(self):
        r = report()
        r["items"][0]["status"] = "unsupported"
        r["items"][-1]["status"] = "proof_term"
        with self.assertRaisesRegex(ValueError, "Original Rattle proof no longer replays"):
            check(r)
