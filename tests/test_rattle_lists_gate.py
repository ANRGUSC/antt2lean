"""Negative controls for the frozen compiler list library."""

import json
import unittest

from bench.rattle_gate import REQUIRED_RULES
from bench.rattle_lists_gate import ROSTER, check


def sample():
    items = []
    for n, (status, *digests) in json.loads(ROSTER.read_text()).items():
        short = n.rsplit(".", 1)[-1]
        row = {"name": n, "role": "requested", "digests": digests[:2], "axioms": [],
               "status": status,
               "set_level_interpretations": sorted(REQUIRED_RULES.get(short, []))}
        if len(digests) > 2:
            row["unfolding"] = digests[2:]
        items.append(row)
    return {"items": items, "reprove": False, "interpreted_names": []}


class ListGate(unittest.TestCase):
    def test_checks_original_unfoldings(self):
        r = sample()
        self.assertEqual(sum(check(r).values()), 96)
        sealed = next(row for row in r["items"] if "unfolding" in row)
        sealed["unfolding"][1] = "0" * 64
        with self.assertRaisesRegex(ValueError, "bodies changed"):
            check(r)

    def test_forbids_substitution_and_coverage_loss(self):
        r = sample()
        r["items"].append({"name": "helper", "role": "dependency", "status": "reproved"})
        with self.assertRaisesRegex(ValueError, "reproof disabled"):
            check(r)
        r = sample()
        r["interpreted_names"].append(r["items"][-1]["name"])
        with self.assertRaisesRegex(ValueError, "replaced"):
            check(r)
        r = sample()
        r["items"][-1]["status"] = ("definition" if r["items"][-1]["status"] == "proof_term"
                                     else "proof_term")
        with self.assertRaisesRegex(ValueError, "missing replay"):
            check(r)
        for mutation in ({"status": "lean_failed"}, {"axioms": ["propext"]}):
            r = sample()
            r["items"][-1].update(mutation)
            with self.assertRaisesRegex(ValueError, "missing replay"):
                check(r)
