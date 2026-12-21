from types import SimpleNamespace
import unittest
from bench.closure_census import analyze


class CensusTest(unittest.TestCase):
    def setUp(self):
        graph = {"base": [], "gap": [], "indirect": ["gap"], "interpreted": ["base"],
                 "target": ["indirect", "gap"], "derived": ["interpreted"]}
        self.items = {n: SimpleNamespace(admission=1, form="body", mentions=deps, digests=lambda: [])
                      for n, deps in graph.items()}
        self.rows = [dict(name=n, status="definition", axioms=[], digests=[]) for n in graph]
        self.rows[1]["status"] = "unsupported"
        self.rows[3]["set_level_interpretations"] = ["core:example"]

    def test_shortest_root_cause_and_interpreted_closure(self):
        counts, rows, causes = analyze(self.items, self.rows, list(self.items))
        self.assertEqual(rows["target"]["witness"], ["target", "gap"])
        self.assertEqual(set(causes), {"gap"})
        self.assertTrue(rows["derived"]["closed"])
        self.assertFalse(rows["derived"]["strict"])
        self.assertEqual([counts[k] for k in ("accepted", "closed", "strict")], [5, 3, 1])

    def test_no_replacements_or_partial_results(self):
        for rows in (self.rows[1:], self.rows[::-1], self.rows + self.rows[:1]):
            with self.assertRaises(ValueError):
                analyze(self.items, rows, [])
        for kind in ("reproved", "interpretation"):
            self.rows[1]["status"] = kind
            with self.assertRaises(ValueError):
                analyze(self.items, self.rows, [])

    def test_no_missing_audit_or_unverified_admission(self):
        self.rows[0].pop("axioms")
        self.items["target"].admission = 2
        _, rows, _ = analyze(self.items, self.rows, list(self.items))
        self.assertFalse(rows["target"]["accepted"])
        self.assertEqual(rows["derived"]["witness"], ["derived", "interpreted", "base"])
