import unittest

from bench.closure_census import coverage


class CoverageTest(unittest.TestCase):
    def test_disjoint_levels_and_no_helpers(self):
        rows = [dict(name=str(i), status=s) for i, s in enumerate(
            ("unsupported", "lean_failed", "proof_term", "definition",
             "structure", "inductive", "definition"))]
        flags = {str(i): dict(accepted=i >= 2, closed=i >= 3, strict=i >= 4)
                 for i in range(6)}
        data = coverage(rows, flags)
        self.assertEqual(data["requested"], 6)
        self.assertEqual(data["counts"], dict(strict_original=2, reproved=0,
                         conditional_closed=1, conditional_open=1, unaccepted=2))
        self.assertEqual(data["statuses"]["unaccepted"],
                         {"unsupported": 1, "lean_failed": 1})
        self.assertEqual(data["statuses"]["conditional_open"], {"proof_term": 1})

    def test_original_only_and_invariants(self):
        row = dict(name="x", status="definition")
        for rows in ([row, row], [dict(row, status="reproved")],
                     [dict(row, status="interpretation")]):
            with self.assertRaises(ValueError):
                coverage(rows, {})
        for a, c, s in [(False, True, False), (True, False, True)]:
            with self.assertRaises(ValueError):
                coverage([row], {"x": dict(accepted=a, closed=c, strict=s)})
