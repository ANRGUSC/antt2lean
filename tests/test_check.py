import shutil
import unittest
from antt2lean.check import Candidate, screen


@unittest.skipUnless(shutil.which("lean"), "Lean required")
class CheckTests(unittest.TestCase):
    def test_refusals(self):
        rows = [
            Candidate(n, f"theorem {n} : {t} := by {p}", "proof")
            for n, t, p in [
                ("pass1", "1 = 1", "rfl"),
                ("fail1", "1 = 2", "rfl"),
                ("hole1", "False", "sorry"),
                ("viaHole", "False", "exact hole1"),
            ]
        ]
        source, deps, failed = screen(rows)
        self.assertEqual(set(failed), {"fail1", "hole1", "viaHole"})
        self.assertEqual(deps, {"Antt.pass1": []})
        self.assertNotIn("sorry", source)
