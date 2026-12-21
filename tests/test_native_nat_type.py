"""Controls for the frozen NatType + direct consumers report."""

import json
import unittest
from unittest.mock import patch
from pathlib import Path
from tempfile import TemporaryDirectory

from bench.native_nat_checks import check_concrete, obligations
from bench.native_nat_type import LAWS, HOM, NAME, OPEN, ROSTER, verify_report


class NativeNatType(unittest.TestCase):
    def setUp(self):
        self.roster = json.loads(ROSTER.read_text())
        self.rows = {
            name: {"name": name, "role": "requested", "digests": digest, "axioms": [],
                   "status": "unsupported" if name in OPEN else
                             "structure" if name in (LAWS, HOM) else "definition"}
            for name, digest in self.roster.items()
        }
        self.report = {"reprove": False, "items": list(self.rows.values()), "interpreted_names": []}

    def test_open_cases_do_not_mask_lost_projections(self):
        summary = verify_report(self.report, self.roster)
        self.assertEqual(summary["requested"], 268)
        self.assertEqual(sum(summary["projections"][LAWS].values()), 242)
        self.assertEqual(sum(summary["projections"][HOM].values()), 12)
        self.rows["native.Str.nat_over"]["status"] = "definition"
        self.rows[LAWS + ".add_comm"]["status"] = "lean_failed"
        with self.assertRaisesRegex(ValueError, "add_comm"):
            verify_report(self.report, self.roster)

    def test_original_population_and_audit_fail_closed(self):
        self.rows[HOM]["digests"] = ["other"]
        with self.assertRaisesRegex(ValueError, "digests"):
            verify_report(self.report, self.roster)
        self.rows[HOM]["digests"] = self.roster[HOM]
        del self.rows[NAME]["axioms"]
        with self.assertRaisesRegex(ValueError, "NatType"):
            verify_report(self.report, self.roster)
        self.rows[NAME]["axioms"] = ["propext"]
        with self.assertRaisesRegex(ValueError, "NatType"):
            verify_report(self.report, self.roster)

    def test_direct_substitution_for_a_requested_field_fails(self):
        self.report["interpreted_names"] = ["std.Path.◌≡◌", LAWS + ".add_comm"]
        with self.assertRaisesRegex(ValueError, "interpretations"):
            verify_report(self.report, self.roster)

    def test_replacement_even_in_dependency_fails(self):
        self.report["items"].append({"role": "dependency", "status": "reproved"})
        with self.assertRaisesRegex(ValueError, "replacement"):
            verify_report(self.report, self.roster)


class ConcreteChecks(unittest.TestCase):
    def test_complete_operation_roster(self):
        fields = ["zero", "suc", "pred", "add", "mul", "sub", "div", "mod",
                  "pow", "min", "max", "le", "lt", "dvd"]
        self.assertCountEqual([name for name, _ in obligations()],
                              [f"{tag}_{field}" for tag in ("native", "mathlib") for field in fields])

    def test_missing_lean_audit_is_fatal(self):
        with TemporaryDirectory() as tmp, patch("bench.native_nat_checks.check_file", return_value=[]):
            out = Path(tmp)
            (out / "Translated.lean").write_text("")
            with self.assertRaisesRegex(ValueError, "audit"):
                check_concrete(out)
