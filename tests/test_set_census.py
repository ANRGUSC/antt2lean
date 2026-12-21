from copy import deepcopy
import unittest

from antt2lean.export import Invalid
from bench.set_census import verify_audits


class SetAudits(unittest.TestCase):
    def setUp(self):
        self.rows = [
            dict(status="unsupported"),
            dict(status="inductive", lean="Family", axioms=[],
                 iota_rules=[dict(status="proof_term", lean="step", axioms=[])],
                 eliminators=[dict(status="definition", lean="elim", axioms=[])]),
            dict(status="interpretation", lean="Model", axioms=[],
                 model_axioms={"squash": ["Quot.sound"]}),
        ]
        self.seals = {"SealAudit.open"}
        self.audits = {f"Antt.{k}": [] for k in ("Family", "step", "elim", "Model")}
        self.audits.update({"Antt.squash": ["Quot.sound"], "SealAudit.open": []})

    def test_every_report_is_required(self):
        self.assertEqual(verify_audits(self.rows, self.seals, self.audits),
                         {"empty": 5, "Quot.sound": 1})
        for k in self.audits:
            bad = self.audits.copy()
            del bad[k]
            with self.subTest(missing=k), self.assertRaises(Invalid):
                verify_audits(self.rows, self.seals, bad)

    def test_edited_audits_are_rejected(self):
        for k, deps in (("Antt.step", ["Quot.sound"]), ("Antt.squash", []),
                        ("Antt.extra", []), ("SealAudit.open", ["sorryAx"])):
            bad = {**self.audits, k: deps}
            with self.subTest(changed=k), self.assertRaises(Invalid):
                verify_audits(self.rows, self.seals, bad)
        rows = deepcopy(self.rows)
        rows[-1]["model_axioms"]["squash"] = ["sorryAx"]
        with self.assertRaises(Invalid):
            verify_audits(rows, self.seals, {**self.audits, "Antt.squash": ["sorryAx"]})
        with self.assertRaises(Invalid):
            verify_audits(self.rows + self.rows[1:], self.seals, self.audits)
