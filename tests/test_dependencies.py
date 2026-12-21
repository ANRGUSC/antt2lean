from types import SimpleNamespace
import unittest

from antt2lean.cli import dependency_order


class Dependencies(unittest.TestCase):
    def test_shared_transitive_dependencies_follow_export_order(self):
        e = SimpleNamespace(items={
            "X.Base": SimpleNamespace(mentions=()),
            "X.Unrelated": SimpleNamespace(mentions=()),
            "X.Helper": SimpleNamespace(mentions=("X.Base",)),
            "Y.First": SimpleNamespace(mentions=("X.Helper",)),
            "Y.Second": SimpleNamespace(mentions=("X.Base", "X.Helper")),
        })
        self.assertEqual(
            dependency_order(e, ["Y.Second", "Y.First"]),
            ["X.Base", "X.Helper", "Y.First", "Y.Second"],
        )


class CompleteOriginals(unittest.TestCase):
    def test_entire_closure_including_generated_computation_rules(self):
        from antt2lean.cli import original_failures
        row = dict(name="Tree", status="inductive", axioms=[], role="dependency")
        self.assertEqual(original_failures([row]), [])
        for edit in [dict(status="reproved"), dict(status="unsupported"),
                     dict(set_level_interpretations=["std.Nat.ℕ"])]:
            self.assertEqual(original_failures([{**row, **edit}]), ["Tree"])
        for field in ("eliminators", "iota_rules"):
            for status in ("lean_failed", "unsupported", "reproved"):
                aux = {"lean": "generated", "status": status}
                self.assertEqual(original_failures([{**row, field: [aux]}]), ["generated"])
