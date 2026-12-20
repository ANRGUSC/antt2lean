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
