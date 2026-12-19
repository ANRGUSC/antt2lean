import os
from pathlib import Path
import unittest
from antt2lean.translate import translate
from antt2lean.export import Export
import shutil


@unittest.skipUnless(
    os.environ.get("ANTT_ROOT") and shutil.which("lean"), "requires ANTT_ROOT and Lean"
)
class Vectors(unittest.TestCase):
    def test_families(self):
        path = (
            Path(os.environ["ANTT_ROOT"]) / "crates/antt-export/tests/vectors.file.txt"
        )
        e = Export(bytes.fromhex(path.read_text()))
        lean, results = translate(e, list(e.items)[7:])
        expected = [
            "definition",
            "definition",
            "structure",
            "inductive",
            "definition",
            "definition",
            "inductive",
            "unsupported",
            "unsupported",
        ]
        self.assertEqual([r["status"] for r in results], expected, results)
        self.assertIn("inductive dVec", lean)
        self.assertNotIn("sorry", lean)
