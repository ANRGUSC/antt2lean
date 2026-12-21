from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import unittest

from antt2lean.demo import HERE, compare_declarations, main
from antt2lean.export import Export


class Frames(unittest.TestCase):
    def test_compares_names_dependencies_and_admissions(self):
        saved = Export.read(HERE / "Frames.bin")
        self.assertEqual(len(saved.items), 14)
        self.assertTrue(saved.clean)
        for edit in ({"admission": 2}, {"mentions": ()}):
            other = Export.read(HERE / "Frames.bin")
            for key, value in edit.items():
                setattr(other.items["lengthWitness"], key, value)
            with self.assertRaisesRegex(ValueError, "differs"):
                compare_declarations(saved, other)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_offline_example(self):
        with TemporaryDirectory() as directory:
            self.assertEqual(main(["--out", directory]), 0)
            lean = (Path(directory) / "FrameProof.lean").read_text()
            self.assertIn("eqOfSame (dlengthWitness n frame)", lean)
