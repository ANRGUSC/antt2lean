import os
from pathlib import Path
import unittest
from antt2lean.translate import translate
from antt2lean.check import check_file
from tempfile import TemporaryDirectory
from antt2lean.export import Export
from bench.features import inventory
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
        self.assertIn("did.{0}", lean)
        self.assertNotIn("sorry", lean)
        features = inventory(e, results)
        self.assertEqual(features["population"], len(e.items))
        self.assertEqual(features["definition_statuses_by_form"]["PathCon"]["unsupported"], 2)
        self.assertGreater(features["roots_by_form_and_part"]["eliminator"]["Pi"], 0)

        by_name = {r["name"]: r for r in results}
        for name in ("ℕ", "Vec"):
            self.assertEqual(by_name[name]["eliminator_status"], "definition")
            self.assertEqual(by_name[name]["eliminator_axioms"], [])
        # Replay both computation cases of a real indexed upstream export.
        # A wrong expected result must not pass the same Lean proof.
        with TemporaryDirectory() as tmp:
            proof = Path(tmp) / "Iota.lean"
            evaluation = (
                "open Antt\n"
                "example : dVec_elim Nat (fun _ _ => Nat) 0 (fun _ x _ ih => x + ih) "
                "d_2115_.dzero dVec.dvnil = 0 := rfl\n"
                "example : dVec_elim Nat (fun _ _ => Nat) 0 (fun _ x _ ih => x + ih) "
                "(d_2115_.dsuc d_2115_.dzero) (dVec.dvcons d_2115_.dzero 6 dVec.dvnil) = "
            )
            proof.write_text(lean + evaluation + "6 := rfl\n")
            self.assertFalse(any(d["severity"] == "error" for d in check_file(proof)))
            proof.write_text(lean + evaluation + "7 := rfl\n")
            self.assertTrue(any(d["severity"] == "error" for d in check_file(proof)))
