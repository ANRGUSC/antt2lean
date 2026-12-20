import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

from antt2lean.check import check_file
from antt2lean.export import Export
from antt2lean.translate import translate


ROOT = Path(os.environ["ANTT_ROOT"]) if os.environ.get("ANTT_ROOT") else None
TOOLS = ROOT / "target/release" if ROOT else None


@unittest.skipUnless(
    TOOLS and (TOOLS / "antt-export").is_file() and shutil.which("lean"),
    "requires built upstream tools and Lean",
)
class UpstreamAdvanced(unittest.TestCase):
    def replay(self, tmp, fixture):
        source = ROOT / "fixtures/accept" / (fixture + ".core.antt")
        args = [TOOLS / "antt-core", "--kernel", "both", source]
        subprocess.run(args, check=True, capture_output=True, timeout=90)
        binary = tmp / "case.bin"
        subprocess.run([TOOLS / "antt-export", "-o", binary, source],
                       check=True, capture_output=True, timeout=90)
        e = Export.read(binary)
        lean, rows = translate(e, list(e.items)[7:])
        return lean, {result["name"]: result for result in rows}

    def test_original_dependent_twin_fixture_is_measured(self):
        with TemporaryDirectory() as d:
            _, rows = self.replay(
                Path(d), "evaluation/FunctionsEqualAtOneTypeAreNotTakenForEqualAtAnotherTwin"
            )
            self.assertEqual(len(rows), 13)
            self.assertEqual(
                {status: sum(r["status"] == status for r in rows.values())
                 for status in {r["status"] for r in rows.values()}},
                {"inductive": 5, "definition": 8},
            )

    def test_original_inductives(self):
        with TemporaryDirectory() as d:
            tmp = Path(d)
            lean, rows = self.replay(tmp, "indexed-families/TreeForest")
            self.assertEqual(rows["three"]["evaluation"], "kernel_only")
            self.assertEqual(rows["three"]["status"], "definition")
            mutual = rows["Tree"]
            self.assertEqual(mutual["family_axioms"], {"Tree": [], "Forest": []})
            self.assertEqual({r["family"] for r in mutual["eliminators"]}, {"Tree", "Forest"})
            for rule in mutual["iota_rules"]:
                self.assertEqual(rule["status"], "proof_term", rule)
                self.assertEqual(rule["axioms"], [])
            path = tmp / "Expected.lean"
            proof = "open Antt\nexample : dthree = " + "d_2115_.dsuc (" * 3 + "d_2115_.dzero" + ")" * 3
            path.write_text(lean + proof + " := rfl\n")
            self.assertFalse(any(x["severity"] == "error" for x in check_file(path)))
            path.write_text(lean + "open Antt\nexample : dthree = d_2115_.dzero := rfl\n")
            self.assertTrue(any(x["severity"] == "error" for x in check_file(path)))
            _, interleaved = self.replay(tmp, "signatures/MutualInterleaved")
            self.assertEqual(interleaved["exIsFalse"]["status"], "definition")
            self.assertEqual(interleaved["coeT"]["status"], "unsupported")

    def test_original_dependent_record(self):
        with TemporaryDirectory() as tmp:
            lean, rows = self.replay(Path(tmp), "signatures/RecordSigma")
            self.assertEqual(rows["Sigma"]["status"], "structure")
            for name in ("p", "two'", "eta", "beta"):
                self.assertEqual(rows[name]["status"], "definition", rows[name])

    def test_original_ordinary_paths_and_explicit_cube_refusal(self):
        with TemporaryDirectory() as d:
            tmp = Path(d)
            _, rows = self.replay(tmp, "cubical/PathEndpointHoldsAPi")
            self.assertEqual(rows["t"]["status"], "proof_term", rows["t"])
            self.assertIn("core:path-endpoint", rows["t"]["set_level_interpretations"])
            _, rows = self.replay(tmp, "cubical/PathEndpointHoldsALet")
            self.assertEqual(rows["t"]["status"], "proof_term", rows["t"])
            self.assertEqual(rows["u"]["status"], "unsupported")
            _, rows = self.replay(tmp, "cubical/CoeRecordConstantLineTwin")
            self.assertEqual(rows["coeK"]["status"], "unsupported")

    def test_original_arbitrary_labels_and_wrong_field(self):
        with TemporaryDirectory() as d:
            tmp = Path(d)
            lean, rows = self.replay(tmp, "core/RecordLiteralSecondNameIsAnotherFieldTwin")
            self.assertEqual(rows["good"]["status"], "definition", rows["good"])
            self.assertIn('RowCell "df"', lean)
            self.assertIn('("dg", x3)', lean)
            wrong = tmp / "WrongField.lean"
            wrong.write_text(lean.replace('("dg", x3)', '("wrong", x3)'))
            self.assertTrue(any(x["severity"] == "error" for x in check_file(wrong)))
            _, projected = self.replay(tmp, "core/InPlacePushedArgumentsThenAnotherProjectionTwin")
            self.assertEqual(projected["ok"]["status"], "definition")

    def test_checked_equal_extent_normalization(self):
        with TemporaryDirectory() as d:
            tmp = Path(d)
            source = Path(__file__).resolve().parents[1] / "examples/EqualExtent.core.antt"
            subprocess.run([TOOLS / "antt-core", "--kernel", "both", source],
                           check=True, capture_output=True, timeout=90)
            binary = tmp / "normalized.bin"
            subprocess.run([TOOLS / "antt-export", "-o", binary, source],
                           check=True, capture_output=True, timeout=90)
            e = Export.read(binary)
            _, rows = translate(e, list(e.items)[7:], reprove=False)
            self.assertEqual([r["status"] for r in rows],
                             ["definition", "definition", "proof_term"])
            self.assertIn("core:coe-equal-endpoints", rows[0]["set_level_interpretations"])
            self.assertIn("core:hcom-equal-endpoints", rows[1]["set_level_interpretations"])

    def test_univalent_computation_is_not_ordinary_cast(self):
        with TemporaryDirectory() as d:
            _, rows = self.replay(Path(d), "universe/UaNot")
            for n in ("uaNot", "notByTransport", "onTrue"):
                self.assertEqual(rows[n]["status"], "unsupported", rows[n])
            lean_boundary = Path(__file__).with_name("CubicalBoundary.lean")
            self.assertFalse(any(x["severity"] == "error" for x in check_file(lean_boundary)))

    def test_original_deep_closure_is_measured(self):
        with TemporaryDirectory() as d:
            _, rows = self.replay(Path(d), "evaluation/AClosureOverHundredsOfVariablesKeepsEachTwin")
            self.assertEqual(len(rows), 88)
            self.assertEqual(sum(r["status"] in {"definition", "inductive"} for r in rows.values()), 87)
            self.assertEqual(rows["lem"]["status"], "unsupported")
            self.assertIn("core tag 20", rows["lem"]["reason"])

    def test_ground_v_reduces_only_live_endpoint(self):
        with TemporaryDirectory() as d:
            _, rows = self.replay(Path(d), "universe/VinVprojBoxAndCapOfTypes")
            for n in ("vinAtOne", "vprojAtOne"):
                self.assertEqual(rows[n]["status"], "definition", rows[n])
            for n in ("atVinAtOne", "atVprojAtOne"):
                self.assertEqual(rows[n]["status"], "proof_term", rows[n])

    def test_lean_must_not_promote_source_indices_to_parameters(self):
        with TemporaryDirectory() as d:
            _, rows = self.replay(Path(d), "indexed-families/DependentIndexTelescope")
            for n in ("Sing", "W"):
                self.assertEqual(rows[n]["eliminator_status"], "definition", rows[n])
                self.assertTrue(rows[n]["iota_rules"])
                for rule in rows[n]["iota_rules"]:
                    self.assertEqual(rule["status"], "proof_term", rule)
