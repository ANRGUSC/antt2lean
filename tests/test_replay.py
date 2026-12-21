"""Check the read-only replay path on checked upstream inputs."""
from contextlib import redirect_stderr
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from antt2lean.cli import main

ROOT = Path(os.environ.get("ANTT_ROOT", "/nonexistent"))
TOOLS = ROOT / "target/release"


@unittest.skipUnless((TOOLS / "antt-export").is_file() and shutil.which("lean"),
                     "requires built AnTT and Lean")
class Replay(unittest.TestCase):
    def test_core_replay_and_tampering(self):
        path = ROOT / "fixtures/accept/indexed-families/TreeForest.core.antt"
        args = [str(path), "--both", "--require-clean", "--no-reprove"]
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            self.assertEqual(main([*args, "--out", tmp]), 0)
            lean = out / "Translated.lean"
            data = lean.read_bytes()
            report = out / "report.json"
            meta = json.loads(report.read_bytes())
            self.assertEqual(meta["lean_sha256"], sha256(data).hexdigest())
            self.assertEqual(meta["source_sha256"], sha256(path.read_bytes()).hexdigest())
            self.assertEqual(meta["counts"], {"inductive": 2, "definition": 3})
            verify = [*args, "--verify", tmp]
            self.assertEqual(main(verify), 0)
            for file in (report, lean):
                original = file.read_bytes()
                changed = original + b" "
                file.write_bytes(changed)
                msg = StringIO()
                with redirect_stderr(msg):
                    self.assertEqual(main(verify), 1)
                self.assertIn(file.name + " differs", msg.getvalue())
                self.assertEqual(file.read_bytes(), changed)
                file.write_bytes(original)

    def test_elaborated_source_replay(self):
        path = Path(__file__).resolve().parents[1] / "examples/PacketLabel.antt"
        args = [str(path), "--native-extension", "string", "--no-reprove", "--both"]
        with TemporaryDirectory() as tmp:
            self.assertEqual(main([*args, "--out", tmp]), 0)
            self.assertEqual(main([*args, "--verify", tmp]), 0)
            with redirect_stderr(StringIO()):
                self.assertEqual(main([*args, "--require-clean", "--verify", tmp]), 1)
