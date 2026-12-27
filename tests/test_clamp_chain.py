import copy
from pathlib import Path
import tempfile
import unittest

from bench import clamp_chain as chain


class Chain(unittest.TestCase):
    def test_pinned_specification(self):
        spec = chain.specification(chain.EVIDENCE)
        self.assertEqual(len(spec["equivalences"]), 2)
        self.assertEqual(len(spec["original_clause_laws"]), 4)
        self.assertEqual(spec["function"], "rattle_preview::clamp")

    def test_each_binding(self):
        spec = chain.specification(chain.EVIDENCE)
        record = copy.deepcopy(chain.shared_fields(spec))
        record["toolchain"] = {"rattle": spec["rattle"]}
        chain.compare(spec, record)
        for key, value in record.items():
            for subkey in value if isinstance(value, dict) else [None]:
                changed = copy.deepcopy(record)
                if subkey is None:
                    changed[key] = "changed"
                else:
                    changed[key][subkey] = "changed"
                with self.subTest(key=key, subkey=subkey):
                    with self.assertRaises(ValueError):
                        chain.compare(spec, changed)

    def test_snapshot_controls(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name in ("local-replay.json", "SelectedHeader.rt", "HeaderContracts.lean"):
                data = (chain.EVIDENCE / name).read_bytes()
                (root / name).write_bytes(data + b" ")
                with self.assertRaisesRegex(ValueError, name):
                    chain.specification(root)
                (root / name).write_bytes(data)
            (root / "identity.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "identity.json"):
                chain.report(root)
