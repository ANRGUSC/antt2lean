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

    def test_paired_input_checks(self):
        from unittest.mock import patch
        from hashlib import sha256
        import json
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            spec = chain.specification(chain.EVIDENCE)

            def put(name):
                data = name.encode()
                (root / name).write_bytes(data)
                return sha256(data).hexdigest()

            spec["header_module_sha256"] = put("HeaderContracts.lean")
            spec["expected_mir_sha256"] = put("clamp.rtb")
            identity = chain.shared_fields(spec)
            identity.update(toolchain={"rattle": spec["rattle"]}, theorem="fixture",
                            rust_sha256=put("clamp.rs"), elf_sha256=put("clamp.elf"))
            snapshot = json.dumps(identity).encode()
            (root / "identity.json").write_bytes(snapshot)
            with patch.multiple(chain, IDENTITY=sha256(snapshot).hexdigest(),
                                ARM_ELF=put("arm.elf"), JOINT=put("JointClamp.lean"),
                                CROSS=put("CrossClamp.lean")), patch.object(
                    chain, "report", side_effect=lambda _: {
                        "shared": chain.shared_fields(spec),
                        "binary_backends": {"RV32IM": {}}}):
                result = chain.paired_report(root, root)
                self.assertFalse(result["joint_source"]["proof_checked_by_this_command"])
                for path in root.iterdir():
                    data = path.read_bytes()
                    path.write_bytes(data + b"!")
                    with self.subTest(path=path), self.assertRaises(ValueError):
                        chain.paired_report(root, root)
                    path.write_bytes(data)
