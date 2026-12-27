"""Join existing specification and machine evidence for one pinned function.

python -m bench.clamp_chain ../rattle2rust/frontends/campaign7-clamp

Checks recorded artifacts, without invoking compilers or proof kernels.
See docs/clamp-chain.md for the original proof runs and trust boundaries.
"""
from hashlib import sha256
import json
from pathlib import Path
import sys

EVIDENCE = Path(__file__).resolve().parents[1] / "campaign7/annotated-clamp/evidence"
REPLAY = "38fe25cf52c0f42df89b4c3e613ef332af668ce019f2c5a4222cc52be5f5c3a8"
IDENTITY = "da571c07753622d1c1aca14109b569d1b1c70a7031b5ac906245c351ab958db1"
JOINT = "3daa7e903c641b0086b48ff9d7f00866e7f2398594bf69b7bc0a35d91240a6ef"


def checked(path, expected, *, hex_encoded=False):
    data = path.read_bytes()
    if hex_encoded:
        data = bytes.fromhex(data.decode("ascii"))
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"snapshot mismatch: {path.name}")
    return data


def specification(root):
    spec = json.loads(checked(root / "local-replay.json", REPLAY))
    checked(root / "SelectedHeader.rt", spec["selected_header_sha256"])
    checked(root / "HeaderContracts.lean", spec["header_module_sha256"])
    return spec


def shared_fields(spec):
    return {
        "function": spec["function"],
        "source_sha256": spec["source_sha256"],
        "function_id": spec["expected_mir_function_id"],
        "mir_sha256": spec["expected_mir_sha256"],
        "contract": {
            "selected_header_sha256": spec["selected_header_sha256"],
            "content_hashes": spec["header"]["content_hashes"],
            "scalar_export_sha256": spec["export_sha256"],
            "lean_module_sha256": spec["header_module_sha256"],
        },
    }


def compare(spec, record):
    for key, value in shared_fields(spec).items():
        if record.get(key) != value:
            raise ValueError(f"cross-stage mismatch: {key}")
    if record["toolchain"]["rattle"] != spec["rattle"]:
        raise ValueError("cross-stage mismatch: rattle")


def report(rv32, root=EVIDENCE):
    spec = specification(root)
    record = json.loads(checked(rv32 / "identity.json", IDENTITY))
    compare(spec, record)
    checked(rv32 / "clamp.rt", record["source_sha256"])
    checked(rv32 / "clamp.rtb.hex", record["mir_sha256"], hex_encoded=True)
    checked(rv32 / "JointClamp.lean", JOINT)
    return {
        "mode": "pinned evidence comparison only",
        "shared": shared_fields(spec),
        "specification": {
            "scalar_equivalences": sorted(spec["equivalences"]),
            "original_clause_laws": sorted(spec["original_clause_laws"]),
        },
        "binary_backends": {
            "RV32IM": {"recorded_theorem": record["theorem"],
                       "recorded_elf_sha256": record["elf_sha256"]},
            "AArch64": None,
        },
    }


if __name__ == "__main__":
    print(json.dumps(report(Path(sys.argv[1])), indent=2))
