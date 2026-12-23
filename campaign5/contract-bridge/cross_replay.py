"""Compose the original AnTT export bridge with a pinned real RV32 leaf build."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from random import Random
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RATTLE_PIN = "3e0faf1930da2b0e3fcac2c6fad59b8b5b0ee66a"
SOURCE = """#[total]
pub fn equal_sub(x: u32, y: u32) -> u32
    requires { x ≡ y }
    ensures { result ≡ 0 }
{
    (x).wrapping_sub(y)
}
"""


def checked(cmd, cwd, env=None):
    result = subprocess.run(cmd, cwd=cwd, env=env, check=True,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    return result.stdout


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rattle2rust", type=Path, required=True)
    parser.add_argument("--bridge-evidence", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    r2r, evidence, out = (p.resolve() for p in
                         (args.rattle2rust, args.bridge_evidence, args.out))
    if checked(["git", "rev-parse", "HEAD"], r2r).strip() != RATTLE_PIN:
        raise ValueError("wrong Rattle2Rust dependency revision")
    # The bridge artifact originates in this workflow's successful original
    # replay job; verify its byte digest against that job's evidence.
    report = json.loads((evidence / "evidence.json").read_text())
    proof = evidence / "accepted" / "Proof.lean"
    if report["accepted"]["errors"] or digest(proof) != report["accepted"]["proof_sha256"]:
        raise ValueError("bridge evidence does not match accepted replay")
    out.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(proof, out / "Proof.lean")
    shutil.copyfile(r2r / "contracts/campaign5/Composition.lean", out / "Composition.lean")
    shutil.copyfile(HERE / "CrossBridge.lean", out / "CrossBridge.lean")
    src = out / "equal_sub.rt"
    src.write_text(SOURCE, encoding="utf-8")
    sys.path.insert(0, str(r2r))
    os.chdir(r2r)
    from r2r.front import parse
    from r2r.build import build, qemu
    functions = parse(src.read_text(encoding="utf-8"))
    image = build(functions, out / "firmware", "rv32im")["equal_sub"]
    shutil.copyfile(image, out / "equal_sub_rv32im.elf")

    # Deliberately generate the admissible diagonal, rather than chance testing
    # equality with independent random inputs almost never satisfying pre.
    words = {0, 1, 2, 3, 255, 65535, 2**31, 2**32 - 1}
    rng = Random(20261223)
    while len(words) < 64:
        words.add(rng.randrange(2**32))
    cases = [((x, x), 0) for x in sorted(words)]
    trials = qemu(image, cases, "rv32im")
    if trials != len(cases):
        raise ValueError("incomplete QEMU run")

    env = {**os.environ, "LEAN_PATH": str(out)}
    version = checked([args.lean, "--version"], out, env).strip()
    if "version 4.37.1," not in version:
        raise ValueError("cross proof requires common Lean 4.37.1")
    commands = [
        [args.lean, "-j2", "-s32768", "-o", "Proof.olean", "./Proof.lean"],
        [args.lean, "-j2", "-s32768", "-o", "Composition.olean", "./Composition.lean"],
        [args.lean, "-j2", "-s32768", "./CrossBridge.lean"],
    ]
    log = "".join(checked(cmd, out, env) for cmd in commands)
    audits = {}
    for line in log.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if m:
            axioms = set(filter(None, (m.group(2) or "").replace(" ", "").split(",")))
            if axioms - {"propext", "Quot.sound", "Classical.choice"}:
                raise ValueError(f"unexpected axiom report for {m.group(1)}: {axioms}")
            audits[m.group(1)] = sorted(axioms)
    required = {
        "ContractBridge.eval_reflects", "ContractBridge.transport_contract_option",
        "Campaign5.validated_elf_correct",
        "Campaign5CrossBridge.actual_source_recognized",
        "Campaign5CrossBridge.actual_image_accepted",
        "Campaign5CrossBridge.equal_sub_source_contract",
        "Campaign5CrossBridge.actual_equal_sub_contract",
    }
    if required - set(audits):
        raise ValueError(f"missing theorem audits: {required - set(audits)}")
    result = {
        "rattle2rust_commit": RATTLE_PIN,
        "lean_version": version,
        "source_sha256": digest(src),
        "elf_sha256": digest(out / "equal_sub_rv32im.elf"),
        "bridge_proof_sha256": digest(out / "Proof.lean"),
        "bridge_export_sha256": report["accepted"]["export_sha256"],
        "composition_sha256": digest(out / "Composition.lean"),
        "cross_source_sha256": digest(out / "CrossBridge.lean"),
        "qemu_cases": trials,
        "axioms": {k: audits[k] for k in sorted(required)},
    }
    (out / "cross-evidence.json").write_text(json.dumps(result, indent=2) + "\n")
    print("Cross-repo actual source and linked ELF accepted, contract composed; QEMU", trials)


if __name__ == "__main__":
    main()
