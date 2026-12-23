"""Check source exports with both kernels then compose exact translated terms.

The mutation must itself be accepted as a clean AnTT export and a complete
original Lean translation. Only the independently stated bridge may reject it.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from antt2lean.check import audit, check_file
from antt2lean.cli import main as translate, original_failures

HERE = Path(__file__).resolve().parent
NAMES = {"Truth", "Atom", "Clause", "negTruth", "andTruth", "orTruth",
         "evalClause", "SameTruth", "andSelf"}
THEOREMS = {
    "eval_reflects", "source_and_self", "source_contract",
    "transport_contract", "transport_contract_option", "example_increment", "rejected_mutated_connective",
    "rejected_mutated_atom",
}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def replay(src, out, lean):
    if translate([str(src), "--both", "--require-clean", "--original-closure",
                  "--lean", lean, "--out", str(out)]):
        raise ValueError("source/export replay failed")
    report = json.loads((out / "report.json").read_text())
    rows = report["items"]
    requested = {r["name"] for r in rows if r["role"] == "requested"}
    if requested != NAMES or len(rows) != len(NAMES):
        raise ValueError("unexpected declaration inventory")
    if (report["source_sha256"] != digest(src)
            or report["lean_sha256"] != digest(out / "Translated.lean")
            or not report["clean"] or not report["both"]
            or not report["original_closure"] or report["reprove"]
            or report["interpreted_names"] or original_failures(rows)):
        raise ValueError("unclean source or original-closure replay")
    for row in rows:
        if row["axioms"] or any(aux["axioms"] for key in ("eliminators", "iota_rules")
                               for aux in row.get(key, ())):
            raise ValueError(f"unexpected translation axioms in {row['name']}")
    return report


def check(out, lean, *, negative=False):
    generated = (out / "Translated.lean").read_text()
    bridge = (HERE / "Bridge.lean").read_text()
    combined = out / "Proof.lean"
    combined.write_text(generated + "\n" + bridge)
    ds = check_file(combined, lean, timeout=240)
    errors = [d for d in ds if d["severity"] == "error"]
    audits = audit(ds)
    if negative:
        # The source mutation is valid; fail specifically at the reflection
        # proof rather than accept an unrelated parser/tool failure as evidence.
        offset = len((generated + "\n").splitlines())
        lo = offset + bridge[:bridge.index("theorem eval_reflects")].count("\n") + 1
        hi = offset + bridge[:bridge.index("theorem sameTruth_eq")].count("\n") + 1
        if not any(lo <= d["pos"]["line"] < hi for d in errors):
            raise ValueError("mutated evaluator did not fail the reflection theorem")
    else:
        if errors:
            raise ValueError(errors[0]["data"])
        for t in THEOREMS:
            n = "ContractBridge." + t
            if n not in audits or set(audits[n]) - {"propext"}:
                raise ValueError(f"missing or unexpected axiom report for {n}: {audits.get(n)}")
    return {"proof_sha256": digest(combined), "axioms": audits,
            "errors": errors}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    good = args.out / "accepted"
    source = HERE / "Contract.core.antt"
    report = replay(source, good, args.lean)
    positive = check(good, args.lean)
    with TemporaryDirectory() as tmp:
        bad = Path(tmp) / source.name
        text = source.read_text()
        old = "(λ l lh r rh. andTruth lh rh)"
        if text.count(old) != 1:
            raise ValueError("mutation site was not unique")
        bad.write_text(text.replace(old, "(λ l lh r rh. orTruth lh rh)"))
        rejected = args.out / "mutated"
        bad_report = replay(bad, rejected, args.lean)
        negative = check(rejected, args.lean, negative=True)
        (rejected / source.name).write_bytes(bad.read_bytes())
    result = {"accepted": {"export_sha256": report["export_sha256"], **positive},
              "mutated": {"export_sha256": bad_report["export_sha256"], **negative}}
    (args.out / "evidence.json").write_text(json.dumps(result, indent=2) + "\n")
    print("Both AnTT kernels, original Lean closure and reusable contract reflection checked; mutation rejected.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError) as e:
        print(f"contract bridge: {e}", file=sys.stderr)
        raise SystemExit(1)
