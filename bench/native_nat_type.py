"""Measure native NatType consumers with checked dependencies; separate from the census."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

from antt2lean.export import Export

ROSTER = Path(__file__).with_name("native_nat_type_roster.json")
NAME = "native.Str.NatType"


def verify_report(data, roster):
    rows = [r for r in data["items"] if r["role"] == "requested"]
    if len(rows) != len(roster) or {r["name"]: r["digests"] for r in rows} != roster:
        raise ValueError("request population or original declaration digests drifted")
    if data["reprove"] is not False or any(r["status"] == "reproved" for r in data["items"]):
        raise ValueError("native original-proof cohort forbids replacement proofs")
    nat_type = next(r for r in rows if r["name"] == NAME)
    return {"requested": len(rows), "counts": Counter(r["status"] for r in rows),
            "NatType": nat_type["status"], "reject_reasons": Counter(
                (r.get("reason") or "(unspecified)").splitlines()[0]
                for r in rows if r["status"] in ("lean_failed", "unsupported"))}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("export", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    roster = json.loads(ROSTER.read_text())
    export = Export.read(args.export)
    if any(name not in export.items or export.items[name].digests() != digest
           for name, digest in roster.items()):
        p.error("frozen native declaration digest mismatch")
    command = [sys.executable, "-m", "antt2lean", str(args.export), "--with-dependencies",
               "--no-reprove", "--partial", "--timeout", "600", "--out", str(args.out)]
    for name in roster:
        command.extend(("--name", name))
    subprocess.run(command, check=True)
    subprocess.run(["lean", str(args.out / "Translated.lean")], check=True, timeout=600)
    data = json.loads((args.out / "report.json").read_text())
    summary = verify_report(data, roster)
    if summary["NatType"] != "definition":
        raise ValueError("source NatType alias did not check with its dependencies")
    nat_type = next(r for r in data["items"] if r["name"] == NAME)
    if nat_type.get("axioms") != []:
        raise ValueError("translated NatType depends on an axiom or lacks an axiom audit")
    rendered = json.dumps(summary, ensure_ascii=False, indent=2)
    (args.out / "summary.json").write_text(rendered + "\n")
    print(rendered)


if __name__ == "__main__":
    main()
