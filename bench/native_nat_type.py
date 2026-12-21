"""Measure native NatType consumers with checked dependencies; separate from the census."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

from antt2lean.export import Export
from .native_nat_checks import check_concrete, check_changed_subtraction

ROSTER = Path(__file__).with_name("native_nat_type_roster.json")
NAME = "native.Str.NatType"
LAWS = "native.Laws.CoreNatLaws"
HOM = "native.Str.IsNatHom"
OPEN = {"native.Str.nat_over", "native.Nat.Mathlibℕ≡Nativeℕ"}


def verify_report(data, roster):
    rows = [r for r in data["items"] if r["role"] == "requested"]
    if len(rows) != len(roster) or {r["name"]: r["digests"] for r in rows} != roster:
        raise ValueError("request population or original declaration digests drifted")
    if data["reprove"] is not False or any(r["status"] == "reproved" for r in data["items"]):
        raise ValueError("native original-proof cohort forbids replacement proofs")
    substitutions = set(data["interpreted_names"]) & roster.keys()
    if substitutions:
        raise ValueError(f"requested declarations replaced by interpretations: {sorted(substitutions)}")
    by_name = {row["name"]: row for row in rows}
    for name, row in by_name.items():
        if name in OPEN:
            continue
        if name in (LAWS, HOM):
            expected = {"structure"}
        elif name.startswith((LAWS + ".", HOM + ".")):
            expected = {"definition", "proof_term"}
        else:
            expected = {"definition"}
        if row["status"] not in expected or row.get("axioms") != []:
            raise ValueError(f"{name} lost its axiom-free original replay")
    return {"requested": len(rows), "counts": Counter(r["status"] for r in rows),
            "NatType": by_name[NAME]["status"],
            "projections": {
                rec: Counter(r["status"] for r in rows if r["name"].startswith(rec + "."))
                for rec in (LAWS, HOM)
            },
            "reject_reasons": Counter(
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
    subprocess.run(["lean", "-j2", str(args.out / "Translated.lean")], check=True, timeout=600)
    data = json.loads((args.out / "report.json").read_text())
    summary = verify_report(data, roster)
    summary["concrete_checks"] = check_concrete(args.out)
    summary["changed_subtraction_rejected_by"] = check_changed_subtraction(args.out)
    rendered = json.dumps(summary, ensure_ascii=False, indent=2)
    (args.out / "summary.json").write_text(rendered + "\n")
    print(rendered)


if __name__ == "__main__":
    main()
