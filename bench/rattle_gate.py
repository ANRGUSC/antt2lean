"""Fail closed on regressions in the pinned original Rattle compiler cases."""

import argparse
import json
from pathlib import Path

PROOF_NAMES = {"same_some", "same_found", "both_true", "unless_true", "not_none", "guarded"}
REQUIRED_RULES = {
    "same_or_not": {"core:linear-certificate", "Prim.Native.Nat.Arith.clash"},
    "below_or_beyond": {"core:linear-certificate", "Prim.Native.Nat.Arith.follows"},
    "not_none": {"core:constructor-discrimination"},
}
CASE_NAMES = {
    "by_test", "test_of", "of_cond", "either_way", "same_or_not",
    "below_or_beyond", "both_true", "either_true", "unless_true",
    "same_some", "same_found", "not_none", "none_or_some", "is_there", "guarded",
}


def check(report):
    if report["reprove"] is not False:
        raise ValueError("Rattle coverage must be measured with reproof disabled")
    rows = [row for row in report["items"] if row["role"] == "requested"]
    prefix = "RattleLists.Cases."
    selected = {row["name"]: row["status"] for row in rows}
    if len(rows) != len(CASE_NAMES) or set(selected) != {prefix + n for n in CASE_NAMES}:
        raise ValueError("Rattle cases selection differs from the pinned source population")
    if any(row["status"] == "reproved" for row in report["items"]):
        raise ValueError("Unexpected synthesized proof in the original-proof replay")
    for row in rows:
        name = row["name"].removeprefix(prefix)
        status = "proof_term" if name in PROOF_NAMES else "definition"
        if row["status"] != status:
            raise ValueError(f"Original Rattle {status} no longer replays: {name}")
        if row.get("axioms") != []:
            raise ValueError(f"Expected an empty axiom audit: {name}")
        if not REQUIRED_RULES.get(name, set()) <= set(row.get("set_level_interpretations", ())):
            raise ValueError(f"Missing original witness interpretation: {name}")
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    n = check(json.loads(args.report.read_text()))
    print(f"Accepted {n}/{len(CASE_NAMES)} original Rattle cases; reproof disabled")


if __name__ == "__main__":
    main()
