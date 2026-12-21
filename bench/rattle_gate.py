"""Fail closed on regressions in the pinned original Rattle compiler cases."""

import argparse
import json
from pathlib import Path

ACCEPTED = {"definition", "structure", "inductive", "proof_term"}
PROOF_NAMES = {"same_some", "same_found"}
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
    for name in sorted(PROOF_NAMES):
        if selected[prefix + name] != "proof_term":
            raise ValueError(f"Original Rattle proof no longer replays: {name}")
    n = sum(status in ACCEPTED for status in selected.values())
    if n < 11:
        raise ValueError(f"Rattle acceptance fell below 11/15: got {n}/15")
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    n = check(json.loads(args.report.read_text()))
    print(f"Accepted {n}/{len(CASE_NAMES)} original Rattle cases; reproof disabled")


if __name__ == "__main__":
    main()
