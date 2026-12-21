"""Freeze the pinned library's assumption-free replay of n - m ≤ n."""
import json
from pathlib import Path
import sys

from antt2lean.cli import original_failures

ROSTER = Path(__file__).with_name("original_sub.json")


def check(report):
    rows = report["items"]
    roster = json.loads(ROSTER.read_text())
    requested = [r["name"] for r in rows if r["role"] == "requested"]
    if requested != ["std.Nat.sub-le"] or len(rows) != len(roster) or {
        r["name"]: r["digests"] for r in rows
    } != roster:
        raise ValueError("original subtraction dependency population changed")
    if (report["original_closure"] is not True or report["reprove"] is not False
            or report["interpreted_names"] or original_failures(rows)):
        raise ValueError("substitution, incomplete audit or reproof in original closure")
    expected = {"Prim.Id": 1, "std.Nat.ℕ": 2, "std.Nat.◌≤◌": 2}
    for row in rows:
        if row["axioms"]:
            raise ValueError(f"unexpected axioms for {row['name']}")
        if row["name"] in expected:
            if (row["status"] != "inductive" or len(row["eliminators"]) != 1
                    or len(row["iota_rules"]) != expected[row["name"]]
                    or any(a["axioms"] for a in row["eliminators"] + row["iota_rules"])):
                raise ValueError(f"unexpected computation audit for {row['name']}")
        elif row["status"] != "definition":
            raise ValueError(f"expected a Type-valued definition for {row['name']}")


if __name__ == "__main__":
    check(json.loads(Path(sys.argv[1]).read_text()))
    print("Verified 17 original declarations, three eliminators and five computation laws")
