"""Check the entire pinned RattleLists cohort, including sealed body digests."""

from collections import Counter
import json
from pathlib import Path
import sys

from .rattle_gate import check as check_cases

ROSTER = Path(__file__).with_name("rattle_lists.json")


def check(report):
    expected = json.loads(ROSTER.read_text())
    requested = [row for row in report["items"] if row["role"] == "requested"]
    # Each entry pins kind, interface/body pair, and unfolded interface/body pair.
    if (len(requested) != 96 or {r["name"] for r in requested} != expected.keys()
            or any(r["digests"] != expected[r["name"]][1:3] or
                   r.get("unfolding") != expected[r["name"]][3:] for r in requested)):
        raise ValueError("RattleLists population, signatures or bodies changed")
    if report["reprove"] is not False or any(row["status"] == "reproved" for row in report["items"]):
        raise ValueError("RattleLists requires original terms with reproof disabled")
    if set(report["interpreted_names"]) & expected.keys():
        raise ValueError("requested RattleLists declaration replaced by interpretation")
    cases = [row for row in requested if row["name"].startswith("RattleLists.Cases.")]
    check_cases({"reprove": False, "items": cases})
    for row in requested:
        if row["status"] != expected[row["name"]][0] or row.get("axioms") != []:
            raise ValueError("missing replay or nonempty axiom audit: " + row["name"])
    return Counter(row["status"] for row in requested)


if __name__ == "__main__":
    counts = check(json.loads(Path(sys.argv[1]).read_text()))
    print(f"RattleLists: {sum(counts.values())}/96 with empty Lean axiom reports, "
          f"{counts['definition']} definitions and {counts['proof_term']} original proof terms")
