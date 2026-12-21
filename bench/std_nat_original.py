"""Replay every direct std.Nat declaration, tracking three levels of coverage."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from antt2lean.cli import dependency_order, original_failures
from antt2lean.export import Export
from antt2lean.translate import translate

ROSTER = Path(__file__).with_name("std_nat_roster.json")
LEVELS = ("rejected", "accepted", "closed", "strict")


def targets(export):
    return [n for n in export.items
            if n.startswith("std.Nat.") and n.count(".") == 2 and "@" not in n]


def fingerprint(export, names):
    # Session IDs and unrelated declarations can vary between exports.
    data = {}
    for name in names:
        item = export.items[name]
        data[name] = [item.kind, item.admission, item.digests(), sorted(item.mentions)]
    return sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def audited(row, constructors):
    if row["status"] not in {"definition", "proof_term", "structure", "inductive"}:
        return False
    if row.get("axioms") != [] or any(row.get("family_axioms", {}).values()):
        return False
    families = row.get("families", ())
    if len(families) > 1 and set(families) != row.get("family_axioms", {}).keys():
        return False
    if row["name"] in constructors:
        if (row["status"] != "inductive"
                or [a["family"] for a in row.get("eliminators", [])] != [row["name"]]
                or [a["constructor"] for a in row.get("iota_rules", [])] != constructors[row["name"]]):
            return False
    for key, status in (("eliminators", "definition"), ("iota_rules", "proof_term")):
        if any(a["status"] != status or a.get("axioms") != [] for a in row.get(key, ())):
            return False
    return True


def selection(export, roster):
    requested = targets(export)
    names = dependency_order(export, requested)
    if (set(requested) != roster["targets"].keys()
            or fingerprint(export, names) != roster["closure_sha256"]):
        raise ValueError("std.Nat population or dependency fingerprint changed")
    return names


def measure(export, rows, roster):
    names = selection(export, roster)
    index = {r["name"]: r for r in rows}
    if len(index) != len(rows) or index.keys() != set(names):
        raise ValueError("missing, duplicate or unexpected translation rows")
    accepted = set()
    for name, row in index.items():
        if row["digests"] != export.items[name].digests():
            raise ValueError(f"declaration digest mismatch for {name}")
        if row["status"] == "reproved" or any(
                not s.startswith("core:") for s in row.get("set_level_interpretations", ())):
            raise ValueError(f"replacement proof or named interpretation for {name}")
        if audited(row, roster["constructors"]):
            if export.assumptions[name]:
                raise ValueError(f"assumptions used by {name}")
            accepted.add(name)

    levels = {}
    for name in roster["targets"]:
        if name not in accepted:
            levels[name] = 0
            continue
        closure = dependency_order(export, [name])
        if not accepted.issuperset(closure):
            levels[name] = 1
        elif original_failures([index[n] for n in closure]):
            levels[name] = 2
        else:
            levels[name] = 3
    return levels


def counts(levels):
    return {label: sum(level >= i for level in levels)
            for i, label in enumerate(LEVELS) if i}


def check_minima(levels, roster):
    losses = [n for n, (_, minimum) in roster["targets"].items() if levels[n] < minimum]
    if losses:
        raise ValueError(f"std.Nat coverage regressed for {losses}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    roster = json.loads(ROSTER.read_text())
    export = Export.read(args.export)
    names = selection(export, roster)
    source, rows = translate(export, names, original_names=names, reprove=False, timeout=600)
    levels = measure(export, rows, roster)
    summary = {
        "requested": len(levels), "including_dependencies": len(names),
        "initial": counts([pair[0] for pair in roster["targets"].values()]),
        "current": counts(levels.values()),
        "target_status": Counter(r["status"] for r in rows if r["name"] in levels),
    }
    report = {
        "export_sha256": export.digest, "closure_sha256": roster["closure_sha256"],
        "reprove": False, "original_names": names, "items": rows,
        "highest_level": {n: LEVELS[level] for n, level in levels.items()},
    }
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "Translated.lean").write_text(source)
    for filename, data in (("summary.json", summary), ("report.json", report)):
        (args.out / filename).write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    check_minima(levels, roster)


if __name__ == "__main__":
    main()
