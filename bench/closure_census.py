"""One dependency-aware translation of the complete pinned native census."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from antt2lean.cli import dependency_order, original_failures
from antt2lean.export import Export
from antt2lean.translate import translate
from .std_nat_original import audited


EXPORT = "f7439f84341d7717e2bdb2ad4f0d55eb0c87753496863594df14a4ffd5d1cd4c"


def analyze(items, rows, targets):
    """Record the shortest path to a failed leaf, breaking ties in export order."""
    if [r["name"] for r in rows] != list(items) or any(
            r["status"] in ("reproved", "interpretation") for r in rows):
        raise ValueError("not an ordered original-only replay")
    accepted, closed, strict, failures = set(), set(), set(), {}
    distance, via = {}, {}
    for row in rows:
        n = row["name"]
        item = items[n]
        deps = item.mentions
        if (audited(row, {}) and item.admission == 1
                and row["digests"] == item.digests()):
            accepted.add(n)
            if closed.issuperset(deps):
                closed.add(n)
                if strict.issuperset(deps) and not original_failures([row]):
                    strict.add(n)
                continue
        # A refused ancestor may merely report a downstream failure. Walk
        # all the way to the first refusal whose own dependencies did pass.
        blockers = [d for d in deps if d not in closed]
        if blockers:
            via[n] = min(blockers, key=distance.__getitem__)
            distance[n] = distance[via[n]] + 1
        else:
            distance[n] = 0
            failures[n] = dict(form=item.form, status=row["status"], admission=item.admission,
                               reason=row.get("reason", "incomplete audit or source admission"),
                               digests=row["digests"])
    result = {}
    impact = Counter()
    for n in targets:
        path = [] if n in closed else [n]
        while path and path[-1] in via:
            path.append(via[path[-1]])
        if path:
            impact[path[-1]] += 1
        result[n] = dict(accepted=n in accepted, closed=n in closed, strict=n in strict,
                         witness=path)
    summary = {field: sum(r[field] for r in result.values()) for field in ("accepted", "closed", "strict")}
    summary.update(requested=len(result), including_dependencies=len(items),
                   distinct_first_failures=len(failures), selected_witness_counts=impact.most_common())
    return summary, result, failures


def run(export, out):
    targets = [n for n in export.items if "@" not in n]
    names = dependency_order(export, targets)
    if export.digest != EXPORT or len(targets) != 3654 or len(names) != 9010:
        raise ValueError("native export changed")
    out.mkdir(parents=True, exist_ok=True)
    source, rows = translate(export, names, timeout=900, reprove=False, original_names=names)
    summary, results, causes = analyze({n: export.items[n] for n in names}, rows, targets)
    summary.update(export=export.digest, reprove=False, lean_sha256=sha256(source.encode()).hexdigest())
    (out / "Translated.lean").write_text(source)
    for file, data in (("rows", rows), ("targets", results), ("blockers", causes), ("summary", summary)):
        (out / (file + ".json")).write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    print({k:v for k,v in summary.items() if k != "selected_witness_counts"})


if __name__ == "__main__":
    run(Export.read(Path(sys.argv[1])), Path(sys.argv[2]))
