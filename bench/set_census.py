"""Extend the optional std.Nat interpretation to the full graph. Never count a model as a body."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from antt2lean.check import audit, check_file
from antt2lean.cli import dependency_order
from antt2lean.export import Export, Invalid
from antt2lean.seals import validate_table
from antt2lean.translate import translate
from .closure_census import EXPORT
from .std_nat_quotient import MODELED, validate_row
from .seal_census import scan, coverage, check_uses
from .seal_closure import proofs


def verify_audits(rows, seal_names, audits):
    """Check both the model primitives and all surviving declaration reports again."""
    expected = {}

    def record(name, deps):
        if not name or deps not in ([], ["Quot.sound"]):
            raise Invalid("missing or unapproved dependencies for " + str(name))
        full_name = "Antt." + name
        if full_name in expected or audits.get(full_name) != deps:
            raise Invalid("inconsistent audit " + full_name)
        expected[full_name] = deps

    for row in rows:
        if row["status"] in ("lean_failed", "unsupported"):
            continue
        record(row.get("lean"), row.get("axioms"))
        for name, deps in row.get("model_axioms", {}).items():
            record(name, deps)
        for key in ("eliminators", "iota_rules"):
            for aux in row.get(key, ()):
                if aux["status"] not in ("lean_failed", "unsupported"):
                    record(aux.get("lean"), aux.get("axioms"))
    for name in seal_names:
        if audits.get(name) not in ([], ["Quot.sound"]):
            raise Invalid("invalid seal audit " + name)
    if audits.keys() != set(expected) | set(seal_names):
        raise Invalid("unexpected additional audit")
    return dict(Counter(",".join(a) or "empty" for a in audits.values()))


def analyze(e, names, targets, rows):
    if [r["name"] for r in rows] != names:
        raise Invalid("incomplete or disordered population")
    links, symbols, rejected = scan(e, names)
    accepted = set()
    for row in rows:
        n = row["name"]
        if row["digests"] != e.items[n].digests() or row["status"] == "reproved":
            raise Invalid("replaced declaration " + n)
        if row["status"] in ("unsupported", "lean_failed"):
            continue
        if e.items[n].admission != 1:
            raise Invalid("unapproved source admission " + n)
        if n in symbols:
            raise Invalid("symbol reported as term")
        if any(a["status"] in ("unsupported", "lean_failed") for key in ("eliminators", "iota_rules")
               for a in row.get(key, ())):
            continue
        validate_row(e, row, {}, {})
        accepted.add(n)
    if not MODELED <= accepted:
        raise Invalid("required model absent")
    originals = set(targets) - MODELED
    evidence, certified = coverage(e, names, originals, accepted, links, symbols)
    qualified = [n for n in targets if n in originals and evidence[n]["with_seal_evidence"]]
    graph = dependency_order(e, qualified)
    if validate_table(e, graph) != certified:
        raise Invalid("incomplete seals")
    by_name = {r["name"]: r for r in rows}
    uses = check_uses(e, by_name, graph, certified)
    for n, link in certified.items():
        if by_name[n].get("unfolding") != e.items[link.unfolding].digests():
            raise Invalid("unfolding mismatch for " + n)
    for n in targets:
        if n in MODELED:
            evidence[n] = dict(with_seal_evidence=False)
        if evidence[n]["with_seal_evidence"]:
            deps = set(dependency_order(e, [n]))
            evidence[n]["model_dependencies"] = sorted(deps & MODELED)
        evidence[n].update(original_body=n in originals and n in accepted, named_model=n in MODELED,
                           axioms=by_name[n].get("axioms"))
    summary = dict(requested=len(targets), including_dependencies=len(names),
                   modeled_targets=sorted(set(targets) & MODELED),
                   original_bodies=len(originals & accepted),
                   with_seal_evidence=len(qualified), seal_equations=len(certified),
                   direct_audits=dict(Counter(",".join(by_name[n]["axioms"]) or "empty"
                                              for n in originals & accepted)),
                   unresolved_metadata=rejected, permission_uses=dict(uses),
                   certified_graph=len(graph), models_used=sorted(MODELED & set(graph)))
    return summary, evidence, certified


def certificate(e, out, names, targets, source, rows):
    summary, evidence, certified = analyze(e, names, targets, rows)
    tail, expected = proofs(e, certified)
    path = out / "Certificate.lean"
    path.write_text(source + "\n" + tail + "\n")
    messages = check_file(path, timeout=1200)
    for msg in messages:
        if msg["severity"] == "error":
            raise Invalid(str(msg)[:500])
    axioms = audit(messages)
    summary["certificate_audits"] = verify_audits(rows, expected, axioms)
    summary["qualified_audits"] = dict(Counter(
        ",".join(t["axioms"]) or "empty" for t in evidence.values() if t["with_seal_evidence"]))
    summary.update(export=e.digest, reprove=False, certificate_sha256=sha256(path.read_bytes()).hexdigest())
    for key, data in (("summary", summary), ("targets", evidence)):
        (out / (key + ".json")).write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    print({k: v for k, v in summary.items() if k != "unresolved_metadata"})


def run(e, out):
    targets = [n for n in e.items if "@" not in n]
    names = dependency_order(e, targets)
    if e.digest != EXPORT or len(targets) != 3654 or len(names) != 9010:
        raise Invalid("different native census")
    out.mkdir(parents=True, exist_ok=True)
    source, rows = translate(e, names, timeout=1200, reprove=False, original_names=set(names) - MODELED,
                             lifted_paths=True, quotient_truncation=True)
    (out / "Translated.lean").write_text(source)
    (out / "rows.json").write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n")
    certificate(e, out, names, targets, source, rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    run(Export.read(args.export), args.out)
