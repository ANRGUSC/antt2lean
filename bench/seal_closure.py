"""Replay the two original benchmark reports with independent seal certificates."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from antt2lean.check import audit, check_file, render
from antt2lean.cli import dependency_order, original_failures
from antt2lean.export import Export, Invalid, Term
from antt2lean.seals import SYMBOL, validate_table
from antt2lean.translate import _candidates, _record_checks, ident
from . import rattle_lists_gate, std_nat_original

LISTS_SHA = "59269240bb0ba641d0c75fef6901704b56c11686fda498d80d4d914e4d6a45a2"
MODEL = Path(__file__).with_name("Seal.lean")


def _face(t, indices):
    if t == Term(27):
        return ".top"
    if t.tag == 53:
        return f"(.atom {indices[t.value]})"
    if t.tag == 25:
        return f"(.meet {_face(t.args[0], indices)} {_face(t.args[1], indices)})"
    raise Invalid("unexpected face")


def proofs(export, links, rows=None):
    """Build actual typed seal equations, and compare *bodies* even for proofs."""
    indices = {n: i for i, n in enumerate(export.items)}
    lines = [MODEL.read_text(), "namespace SealAudit"]
    pairs = []
    expected = {"SealAudit.opening", "SealAudit.link"}
    if rows is not None and "Prim.coerced" in rows and rows["Prim.coerced"]["status"] == "definition":
        # Prove the restricted primitive computes the old transport on
        # arbitrary rewrite lines, including lines with propositional fibers.
        lines.append(f"""
theorem coeOnRewrite.{{u,v}} {{X : Sort u}} {{a b : X}} (p : a = b) (A : X → Sort v) (x : A a) :
    Antt.{ident("Prim.coerced")} (congrArg A p) x = Antt.anttTransport p A x := by
  cases p
  rfl
#print axioms coeOnRewrite""")
        expected.add("SealAudit.coeOnRewrite")
    if rows is not None and "std.Bool.code" in rows and rows["std.Bool.code"]["status"] == "definition":
        code = "Antt." + ident("std.Bool.code")
        lines.extend([f"theorem atFalse : {code} false = PLift False := rfl",
                      f"theorem atTrue : {code} true = PUnit.{{1}} := rfl",
                      "#print axioms atFalse", "#print axioms atTrue"])
        expected.update(("SealAudit.atFalse", "SealAudit.atTrue"))
    for name, seal in sorted(links.items()):
        token = indices[seal.symbol]
        bound = _face(seal.condition or seal.bound, indices)
        arity = export.items[name].arity
        levels = ".{" + ",".join(f"u{i}" for i in range(arity)) + "}" if arity else ""
        owner = "Antt." + ident(name)
        unfolding = "Antt." + ident(seal.unfolding)
        pairs.append(f"(`{owner}, `{unfolding})")
        theorem = ident(name)
        expected.add("SealAudit." + theorem)
        lines.extend([
            f"theorem {theorem}{levels} :",
            f"    Sealed opened {token} {bound} (preserves {token} {bound})",
            f"      (@{owner}{levels}) (fun _ => @{unfolding}{levels}) :=",
            f"  link {token} {bound} _ (@{unfolding}{levels}) rfl",
            f"#print axioms {theorem}",
        ])
    lines.append("end SealAudit")
    if pairs:
        # Kernel equality alone identifies every pair of proofs of the same
        # proposition. Compare their elaborated expressions without reduction.
        lines.append("""
open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  for (parent, child) in [""")
        lines.append(",\n".join("      " + pair for pair in pairs) + "] do")
        lines.append("""    let some p := env.find? parent | throwError "missing sealed declaration {parent}"
    let some c := env.find? child | throwError "missing unfolding {child}"
    let some b := p.value? true | throwError "missing sealed body {parent}"
    let some d := c.value? true | throwError "missing unfolding body {child}"
    if !(p.type == c.type) || !(b == d) then
      throwError "seal expression mismatch for {parent}"
""")
    return "\n".join(lines), expected


def interpretations(rows):
    ledger = {r["name"]: r.get("set_level_interpretations", []) for r in rows}
    digest = sha256(json.dumps(ledger, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    names = sorted({m for values in ledger.values() for m in values})
    return dict(per_declaration_sha256=digest, core=[n for n in names if n.startswith("core:")],
                named=[n for n in names if not n.startswith("core:")])


def _load(key, export, report):
    if report["export_sha256"] != export.digest or report["reprove"] is not False:
        raise Invalid("wrong export or replacement proofs enabled")
    items = report["items"]
    if key == "std-nat":
        roster = json.loads(std_nat_original.ROSTER.read_text())
        targets = set(roster["targets"])
        names = std_nat_original.selection(export, roster)
        if report["original_names"] != names or report["closure_sha256"] != roster["closure_sha256"]:
            raise Invalid("expected original declarations throughout std.Nat")
        levels = std_nat_original.measure(export, items, roster)
        std_nat_original.check_minima(levels, roster)
        if report["highest_level"] != {n: std_nat_original.LEVELS[v] for n, v in levels.items()}:
            raise Invalid("std.Nat levels disagree with replay")
    else:
        rattle_lists_gate.check(report)
        inventory = interpretations(items)
        reviewed = Path(__file__).with_name("rattle_lists_interpretations.json")
        if (inventory != json.loads(reviewed.read_text())
                or sorted(inventory["core"] + inventory["named"]) != report["interpreted_names"]):
            raise Invalid("changed RattleLists interpretation inventory")
        targets = set(json.loads(rattle_lists_gate.ROSTER.read_text()))
        names = dependency_order(export, targets)
        if std_nat_original.fingerprint(export, names) != LISTS_SHA:
            raise Invalid("RattleLists dependency fingerprint changed")
        if report["original_closure"] is not False or report["prefer_original"]:
            raise Invalid("unexpected RattleLists replay settings")
    if [r["name"] for r in items] != names:
        raise Invalid("missing, duplicate or reordered declarations")
    links = validate_table(export, names)
    for r in items:
        n = r["name"]
        if r["digests"] != export.items[n].digests():
            raise Invalid("declaration digest mismatch for " + n)
        if n in links and r.get("unfolding") != export.items[links[n].unfolding].digests():
            raise Invalid("unfolding digest mismatch for " + n)
    return targets, links


def classify(export, rows, targets, links, minima):
    """Count a symbol only inside a closure containing its own audited seal."""
    accepted = {n for n, r in rows.items()
                if std_nat_original.audited(r, {}) and not export.assumptions[n]}
    owners = {s.symbol: n for n, s in links.items() if n == s.owner}
    symbols = set(owners)
    if symbols & accepted:
        raise Invalid("symbols are metadata, never declarations")
    counts = dict(accepted=0, closed=0, strict=0, with_seal_evidence=0)
    evidence, covered, needed = {}, set(), set()
    for name in sorted(targets):
        closure = set(dependency_order(export, [name]))
        tokens = closure & symbols
        missing = closure - accepted
        gaps = missing - tokens
        # A guard's owner must be in this target's own dependency tree. An
        # unrelated successful translation elsewhere in the run is immaterial.
        absent = {owners[t] for t in tokens} - closure
        interpretations = sorted({m for n in closure & accepted
                                  for m in rows[n].get("set_level_interpretations", ())})
        flags = dict(accepted=name in accepted, closed=not missing,
                     strict=not missing and not original_failures([rows[n] for n in closure]),
                     with_seal_evidence=not gaps and not absent)
        evidence[name] = dict(**flags, dependencies=len(closure) - 1,
                              symbols=sorted(tokens), missing_owners=sorted(absent),
                              other_gaps=sorted(gaps), interpretations=interpretations)
        for k in counts:
            counts[k] += flags[k]
        if flags["with_seal_evidence"]:
            covered.add(name)
            needed.update(closure)
    losses = set(minima) - covered
    if losses:
        raise Invalid("seal closure regressed for " + str(sorted(losses)))
    certified = {n: link for n, link in links.items() if n in needed}
    counts.update(requested=len(targets), including_dependencies=len(rows),
                  symbols=len(symbols), seals=len(links),
                  covered_symbols=len(needed & symbols), certified_seals=len(certified))
    return counts, evidence, certified


def _regenerate(export, rows, originals, source):
    # Failure reports are used only to discard candidates. Arguments to Lean
    # are regenerated from the pinned export, never copied from an artifact.
    candidates, fresh, _ = _candidates(export, rows, False, originals)
    failed = {}
    for row in rows.values():
        for record in [row, *row.get("eliminators", ()), *row.get("iota_rules", ())]:
            if record["status"] == "lean_failed":
                failed[record["lean"]] = record["reason"]
    regenerated, _ = render([c for c in candidates if c.name not in failed])
    if regenerated.encode() != source:
        raise Invalid("saved Lean differs from regenerated candidates")
    return regenerated, fresh, failed


def _verify(path, expected, fresh, failed, rows, targets, roles, *, timeout=600):
    ds = check_file(path, timeout=timeout)
    for d in ds:
        if d["severity"] == "error":
            raise Invalid(f"Lean rejected {path} at {d['pos']}: {d['data'][:300]}")
    deps = audit(ds)
    for theorem in expected:
        if deps.get(theorem) != []:
            raise Invalid("missing or nonempty seal axiom report for " + theorem)
    _record_checks(fresh, deps, failed)
    for row in fresh:
        n = row["name"]
        if roles:
            row["role"] = "requested" if n in targets else "dependency"
        if json.loads(json.dumps(row)) != rows[n]:
            raise Invalid("regenerated row disagrees with report for " + n)


def benchmark(key, path, folder, out):
    export = Export.read(path)
    report = json.loads((folder / "report.json").read_text())
    targets, links = _load(key, export, report)
    rows = {r["name"]: r for r in report["items"]}
    source = (folder / "Translated.lean").read_bytes()
    if key == "rattle-lists" and sha256(source).hexdigest() != report["lean_sha256"]:
        raise Invalid("RattleLists Lean source digest changed")
    regenerated, fresh, failed = _regenerate(export, rows, rows if key == "std-nat" else (), source)
    # Gate the full list cohort and every individually pinned arithmetic
    # success. A new success cannot substitute for a missing old target.
    minima = targets
    if key == "std-nat":
        roster = json.loads(std_nat_original.ROSTER.read_text())
        minima = [n for n, (_, floor) in roster["targets"].items() if floor >= 1]
    counts, evidence, certified = classify(export, rows, targets, links, minima)
    tail, expected = proofs(export, certified, rows)
    trial = out / (key + ".lean")
    trial.write_text(regenerated + tail)
    _verify(trial, expected, fresh, failed, rows, targets, key == "rattle-lists")
    seals = {}
    for n, link in sorted(links.items()):
        seals[n] = dict(symbol=link.symbol, owner=link.owner, unfolding=link.unfolding,
                        bound=link.bound.show(), condition=link.condition.show() if link.condition else None,
                        theorem="SealAudit." + ident(n) if n in certified else None)
    data = dict(schema=1, export_sha256=export.digest,
                closure_sha256=std_nat_original.fingerprint(export, rows),
                source_sha256=sha256(source).hexdigest(),
                certificate_sha256=sha256(trial.read_bytes()).hexdigest(),
                empty_axiom_reports=sorted(expected), interpretations=interpretations(rows.values()),
                counts=counts, targets=evidence, seals=seals)
    (out / (key + ".json")).write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    print(key, json.dumps(counts, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("native", "std_nat", "lists", "rattle_lists", "out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    benchmark("std-nat", args.native, args.std_nat, args.out)
    benchmark("rattle-lists", args.lists, args.rattle_lists, args.out)


if __name__ == "__main__":
    main()
