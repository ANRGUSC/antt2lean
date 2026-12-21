"""Audit the 280 exported std.Nat bodies under the explicit set model."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from antt2lean import boundary, set_model, truncation
from antt2lean.cli import dependency_order
from antt2lean.export import Export
from antt2lean.seals import validate_table
from antt2lean.translate import translate

from . import seal_closure, std_nat_original, std_nat_semantics


MODELED = frozenset(boundary.DIGESTS) | {truncation.FAMILY}
# Refuse additional core shortcuts (including unrestricted casts) even
# when a future renderer reports them with a core: prefix.
CORE_RULES = frozenset({
    "core:dimension-independent-path-abstraction", "core:guarded-helper",
    "core:guarded-helper-call", "core:guarded-unfolding", "core:line-endpoints",
    "core:path-composition", "core:path-function-extensionality", "core:path-reversal",
    "core:path-substitution", "core:path-with-constant-family",
    "core:pointwise-path-congruence", "core:universe-path-carrier",
})

# Per-name upper bounds. A formerly empty audit must stay empty even if
# another proof no longer needs Quot.sound.
QUOTIENT_TARGETS = frozenset("std.Nat." + name for name in """
ℕ_set mul-eq-zero ∣_prop dvd_trans dvd-mul_left_of_dvd dvd-mul_right_of_dvd
eq-zero_of_zero-dvd zero-dvd dvd-add dvd-add_iff_right dvd-add_iff_left
dvd-mod_iff dvd_antisymm pos_of_dvd_of_pos eq-one_of_dvd-one dvd-one
mod-eq-zero_of_dvd dvd_iff_mod-eq-zero dec_dvd mul-div_cancel' div-mul_cancel
mod-mod_of_dvd dvd_of_mul-dvd-mul_left dvd_of_mul-dvd-mul_right dvd-sub
dvd-sub_iff_right dvd-sub_iff_left mul-dvd-mul mul-dvd-mul_left
mul-dvd-mul_right mul-div_assoc
""".split())


def checked_axioms(row):
    deps = row.get("axioms")
    if deps not in ([], ["Quot.sound"]):
        raise ValueError("missing or unexpected axiom audit: " + row["name"])
    return deps


def validate_row(export, row, constructors, owners):
    n = row["name"]
    if row["digests"] != export.items[n].digests() or export.assumptions[n]:
        raise ValueError("assumptions or digest mismatch: " + n)
    if n in owners:
        if row["status"] != "unsupported" or row.get("reason") != "not an ordinary definition":
            raise ValueError("symbol presented as a declaration: " + n)
        return
    checked_axioms(row)
    interpretations = row.get("set_level_interpretations", ())
    named = set(interpretations) - CORE_RULES
    if not named <= MODELED or (named and not named.issubset(dependency_order(export, [n]))):
        raise ValueError("unexpected interpretation: " + n)
    if n in MODELED:
        if row["status"] != "interpretation" or interpretations != [n] or row["axioms"]:
            raise ValueError("misreported boundary: " + n)
        methods = set_model.MODEL.additional_audits if n == truncation.FAMILY else ()
        expected = {m: ["Quot.sound"] if m in {"anttSquash", "anttTruncSquashBeta"} else []
                    for m in methods}
        if row.get("model_axioms") != expected:
            raise ValueError("boundary audit mismatch: " + n)
    elif n in constructors or export.items[n].kind in (2, 3):
        if not std_nat_original.audited(row, constructors):
            raise ValueError("failed data or recursor audit: " + n)
    elif row["status"] not in {"definition", "proof_term"}:
        raise ValueError("missing original body: " + n)


def validate(export, rows, roster, links):
    names = std_nat_original.selection(export, roster)
    if [r["name"] for r in rows] != names:
        raise ValueError("missing, duplicate or reordered declarations")
    index = {r["name"]: r for r in rows}
    owners = {s.symbol: s.owner for s in links.values()}
    if not MODELED <= index.keys() or MODELED & roster["targets"].keys():
        raise ValueError("expected models only in dependencies")
    for row in rows:
        validate_row(export, row, roster["constructors"], owners)
    evidence = {}
    for target in roster["targets"]:
        if index[target]["axioms"] and target not in QUOTIENT_TARGETS:
            raise ValueError("new axiom dependency: " + target)
        closure = set(dependency_order(export, [target]))
        tokens = closure & owners.keys()
        if {owners[t] for t in tokens} - closure:
            raise ValueError("owner outside closure: " + target)
        evidence[target] = dict(
            axioms=index[target]["axioms"], modeled_dependencies=sorted(closure & MODELED),
            opened_symbols=sorted(tokens), including_dependencies=len(closure))
    return evidence


def run(export, out):
    roster = json.loads(std_nat_original.ROSTER.read_text())
    names = std_nat_original.selection(export, roster)
    originals = [n for n in names if n not in MODELED]
    links = validate_table(export, names)
    source, rows = translate(export, names, original_names=originals, reprove=False,
                             timeout=600, quotient_truncation=True, lifted_paths=True)
    out.mkdir(parents=True, exist_ok=True)
    (out / "Translated.lean").write_text(source)
    report = dict(export_sha256=export.digest, closure_sha256=roster["closure_sha256"],
                  original_names=originals, named_interpretations=sorted(MODELED),
                  reprove=False, items=rows)
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    evidence = validate(export, rows, roster, links)
    tail, expected = seal_closure.proofs(export, links)
    trial = out / "Semantics.lean"
    laws, seals = std_nat_semantics.check(trial, source + tail, expected)
    totals = Counter(",".join(info["axioms"]) or "none" for info in evidence.values())
    summary = dict(requested=len(roster["targets"]), accepted=len(evidence),
                   including_dependencies=len(names), opened_seals=len(links),
                   named_interpretations=sorted(MODELED), direct_axioms=totals,
                   arithmetic_audits=laws, certificate_sha256=sha256(trial.read_bytes()).hexdigest())
    for file, data in (("summary", summary), ("targets", evidence), ("seals", seals)):
        (out / (file + ".json")).write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(Export.read(args.export), args.out), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
