"""Certify seal metadata in a fresh full original-only joint census."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from antt2lean.cli import dependency_order
from antt2lean.export import Export, Invalid
from antt2lean.seals import SEALED, SYMBOL, symbol_bound, validate_seal, validate_table
from antt2lean.translate import guard_symbols, ident
from . import closure_census, seal_closure
from .std_nat_original import audited


def scan(export, names):
    """Check each link independently. Retain malformed entries as blockers."""
    names = set(names)
    symbols, links, rejected = set(), {}, {}
    for name in sorted(names):
        item = export.items[name]
        try:
            if item.form == SYMBOL:
                symbol_bound(export, name)
                if not names.issuperset(item.mentions):
                    raise Invalid("symbol bound outside graph")
                symbols.add(name)
            if item.form == SEALED:
                link = validate_seal(export, name)
                if link.unfolding not in names:
                    raise Invalid("unfolding outside graph")
                links[name] = link
        except Invalid as exc:
            reason = str(exc)
            if item.form == SEALED and reason == "missing seal symbol" and item.signature().args[1].tag == 25:
                reason = "conjunctive seal guard outside single-symbol fragment"
            if export.assumptions[name]:
                reason = "depends on assumptions: " + str(sorted(export.assumptions[name]))
            rejected[name] = reason

    for n, link in list(links.items()):
        owner = links.get(link.owner)
        if (link.symbol not in symbols or owner is None or owner.owner != link.owner
                or owner.symbol != link.symbol):
            rejected[n] = "missing verified owner or symbol"
            del links[n]
    owned = {link.symbol for link in links.values() if link.name == link.owner}
    for symbol in symbols - owned:
        rejected[symbol] = "no verified owner"
    return links, symbols & owned, rejected


def coverage(export, names, targets, accepted, links, symbols):
    """Analyze dependencies with a caller-supplied set of audited term rows.

    Symbols can be discharged only relative to a target. A canonical owner in
    another part of the census cannot supply a missing declaration here.
    """
    targets = tuple(targets)
    by_symbol = {link.symbol: link.owner for link in links.values() if link.name == link.owner}
    seen, eligible, via, distance = set(), set(), {}, {}
    for n in names:
        i = export.items[n]
        if n in seen or not seen.issuperset(i.mentions):
            raise Invalid("expected the complete joint graph in dependency order")
        seen.add(n)
        blocked = [d for d in i.mentions if d not in eligible]
        if blocked:
            via[n] = min(blocked, key=distance.__getitem__)
            distance[n] = distance[via[n]] + 1
        elif (i.form == SYMBOL and n in symbols and n in by_symbol) or (
                i.form != SYMBOL and n in accepted and (i.form != SEALED or n in links)):
            eligible.add(n)
        else:
            distance[n] = 0
    if not seen.issuperset(targets) or not seen.issuperset(accepted):
        raise Invalid("missing target or term outside graph")
    if any(export.items[n].form == SYMBOL for n in accepted):
        raise Invalid("metadata in audited term population")

    result, certified = {}, {}
    for n in targets:
        path = [] if n in eligible else [n]
        while path and path[-1] in via:
            path.append(via[path[-1]])
        missing, closure = [], set()
        if not path:
            closure = set(dependency_order(export, [n]))
            missing = sorted(t for t in closure & symbols if by_symbol[t] not in closure)
            if not missing:
                certified.update({k: links[k] for k in closure & links.keys()})
        result[n] = dict(with_seal_evidence=not path and not missing,
                         missing_owner_for=missing, remaining_witness=path)
    return result, certified


def check_uses(export, rows, graph, certified):
    """Classify every direct permission reference in the counted union."""
    unfoldings = {link.unfolding: link for link in certified.values()}
    uses = Counter()
    for n in graph:
        item = export.items[n]
        direct = {d for d in item.mentions if export.items[d].form == SYMBOL}
        if not direct:
            continue
        if item.form == SYMBOL:
            # symbol_bound checks the entire bound and its dependency set.
            symbol_bound(export, n)
            uses["bound"] += 1
            continue
        if n in certified:
            role, expected = "seal", {certified[n].symbol}
        elif n in unfoldings:
            condition = unfoldings[n].condition
            role = "guarded_unfolding"
            expected = {t.value for t in guard_symbols([condition])} if condition else set()
        else:
            role, expected = "helper", set(rows[n].get("helper_guards", ()))
        if direct != expected:
            raise Invalid("unaccounted permission reference in " + n)
        uses[role] += 1
    return uses


def _read(folder, name):
    return json.loads((folder / (name + ".json")).read_text())


def _write(out, name, data):
    (out / (name + ".json")).write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")


def prepare(export, folder):
    targets = [n for n in export.items if "@" not in n]
    names = dependency_order(export, targets)
    if export.digest != closure_census.EXPORT or len(names) != 9010 or len(targets) != 3654:
        raise Invalid("wrong census export")
    raw = _read(folder, "rows")
    if any(r["digests"] != export.items[r["name"]].digests() or
           any(not key.startswith("core:") for key in r.get("set_level_interpretations", ()))
           for r in raw):
        raise Invalid("altered row or unexpected named interpretation")
    baseline, ordinary, blockers = closure_census.analyze(
        {n: export.items[n] for n in names}, raw, targets)
    source = (folder / "Translated.lean").read_bytes()
    baseline.update(export=export.digest, reprove=False, lean_sha256=sha256(source).hexdigest())
    if (_read(folder, "summary") != json.loads(json.dumps(baseline))
            or _read(folder, "targets") != ordinary or _read(folder, "blockers") != blockers):
        raise Invalid("joint census ledgers disagree with the export and report")
    rows = {r["name"]: r for r in raw}
    regenerated, fresh, failed = seal_closure._regenerate(export, rows, names, source)
    links, symbols, rejected = scan(export, names)
    accepted = {n for n in names if audited(rows[n], {}) and not export.assumptions[n]}
    result, certified = coverage(export, names, targets, accepted, links, symbols)
    qualified = [n for n in targets if result[n]["with_seal_evidence"]]
    graph = dependency_order(export, qualified)
    if validate_table(export, graph) != certified:
        raise Invalid("incomplete seal evidence")
    uses = check_uses(export, rows, graph, certified)
    for n, link in certified.items():
        if rows[n].get("unfolding") != export.items[link.unfolding].digests():
            raise Invalid("unfolding digest mismatch for " + n)

    for n in targets:
        result[n].update(ordinary[n])
    tokens = {n for n in names if export.items[n].form == SYMBOL}
    owners = {link.symbol: link.owner for link in links.values() if link.name == link.owner}
    users = {}
    for link in links.values():
        users.setdefault(link.symbol, []).append(link.name)
    registry = {}
    covered = tokens & set(graph)
    for n in sorted(tokens):
        owner = owners.get(n)
        if n in covered:
            status = "covered"
        elif not owner:
            status = "no verified owner"
        elif owner not in accepted:
            status = "owner not audited"
        elif links[owner].unfolding not in accepted:
            status = "unfolding not audited"
        else:
            status = "no qualifying target closure"
        registry[n] = dict(owner=owner, status=status, users=sorted(users.get(n, ())),
                           bound_dependencies=export.items[n].mentions,
                           original_blocker=n in blockers, covered=n in covered,
                           rejection=rejected.get(n))
    evidence = {k: dict(symbol=link.symbol, owner=link.owner, unfolding=link.unfolding,
                        theorem="SealAudit." + ident(k) if k in certified else None)
                for k, link in sorted(links.items())}
    impact = Counter(v["remaining_witness"][-1] for v in result.values() if v["remaining_witness"])
    causes = {n: dict(selected=count, form=export.items[n].form, status=rows[n]["status"],
                      reason=rejected.get(n) or rows[n].get("reason", "source admission or audit"))
              for n, count in impact.most_common()}
    summary = {k: baseline[k] for k in ("export", "requested", "including_dependencies",
                                        "accepted", "closed", "strict", "lean_sha256")}
    summary.update(symbols=len(tokens), original_symbol_blockers=len(tokens & blockers.keys()),
                   verified_owners=len(owners), validated_links=len(links),
                   rejected_seals=len(rejected.keys() - tokens), unowned_symbols=len(tokens - owners.keys()),
                   with_seal_evidence=len(qualified), certified_links=len(certified),
                   covered_symbols=len(covered), covered_original_blockers=len(covered & blockers.keys()),
                   lacking_owners=sum(bool(v["missing_owner_for"]) for v in result.values()),
                   remaining_witnesses=sum(impact.values()), direct_use_sites=uses,
                   symbol_outcomes=Counter(v["status"] for v in registry.values()))
    if summary["with_seal_evidence"] < 1002:
        raise Invalid("original census seal coverage regressed")
    tail, expected = seal_closure.proofs(export, certified)
    ledgers = dict(summary=summary, targets=result, symbols=registry, seals=evidence,
                   rejected=rejected, remaining=causes)
    return regenerated + tail, (expected, fresh, failed, rows, targets, False), ledgers


def run(export, folder, out):
    source, replay, ledgers = prepare(export, folder)
    out.mkdir(parents=True, exist_ok=True)
    path = out / "Census.lean"
    path.write_text(source)
    seal_closure._verify(path, *replay, timeout=1200)
    ledgers["summary"].update(certificate_sha256=sha256(source.encode()).hexdigest())
    for key, data in ledgers.items():
        _write(out, key, data)
    return ledgers["summary"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("export", "joint", "out"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(run(Export.read(args.export), args.joint, args.out))
