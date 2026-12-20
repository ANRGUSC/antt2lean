"""Inventory features in hashed AnTT messages, without counting decode as translation."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path

from antt2lean.export import Export, Invalid, Reader


TAGS = dict(enumerate((
    "Backref", "Var", "Def", "Let", "The", "Type", "Pi", "Lam", "App",
    "RecTy", "Rec", "Proj", "Meta", "DataTy", "Elim", "Con", "RecordTy", "PathCon",
)))
TAGS.update(dict(zip(range(20, 55), (
    "IType", "I0", "I1", "CofType", "CofEq", "CofAnd", "CofOr", "CofTop",
    "CofBot", "PrfType", "Prf", "Bind", "ILam", "CLam", "LamP", "Ext", "ExtLam",
    "ExtApp", "SubTy", "InS", "OutS", "Sys", "Coe", "HCom", "V", "VIn", "VProj",
    "Box", "Cap", "FCoe", "TCoe", "ExtBody", "Lit", "CofSym", "Spec",
))))


def parts(item):
    """Yield (part, term) for each root in the public hashed message grammar."""
    reader = Reader(item.messages[0])
    reader.string()
    if item.kind == 3:
        reader.string()  # record identity
    reader.u32()        # level arity
    if item.kind == 1:
        yield "signature", reader.root()
        if item.form == "antt symbol iface":
            yield "bound", reader.root()
        reader.done()
        body = Reader(item.messages[1])
        if body.string() == "antt def body":
            yield "body", body.root()
        body.done()
    elif item.kind == 2:
        reader.level()
        for _ in range(reader.u32()):
            reader.string()
            reader.u32()  # index count
            yield "formation", reader.root()
            yield "eliminator", reader.root()
        for _ in range(reader.u32()):
            reader.string()
            reader.u32()  # sort
            dims = reader.u32()
            yield "constructor_type", reader.root()
            yield "constructor_term", reader.root()
            if dims:
                for _ in range(reader.u32()):
                    # Both face kinds have two index/end words.
                    if reader.u32() not in (0, 1):
                        raise Invalid("unknown face kind")
                    reader.u32()
                    reader.u32()
                    yield "boundary", reader.root()
            yield "iota_lhs", reader.root()
            yield "iota_rhs", reader.root()
        reader.done()
    else:
        reader.level()
        yield "formation", reader.root()
        for name in ("parameter", "field"):
            for _ in range(reader.u32()):
                reader.string()
                yield name, reader.root()
        reader.done()


def seen_tags(term):
    pending, visited, tags = [term], set(), set()
    while pending:
        current = pending.pop()
        if id(current) in visited:
            continue
        visited.add(id(current))
        tags.add(TAGS[current.tag])
        pending.extend(current.args)
    return tags


def inventory(export, rows=()):
    status = {row["name"]: row["status"] for row in rows}
    feats = defaultdict(Counter)
    usage = defaultdict(Counter)
    for name, item in export.items.items():
        tags = set()
        for part, term in parts(item):
            here = seen_tags(term)
            tags.update(here)
            usage[part].update(here)
        for tag in tags:
            feats[tag][status.get(name, "unmeasured")] += 1
    return {
        "export_sha256": export.digest,
        "build": export.build,
        "population": len(export.items),
        "definition_statuses_by_form": {k: dict(v) for k, v in sorted(feats.items())},
        "roots_by_form_and_part": {k: dict(v) for k, v in sorted(usage.items())},
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("export", type=Path)
    p.add_argument("--census-rows", type=Path, help="optional benchmark rows.json")
    a = p.parse_args()
    e = Export.read(a.export)
    rows = json.loads(a.census_rows.read_text()) if a.census_rows else ()
    print(json.dumps(inventory(e, rows), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
