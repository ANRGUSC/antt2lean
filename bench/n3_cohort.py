"""Freeze N3 on the joint native census before changing translation.

python -m bench.n3_cohort native.bin > build/n3.json

Use the upstream native export described in README.md. Only the exact bytes
used by bench.closure_census qualify. A regenerated export with another
session ID must fail even if some messages match. Record its differences
separately. Never silently change the pin. This is a development population,
not a held-out benchmark or a claim about the entire AnTT ecosystem.

Keep all public names in the denominator, including assumed or sealed ones.
A declaration form alone does not distinguish a theorem from a definition.
Only classify proof terms after translation. Compare baseline and candidate
on this same roster, keeping strict original replay, replacement proofs,
conditional results and unsupported declarations separate. A conditional
result includes a checked body with an unclosed or interpreted dependency.
The inventory itself awards no coverage.
"""
import json
import sys
from pathlib import Path

from antt2lean.export import Export

BASELINE = "885104af75c72ab0e8e9bd5a6e617c4dd921de5d"
UPSTREAM = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
PIN = "f7439f84341d7717e2bdb2ad4f0d55eb0c87753496863594df14a4ffd5d1cd4c"


def inventory(export):
    if export.digest != PIN:
        raise ValueError("N3 native export digest mismatch")
    targets = {name for name in export.items if "@" not in name}
    closure = targets.copy()
    # Export validates that dependencies refer to earlier declarations.
    for name in reversed(export.items):
        if name in closure:
            closure.update(export.items[name].mentions)
    if len(targets) != 3654 or len(closure) != 9010:
        raise ValueError("N3 population drift")
    rows = [
        dict(name=name, target=name in targets, form=item.form, kind=item.kind,
             admission=item.admission, digests=item.digests(), dependencies=item.mentions)
        for name, item in export.items.items() if name in closure
    ]
    return dict(version=1, baseline=BASELINE, upstream=UPSTREAM, export=PIN,
                targets=len(targets), including_dependencies=len(rows), rows=rows)


if __name__ == "__main__":
    print(json.dumps(inventory(Export.read(Path(sys.argv[1]))), sort_keys=True, indent=2))
