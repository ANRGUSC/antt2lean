"""Whole-module denominators. Every selected declaration gets a result row."""

import argparse
from collections import Counter
from pathlib import Path
import json
import sys
import time

from antt2lean.export import Export
from antt2lean.translate import translate

DEFAULT = [
    "std.Bool",
    "native.Bool",
    "native.List",
    "std.List.Defs",
    "std.Option",
    "native.Nat",
    "std.Nat",
    "native.Gcd",
    "native.Bits",
    "std.List",
    "std.List.Basic",
    "std.List.Membership",
    "std.Logic",
    "std.Path",
    "native.Numerals",
    "native.OmegaExamples",
    "native.Examples",
]


def select(e, module):
    return [n for n in e.items if n.rpartition(".")[0] == module and "@" not in n]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("export", type=Path)
    p.add_argument("--out", type=Path, default=Path("build/sweep"))
    p.add_argument("--modules", nargs="+", default=DEFAULT)
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    e = Export.read(a.export)
    summary = {}
    for m in a.modules:
        names = select(e, m)
        if not names:
            sys.exit(f"module absent: {m}")
        start = time.monotonic()
        lean, results = translate(e, names, timeout=600)
        count = Counter(r["status"] for r in results)
        summary[m] = {"total": len(names), **count}
        print(m, summary[m], f"{time.monotonic()-start:.1f}s", flush=True)
        (a.out / (m + ".lean")).write_text(lean)
        (a.out / (m + ".json")).write_text(
            json.dumps(results, ensure_ascii=False, indent=2) + "\n"
        )
    (a.out / "summary.json").write_text(
        json.dumps({"sha256": e.digest, "build": e.build, "modules": summary}, indent=2)
        + "\n"
    )


if __name__ == "__main__":
    main()
