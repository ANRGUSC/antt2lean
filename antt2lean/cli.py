"""Command line for library exports, stand-alone modules and coverage sweeps."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys

from .export import Export
from .source import library, module
from .translate import translate


def dependency_order(export, selected):
    needed = set(selected)
    todo = list(needed)
    while todo:
        for dep in export.items[todo.pop()].mentions:
            if dep not in needed:
                needed.add(dep)
                todo.append(dep)
    return [name for name in export.items if name in needed]


def main(argv=None):
    p = argparse.ArgumentParser(prog="antt2lean", description=__doc__)
    p.add_argument(
        "input",
        type=Path,
        help="AnTT source root, .antt module, or stored items 2 export",
    )
    p.add_argument(
        "--root",
        default=os.environ.get("ANTT_ROOT"),
        type=Path,
        help="upstream antt directory",
    )
    p.add_argument(
        "--both",
        action="store_true",
        help="also recheck single-file project with both AnTT kernels",
    )
    p.add_argument(
        "--natives",
        action="store_true",
        help="enable a library's declared native extensions",
    )
    p.add_argument(
        "--native-extension",
        choices=("nat", "char", "string"),
        action="append",
        help="native extension for a single .antt module (default: nat)",
    )
    p.add_argument(
        "--list",
        action="store_true",
        help="list matching declarations without translating",
    )
    p.add_argument(
        "--prefix",
        action="append",
        default=[],
        help="select a fully qualified prefix (repeatable)",
    )
    p.add_argument(
        "--name",
        action="append",
        default=[],
        help="select an exact kernel name (repeatable)",
    )
    p.add_argument(
        "--with-dependencies",
        action="store_true",
        help="also translate the selected items’ transitive import dependencies",
    )
    p.add_argument("--out", type=Path, default=Path("build"))
    p.add_argument(
        "--partial",
        action="store_true",
        help="allow an accepted subset, with failures in report.json",
    )
    p.add_argument(
        "--timeout", type=int, default=180, help="seconds per Lean invocation"
    )
    p.add_argument("--lean", default="lean")
    p.add_argument("--no-reprove", action="store_true", help="never synthesize a replacement Lean proof")
    args = p.parse_args(argv)
    try:
        if args.input.suffix == ".antt":
            if not args.root:
                p.error("provide --root or ANTT_ROOT")
            e = module(args.input.read_text(), args.root, both=args.both,
                       extensions=args.native_extension or ("nat",))
            if not args.prefix and not args.name:
                args.prefix = ["sample."]
        else:
            if args.both or args.native_extension:
                p.error("--both and --native-extension need a single .antt module")
            if args.input.is_dir():
                exe = (
                    args.root / "target/release/antt-export"
                    if args.root
                    else "antt-export"
                )
                e = library(args.input, exe, args.natives)
            else:
                e = Export.read(args.input)
        if not args.list and not (args.prefix or args.name):
            p.error("select at least one --prefix or --name")
        missing = set(args.name) - e.items.keys()
        if missing:
            p.error("unknown names " + str(sorted(missing)))
        names = [
            n
            for n in e.items
            if n in args.name
            or (
                "@" not in n
                and (n.startswith(tuple(args.prefix)) or not (args.prefix or args.name))
            )
        ]
        if not names:
            p.error("selection was empty")
        if args.list:
            print(*names, sep="\n")
            return 0
        ordered = dependency_order(e, names) if args.with_dependencies else names
        source, rows = translate(e, ordered, lean=args.lean, timeout=args.timeout,
                                 reprove=not args.no_reprove)
        requested = set(names)
        for row in rows:
            row["role"] = "requested" if row["name"] in requested else "dependency"
        counts = Counter(r["status"] for r in rows if r["role"] == "requested")
        report = dict(
            export_sha256=e.digest,
            build=e.build,
            both=args.both,
            reprove=not args.no_reprove,
            counts=counts,
            dependencies=Counter(r["status"] for r in rows if r["role"] == "dependency"),
            interpreted_names=sorted({mapping for row in rows
                                      if row["status"] not in ("unsupported", "lean_failed")
                                      for mapping in row.get("set_level_interpretations", ())}),
            items=rows,
        )
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "Translated.lean").write_text(source)
        (args.out / "report.json").write_text(
            json.dumps(report, indent=2, ensure_ascii=False) + "\n"
        )
        print(json.dumps(counts, sort_keys=True))
        refused = counts["unsupported"] + counts["lean_failed"]
        return 2 if refused and (not args.partial or refused == len(names)) else 0
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as ex:
        print(f"antt2lean: {ex}", file=sys.stderr)
        return 1
