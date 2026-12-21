"""Command line for library exports, stand-alone modules and coverage sweeps."""

import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

from .export import Export
from .source import core, library, module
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


def original_failures(rows):
    """Check all selected declarations, including individually audited auxiliaries."""
    failed = []
    for row in rows:
        if (row["status"] not in {"definition", "proof_term", "structure", "inductive"}
                or "axioms" not in row or row.get("set_level_interpretations")):
            failed.append(row["name"])
            continue
        for key, required in (("eliminators", "definition"), ("iota_rules", "proof_term")):
            for aux in row.get(key, ()):
                if aux["status"] != required or "axioms" not in aux:
                    failed.append(aux["lean"])
    return failed


def main(argv=None):
    p = argparse.ArgumentParser(prog="antt2lean", description=__doc__)
    p.add_argument(
        "input",
        type=Path,
        help="AnTT source root, .antt module, .core.antt file, or stored items 2 export",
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
    destination = p.add_mutually_exclusive_group()
    destination.add_argument("--out", type=Path, default=Path("build"))
    destination.add_argument("--verify", type=Path, metavar="DIR",
                             help="regenerate from the given input and compare both files without writing")
    p.add_argument("--require-clean", action="store_true",
                   help="require the exporter’s clean trust flag (excludes native extensions and assumptions)")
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
    originals = p.add_mutually_exclusive_group()
    originals.add_argument("--prefer-original", metavar="NAME", action="append", default=[],
                           help="require an exported declaration instead of its library mapping (repeatable)")
    originals.add_argument("--original-closure", action="store_true",
                           help="select dependencies and require original names throughout, disabling reproof")
    args = p.parse_args(argv)
    if args.original_closure:
        if args.partial:
            p.error("--original-closure requires complete replay")
        args.with_dependencies = args.no_reprove = True
    if args.list and args.verify:
        p.error("--verify requires translation")
    try:
        source_digest = None
        default_core = False
        if args.natives and not args.input.is_dir():
            p.error("--natives requires a library root")
        if args.input.suffix == ".antt":
            if not args.root:
                p.error("provide --root or ANTT_ROOT")
            raw = args.input.read_bytes()
            source_digest = sha256(raw).hexdigest()
            if args.input.name.endswith(".core.antt"):
                if args.native_extension:
                    p.error("--native-extension is for elaborated modules only")
                e = core(raw, args.root, both=args.both)
                default_core = not (args.prefix or args.name)
            else:
                e = module(raw.decode("utf-8"), args.root, both=args.both,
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
        if args.require_clean and (not e.clean or any(i.admission != 1 for i in e.items.values())):
            raise ValueError("export session is not clean")
        if not args.list and not (args.prefix or args.name or default_core):
            p.error("select at least one --prefix or --name")
        missing = set(args.name) - e.items.keys()
        if missing:
            p.error("unknown names " + str(sorted(missing)))
        names = [
            n
            for n in (list(e.items)[7:] if default_core else e.items)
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
        original_names = ordered if args.original_closure else args.prefer_original
        source, rows = translate(e, ordered, lean=args.lean, timeout=args.timeout,
                                 reprove=not args.no_reprove, original_names=original_names)
        requested = set(names)
        for row in rows:
            row["role"] = "requested" if row["name"] in requested else "dependency"
        counts = Counter(r["status"] for r in rows if r["role"] == "requested")
        report = dict(
            schema=1,
            original_closure=args.original_closure,
            prefer_original=sorted(set(args.prefer_original)),
            source_sha256=source_digest,
            export_sha256=e.digest,
            build=e.build,
            clean=bool(e.clean),
            lean_sha256=sha256(source.encode()).hexdigest(),
            lean_version=subprocess.check_output([args.lean, "--version"], text=True,
                                                 timeout=args.timeout).strip(),
            both=args.both,
            reprove=not args.no_reprove,
            counts=counts,
            dependencies=Counter(r["status"] for r in rows if r["role"] == "dependency"),
            interpreted_names=sorted({mapping for row in rows
                                      if row["status"] not in ("unsupported", "lean_failed")
                                      for mapping in row.get("set_level_interpretations", ())}),
            items=rows,
        )
        files = {"Translated.lean": source.encode(),
                 "report.json": (json.dumps(report, indent=2, ensure_ascii=False) + "\n").encode()}
        if args.verify:
            # Never execute Lean code or follow a command from the supplied report.
            for filename, data in files.items():
                if (args.verify / filename).read_bytes() != data:
                    raise ValueError(f"{filename} differs from fresh replay")
        else:
            args.out.mkdir(parents=True, exist_ok=True)
            for filename, data in files.items():
                (args.out / filename).write_bytes(data)
        print(json.dumps(counts, sort_keys=True))
        refused = counts["unsupported"] + counts["lean_failed"]
        if args.original_closure:
            failures = original_failures(rows)
            if failures:
                print("incomplete original closure: " + ", ".join(failures[:10]), file=sys.stderr)
                return 2
        preferred = set(args.prefer_original)
        if any(r["name"] in preferred and r["status"] in ("unsupported", "lean_failed")
               for r in rows):
            return 2
        return 2 if refused and (not args.partial or refused == len(names)) else 0
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as ex:
        print(f"antt2lean: {ex}", file=sys.stderr)
        return 1
