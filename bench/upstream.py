"""Export and replay independent core fixtures at a pinned upstream revision."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from antt2lean.export import Export
from antt2lean.translate import translate
from .features import inventory

PIN = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
FIXTURE_DIRECTORIES = ("eliminators", "indexed-families", "signatures", "universe")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="the pinned upstream antt directory")
    parser.add_argument("out", type=Path)
    parser.add_argument("--exporter", type=Path, help="alternative checked core export runner")
    parser.add_argument("--all", action="store_true", help="replay every original core accept fixture")
    parser.add_argument("--limit", type=int, help="optional development-only prefix limit")
    args = parser.parse_args()
    root = args.root.resolve()
    revision = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if revision != PIN:
        parser.error(f"unexpected upstream revision: {revision}")
    exporter = args.exporter.resolve() if args.exporter else root / "target/release/antt-export"
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    accepted = root / "fixtures" / "accept"
    paths = (sorted(accepted.rglob("*.core.antt")) if args.all else [
        p for d in FIXTURE_DIRECTORIES for p in sorted((accepted / d).glob("*.core.antt"))
    ])
    if args.limit is not None:
        paths = paths[:args.limit]
    corpus = []
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "export.bin"
        for i, path in enumerate(paths):
            # Do not modify the original inputs or normalize broken examples.
            # Their source-relative names are stable in the export receipt.
            name = str(path.relative_to(root))
            try:
                proc = subprocess.run([exporter, "-o", binary, name],
                                      cwd=root, capture_output=True, text=True, timeout=120)
            except subprocess.TimeoutExpired:
                corpus.append({"fixture": name, "rows": [], "export_failure": "120s timeout"})
                continue
            if proc.returncode:
                corpus.append({"fixture": name, "rows": [], "export_failure": proc.stderr[-1200:]})
                continue
            try:
                e = Export.read(binary)
                # The core exporter always installs the fixed seven-item prelude.
                selected = list(e.items)[7:]
                code, rows = translate(e, selected, timeout=120)
                features = inventory(e, rows)
            except (ValueError, RuntimeError, RecursionError, subprocess.TimeoutExpired) as error:
                corpus.append({"fixture": name, "rows": [], "translation_failure": str(error)})
                continue
            for row in rows:
                row["fixture"] = name
            corpus.append({"fixture": name, "features": features, "rows": rows})
            (out / f"{i:04d}.lean").write_text(code)
    counts = Counter(row["status"] for r in corpus for row in r["rows"])
    result = {"upstream": revision, "fixtures": len(paths), "counts": counts, "corpus": corpus,
              "export_failures": sum("export_failure" in r for r in corpus),
              "translation_failures": sum("translation_failure" in r for r in corpus)}
    (out / "upstream.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({k:v for k,v in result.items() if k != "corpus"}, sort_keys=True))


if __name__ == "__main__":
    main()
