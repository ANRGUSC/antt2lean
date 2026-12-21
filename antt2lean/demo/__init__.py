"""A first kernel replay using the packaged, length-indexed sensor frame."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from ..check import audit, check_file
from ..cli import main as translate
from ..export import Export
from ..source import core

HERE = Path(__file__).resolve().parent


def compare_declarations(stored, fresh):
    # Build ID and session spelling differ across machines. Check all items,
    # including the seven kernel prelude entries, in their original order.
    def inventory(e):
        return [(n, i.kind, i.admission, i.mentions, i.digests()) for n, i in e.items.items()]

    if not fresh.clean or inventory(stored) != inventory(fresh):
        raise ValueError("the fresh export differs from the packaged declarations")


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=Path("build/frames"))
    p.add_argument("--lean", default="lean")
    p.add_argument("--both", action="store_true", help="also rebuild the input with both upstream kernels")
    p.add_argument("--root", type=Path, default=os.getenv("ANTT_ROOT"))
    args = p.parse_args(argv)
    if args.both and not args.root:
        p.error("--both needs --root or ANTT_ROOT")
    try:
        frame = HERE / "Frames.core.antt"
        binary = HERE / "Frames.bin"
        if args.both:
            compare_declarations(Export.read(binary), core(frame.read_bytes(), args.root, both=True))
        with TemporaryDirectory() as tmp:
            stage = Path(tmp)
            command = [str(binary), "--name", "pair", "--name", "lengthWitness",
                       "--original-closure", "--require-clean", "--lean", args.lean, "--out", tmp]
            status = translate(command)
            if status:
                return status
            report = json.loads((stage / "report.json").read_text())
            rows = report["items"]
            if len(rows) != 7 or any(row["axioms"] for row in rows):
                raise ValueError("unexpected frame proof dependencies")
            proof = stage / "FrameProof.lean"
            source = (stage / "Translated.lean").read_text() + (HERE / proof.name).read_text()
            proof.write_text(source)
            diagnostics = check_file(proof, args.lean)
            for diagnostic in diagnostics:
                if diagnostic["severity"] == "error":
                    raise ValueError(diagnostic["data"])
            if audit(diagnostics).get("FrameProof.length_matches") != []:
                raise ValueError("missing axiom-free proof of the frame length")
            args.out.mkdir(parents=True, exist_ok=True)
            for file in (frame, binary, stage / "report.json", stage / "Translated.lean", proof):
                (args.out / file.name).write_bytes(file.read_bytes())
        if args.both:
            print("Both AnTT kernels checked the source and the fresh declarations match.")
        print("Lean checked seven declarations and proved the observed length matches every frame.")
        print(f"Standalone proof: {args.out / proof.name}")
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        print(f"antt2lean-demo: {exc}", file=sys.stderr)
        return 1
