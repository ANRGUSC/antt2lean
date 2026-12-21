"""Create fresh checked exports without relying on a pre-existing cache."""

import os
from pathlib import Path
import json
import subprocess
from tempfile import TemporaryDirectory
from .export import Export


def run(cmd, **kwargs):
    p = subprocess.run(
        [str(x) for x in cmd], text=True, capture_output=True, timeout=600, **kwargs
    )
    if p.returncode:
        raise RuntimeError(
            f"{cmd[0]} exited {p.returncode}\n" + (p.stdout + p.stderr)[-2500:]
        )


def library(src, exporter="antt-export", natives=False, *, cwd=None):
    """Elaborate a complete library. src is its source root."""
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "items.bin"
        run(
            [
                exporter,
                *(["--natives"] if natives else []),
                "-o",
                out,
                Path(src).resolve() if cwd is None else src,
            ],
            cwd=cwd,
        )
        return Export.read(out)


def core(data, root, *, both=False):
    """Check and export exactly the same core input with a stable session name."""
    tools = Path(root).resolve() / "target/release"
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        name = "input.core.antt"
        (d / name).write_bytes(data)
        if both:
            run([tools / "antt-core", "--kernel", "both", name], cwd=d)
        run([tools / "antt-export", "-o", "items.bin", name], cwd=d)
        return Export.read(d / "items.bin")


def module(text, root, *, both=False, name="sample", extensions=("nat",)):
    """Elaborate one self-contained AnTT module with explicit native extensions."""
    supported = ("nat", "char", "string")
    required = set(extensions)
    if required.difference(supported):
        raise ValueError("unsupported module native extension")
    if "string" in required:
        required.add("char")
    if "char" in required:
        required.add("nat")
    natives = [ext for ext in supported if ext in required]
    root = Path(root).resolve()
    tools = root / "target" / "release"
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "src").mkdir()
        (d / "src/Lib.antt").write_text(text)
        (d / "antt-project.json").write_text(
            json.dumps(
                {
                    "name": name,
                    "mounts": {
                        "std": str(root / "lib"),
                        "native": str(root / "lib/native"),
                    },
                    "native-extensions": natives,
                }
            )
        )
        if both:
            cache = d / "cache"
            run(
                [tools / "antt", "check", "-j", "2", "src"],
                cwd=d,
                env={**os.environ, "ANTT_CACHE_DIR": str(cache)},
            )
            run(
                [
                    tools / "antt-core",
                    "--kernel",
                    "both",
                    *(["--allow-native-ext", ",".join(natives)] if natives else []),
                    cache,
                ],
                cwd=d,
            )
        # The exporter records its input spelling. Avoid a fresh random path
        # in the export digest each time an identical module is checked.
        return library("src", tools / "antt-export", bool(natives), cwd=d)
