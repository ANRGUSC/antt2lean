"""Connect compiler-host kernel projections to the exact export used by Lean.

The scalar bridge avoids translating the entire ownership logic: the original
header predicates are discharged in both AnTT kernels and only their proved
scalar projections are translated to Lean. All input material is pinned.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from antt2lean.check import ALLOWED, audit, check_file
from antt2lean.export import Export
from antt2lean.translate import translate

R2R_PIN = "b0ce58ab1b5b4e2052d4dbe0e8a188b8e6a84b5c"
RATTLE_PIN = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
RV2LEAN_PIN = "23284259889952d916acdc9c5d4d93e00f4145b0"
KERNEL_INTERNAL = {"Prim.Fiber", "Prim.IsContr", "Prim.Equiv", "hcom:V",
                   "coe:V/along", "coe:V/across", "hcom:composite"}


class BindingMismatch(ValueError):
    """The kernel-checked item and exported item do not have the same identity."""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(cmd, cwd=None, timeout=900):
    return subprocess.run([str(c) for c in cmd], cwd=cwd, timeout=timeout,
                          capture_output=True, text=True)


def checked(cmd, log, cwd=None, timeout=900):
    p = run(cmd, cwd, timeout)
    log.write_text(p.stdout + p.stderr)
    require(p.returncode == 0, f"failed {cmd[0]}; see {log}\n{p.stderr[-1500:]}")
    return p.stdout + p.stderr


def replace_once(src, old, new):
    require(src.count(old) == 1, f"nonunique mutation site: {old!r}")
    return src.replace(old, new)


def keys(items):
    return [f"{b.name}_{side}" for b, _ in items for side in ("domain", "relation")]


def model_projections(items):
    """AnTT proof statements apply the selected compiler header's actual fields.

    Reusing the existing compiler host's exact decode of model values preserves
    the argument order and the u32/bool fragment boundary. These direct proofs
    are stronger glue than independently rerunning the original snippets.
    """
    from frontends.rattle.projections import IMPORTS, decode
    aliases = ", ".join(b.name + " as item_" + b.name for b, _ in items)
    projection_imports = ", ".join(keys(items))
    lines = [f"from Bindings {{0}} use {aliases}", IMPORTS,
             "from std.Path use refl, ◌≡◌", "from std.Logic use ◌↔◌",
             "from std.Bool use Bool, true", "from Prim.Native.Nat use ℕ",
             "from native.Bool use eqb", f"from bridge use {projection_imports}"]
    for b, _ in items:
        c, n = b.contract, b.name
        intro = "(ctx : Context) (regions : Regions) (call : ThisCall) (args : Model)"
        lines.append(f"""abbrev pub {n}_stated : Context → Regions → Stated
{n}_stated ctx regions = (callable_of ctx (function_of (choose ctx item_{n} tt)) 0).stated (regions, tt)
""")
        args, spine = [], "args"
        for sort in c.inputs:
            args.append(decode(sort, f"(left_of {spine})"))
            spine = f"(right_of {spine})"
        for side, field, output in (("domain", "Requires", False), ("relation", "Ensures", True)):
            key = n + "_" + side
            extra = " (ret : Model)" if output else ""
            ret = " ret" if output else ""
            values = ([decode(c.result, "ret")] if output else []) + args
            proof = ("(λ p. p.lower, λ q. record { lower = q })"
                     if output or b.raw("requires") else "(λ _. refl, λ _. tt)")
            lines.append(f"""pub {key}_header : {intro}{extra} →
  ({n}_stated ctx regions).{field} call args{ret} ↔ {key} {' '.join(values)}
{key}_header ctx regions call args{ret} = {proof}
""")
    return "\n".join(lines) + "\n"


def host_driver(original):
    """Keep the exact pinned builder bodies; load the separate scalar module."""
    old = "    let mut files = Files::default();"
    new = '''    let mut scalars = Files::default();
    scalars.add("Lib.antt", &fs::read_to_string("Scalars.antt").unwrap(), NO_LOCATION);
    p.add_files(&path("bridge"), scalars);
    p.export(&path("bridge"));
''' + old
    return replace_once(original, old, new)


def kernel_hashes(log):
    """Parse only explicit content hashes. Refuse contradictory duplicates."""
    hashes = {}
    for line in log.splitlines():
        m = re.fullmatch(r'-- content hash of (?:"(.*)"|([^:]+)): ([0-9a-f]{64}(?: [0-9a-f]{64})?)', line)
        if not m:
            continue
        name = m[1] if m[1] is not None else m[2]
        # AnTT core's quoted-name escapes are \u{hex}, not JSON's \uXXXX.
        name = re.sub(r"\\u\{([0-9a-f]{1,6})\}", lambda x: chr(int(x[1], 16)), name)
        parts = m[3].split()
        require(name not in hashes or parts == hashes[name], f"conflicting hashes for {name}")
        hashes[name] = parts
    return hashes


def bind_export(export, names, kernel):
    """Match name, interface and body of *every reachable* non-internal item.

    A digest alone in an export is not authenticity. Here hashes are compared
    against the fresh host's independent both-kernel cache audit. Native and
    std predicate dependencies are likewise matched rather than merely names.
    """
    seen, matched, todo = set(), {}, list(names)
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if name in KERNEL_INTERNAL:
            # Core omits these seven built-ins, which are fixed by the pin.
            continue
        item = export.items.get(name)
        if item is None or item.admission != 1 or export.assumptions[name]:
            raise BindingMismatch(f"missing or untrusted export item: {name}")
        if kernel.get(name) != item.digests():
            raise BindingMismatch(f"kernel/export hash mismatch: {name}")
        matched[name] = item.digests()
        todo.extend(item.mentions)
    if not set(names) <= matched.keys():
        raise BindingMismatch("incomplete requested predicate inventory")
    return matched


def export_scalars(source, out, upstream):
    out.mkdir(parents=True, exist_ok=False)
    (out / "src").mkdir()
    (out / "src/Lib.antt").write_text(source)
    root = upstream / "antt"
    (out / "antt-project.json").write_text(json.dumps({
        "name": "bridge",
        "native-extensions": ["nat"],
        "mounts": {"std": str(root / "lib"), "native": str(root / "lib/native")},
    }, indent=2))
    checked([root / "target/release/antt-export", "--natives", "-o", "items.bin", "src"],
            out / "export.log", cwd=out)
    return Export.read(out / "items.bin")


def lean_comparison(items, export, names, out, lean):
    from r2r.antt_bridge import compare
    src, rows = translate(export, names, lean=lean, timeout=300, reprove=False)
    require({r["name"] for r in rows} == set(names), "unexpected translation inventory")
    require(all(r["status"] == "definition" and not (set(r["axioms"]) - ALLOWED)
                for r in rows), f"translation failure: {rows}")
    final, goals = compare([b for b, _ in items], src)
    (out / "Translated.lean").write_text(src)
    dest = out / "Contracts.lean"
    dest.write_text(final)
    ds = check_file(dest, lean=lean, timeout=300)
    (out / "lean.json").write_text(json.dumps(ds, indent=2) + "\n")
    errors = [d["data"] for d in ds if d["severity"] == "error"]
    require(not errors, str(errors[:3]))
    deps = audit(ds)
    expected = {"Bridge." + n + "_agrees" for n in keys(items)}
    require(set(goals) == expected and all(g in deps and not (set(deps[g]) - ALLOWED)
                                           for g in goals), "Lean theorem or axiom audit missing")
    return {"declarations": rows, "equivalences": {g: deps[g] for g in goals},
            "lean_sha256": digest(dest)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rattle2rust", type=Path, required=True)
    p.add_argument("--upstream", type=Path, required=True)
    p.add_argument("--rv2lean", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--lean", default="lean")
    a = p.parse_args()
    r2r, upstream, rv2lean, out = map(Path.resolve, (a.rattle2rust, a.upstream, a.rv2lean, a.out))
    for repo, pin in ((r2r, R2R_PIN), (upstream, RATTLE_PIN), (rv2lean, RV2LEAN_PIN)):
        head = run(["git", "rev-parse", "HEAD"], cwd=repo)
        require(head.returncode == 0 and head.stdout.strip() == pin, f"pin mismatch: {repo}")
        status = run(["git", "status", "--porcelain", "--untracked-files=normal"], cwd=repo)
        require(status.returncode == 0 and not status.stdout.strip(), f"checkout modifications: {repo}")
    lean_lib = rv2lean / ".lake/build/lib/lean"
    require((lean_lib / "RV2Lean/Rules.olean").is_file(), "build pinned RV2Lean.Rules first")
    os.environ["LEAN_PATH"] = str(lean_lib)
    os.environ["RATTLE_DIR"] = str(upstream)
    sys.path.insert(0, str(r2r))
    from frontends.rattle import compiler
    from frontends.rattle.suite import suite, prelude
    from r2r.antt_bridge import project

    out.mkdir(parents=True, exist_ok=False)
    items = suite()
    source = project([b for b, _ in items])
    table = compiler.rows(items)
    proofs = model_projections(items)
    work = out / "host"
    work.mkdir()
    (work / "folders.tsv").write_text(compiler.folders())
    (work / "headers.tsv").write_text(table)
    (work / "Scalars.antt").write_text(source)
    (work / "Elaborated.antt").write_text(proofs)
    # Reuse the existing host's exact build machinery, adding only a second
    # library to the host input. The compiler's extracted methods are unchanged.
    original = compiler.driver()
    compiler.driver = lambda: host_driver(original)
    compiler.compile_host(work)
    result = checked([work / "driver", "cache"], work / "host.log", cwd=work)
    require(f"Accepted {len(items)} headers and projection proofs" in result, "header count mismatch")
    names = ["bridge." + n for n in keys(items)]
    theorems = ["Results." + n + "_header" for n in keys(items)]
    core = upstream / "antt/target/release/antt-core"
    cmd = [core, "--kernel", "both", "--allow-native-ext", "nat,char,string", "--hashes",
           *(arg for n in theorems for arg in ("--show", n)), "cache"]
    log = checked(cmd, work / "kernel-audit.log", cwd=work)
    require("kernel: new" in log and "kernel: proved" in log and log.strip().endswith("passed")
            and log.count("axioms: none") == len(theorems)
            and all(f'of the statement of "{n}":' in log for n in theorems),
            "incomplete both-kernel header proof audit")
    hashes = kernel_hashes(log)
    # Bind each generated header as well as every scalar projection in the log.
    require(all("Bindings." + b.name in hashes for b, _ in items), "missing actual header identity")
    archive_audit = r2r / "evidence/contracts/elaboration.audit"
    archived = kernel_hashes(archive_audit.read_text())
    require(all(archived.get("Bindings." + b.name) == hashes["Bindings." + b.name]
                for b, _ in items), "original archived compiler-header identity mismatch")
    exported = export_scalars(source, out / "accepted", upstream)
    matched = bind_export(exported, names, hashes)
    lean = lean_comparison(items, exported, names, out / "accepted", a.lean)

    # Mutation 1: a well-typed changed compiler header, fixed projection proof.
    row = next(r for r in table.splitlines() if r.startswith("checks\t"))
    changed = replace_once(table, row, replace_once(row, "x < 1000", "x < 999"))
    (work / "headers.tsv").write_text(changed)
    negative_cache = "negative-cache"
    p = run([work / "driver", negative_cache], cwd=work)
    (work / "changed-header.log").write_text(p.stdout + p.stderr)
    require(p.returncode == 1 and "in `Results`" in p.stderr and "999" in p.stderr,
            "changed header was not rejected at projection proof")
    (work / "headers.tsv").write_text(table)
    (work / "changed-headers.tsv").write_text(changed)

    # Mutation 2: a separately valid AnTT library with a changed scalar body.
    # It must export successfully, then fail the kernel/export identity gate.
    bad_source = replace_once(source, "(x < 1000)", "(x < 999)")
    bad = export_scalars(bad_source, out / "changed-export", upstream)
    try:
        bind_export(bad, names, hashes)
    except BindingMismatch as exc:
        require(str(exc) == "kernel/export hash mismatch: bridge.checks_domain", str(exc))
        mismatch = str(exc)
    else:
        raise ValueError("changed scalar export was accepted")

    from compose import compose
    machine = compose(items, r2r, out, a.lean)
    report = {"rattle2rust": R2R_PIN, "rattle": RATTLE_PIN, "rv2lean": RV2LEAN_PIN,
              "prelude": prelude(), "functions": {b.name: m for b, m in items},
              "header_theorems": theorems, "kernels": ["new", "proved"],
              "header_axioms": [], "headers_sha256": digest(work / "headers.tsv"),
              "compiler_driver_sha256": digest(work / "driver.rs"),
              "host_proofs_sha256": digest(work / "Elaborated.antt"),
              "kernel_audit_sha256": digest(work / "kernel-audit.log"),
              "archived_header_audit_sha256": digest(archive_audit),
              "archived_header_hashes_match": True,
              "export_sha256": exported.digest, "scalar_content_hashes": matched,
              "header_content_hashes": {"Bindings." + b.name: hashes["Bindings." + b.name]
                                        for b, _ in items},
              "machine_composition": machine,
              "negative_controls": {"changed_header": digest(work / "changed-header.log"),
                                    "changed_export": bad.digest, "reason": mismatch}, **lean}
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(theorems)} direct compiler-header equivalences, {len(matched)} exact export items, "
          f"{len(lean['equivalences'])} Lean equivalences, "
          f"{sum(len(v['theorems']) for v in machine.values())} machine compositions, "
          "2 negative controls passed")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError) as e:
        print(f"elaborated contract bridge: {e}", file=sys.stderr)
        raise SystemExit(1)
