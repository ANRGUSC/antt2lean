"""Prove compiler-elaborated contracts for the exact annotated clamp fixture.

This stage reads the same pinned source bytes as the compiler-MIR and ELF
workstreams. The *body* is intentionally not interpreted here; only the compiler's
real header clause builders, actual header fields, and matching scalar export.
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import sys

from antt2lean.check import ALLOWED, audit, check_file

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "campaign6_replay", HERE.parents[1] / "campaign6/elaborated-contracts/replay.py")
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
SOURCE_SHA = "92ee72bfcb6f537005da025cbf5459c2b73e7549d8a28afc2f775a1572c2cc49"
MIR_SHA = "cac7a2c0fa96f4a4d094069ed2ba8cfa80e3e508b6fdc7a2868882d967918002"
FUNCTION_ID = "723838bb93a7f5b5"
FUNCTION = "rattle_preview::clamp"
HEADER_SOURCE_END = "\n{\n    if x < limit {"


# Split OS-independent metadata from the actual typed header evidence. The
# source and MIR ID are corroborated by the integration workflow's decoder;
# they are not encoded in the isolated AnTT host's Binding name.
LEAN_APPEND = f"""
namespace CompilerElaborated

def sourceDigest : String := "{SOURCE_SHA}"
def bodiesDigest : String := "{MIR_SHA}"
def functionId : String := "{FUNCTION_ID}"
def functionName : String := "{FUNCTION}"

abbrev pre := Antt.dbridge_2e_clamp_5f_domain
abbrev post := Antt.dbridge_2e_clamp_5f_relation

/-- The actual translated projection, rather than a hand-selected equality atom. -/
theorem pre_iff (x limit : Nat) : pre x limit ↔ 0 < limit := Iff.rfl

theorem post_iff (v x limit : Nat) : post v x limit ↔
    v ≤ limit ∧ ((v = x ↔ x ≤ limit) ∧ (v = limit ↔ limit ≤ x)) := Iff.rfl

/-- Exact mathematical relation of the original clause for every candidate. -/
theorem post_characterizes (v x limit : Nat) : post v x limit ↔
    v = (if x < limit then x else limit) := by
  rw [post_iff]
  split <;> omega

theorem clamp_spec (x limit : Nat) : post (if x < limit then x else limit) x limit :=
  (post_characterizes _ x limit).mpr rfl

#print axioms pre_iff
#print axioms post_iff
#print axioms post_characterizes
#print axioms clamp_spec
end CompilerElaborated
"""

PACKED_PROOFS = """
-- Explicit ABI-shaped scalar data: parameters in source order, result separate.
pub clamp_signature : (ctx : Context) →
    ((function_of (choose ctx item_clamp tt)).signature.parameters ≡ [ unsigned u32, unsigned u32 ]) ×
    ((function_of (choose ctx item_clamp tt)).signature.result ≡ unsigned u32)
clamp_signature ctx = (refl, refl)

pub clamp_domain_packed : (ctx : Context) (regions : Regions) (call : ThisCall) (x limit : ℕ) →
  (clamp_stated ctx regions).Requires call (pair (scalar x) (pair (scalar limit) nil)) ↔ clamp_domain x limit
clamp_domain_packed ctx regions call x limit =
  clamp_domain_header ctx regions call (pair (scalar x) (pair (scalar limit) nil))

pub clamp_relation_packed : (ctx : Context) (regions : Regions) (call : ThisCall) (x limit v : ℕ) →
  (clamp_stated ctx regions).Ensures call (pair (scalar x) (pair (scalar limit) nil)) (scalar v) ↔ clamp_relation v x limit
clamp_relation_packed ctx regions call x limit v =
  clamp_relation_header ctx regions call (pair (scalar x) (pair (scalar limit) nil)) (scalar v)

pub clamp_effects : (ctx : Context) (regions : Regions) (call : ThisCall) (args : Model) →
    ((clamp_stated ctx regions).IsTotal call args ≡ Trivial) ×
    ((clamp_stated ctx regions).Allows call args panic ≡ Never)
clamp_effects ctx regions call args = (refl, refl)
"""


def bind_source(path):
    """Parse exact header bytes, not the function body in a different grammar."""
    from r2r.front import parse
    from frontends.rattle.contracts import elaborate
    base.require(base.digest(path) == SOURCE_SHA, "exact annotated source SHA mismatch")
    raw = path.read_text()
    base.require(raw.count(HEADER_SOURCE_END) == 1, "header end marker changed")
    header = raw.split(HEADER_SOURCE_END, 1)[0]
    # Existing scalar grammar rejects early return and non-scalar main. Feed
    # only the exact header to its signature/clause parser with a typed dummy
    # body. No theorem or evidence about the original function body uses it.
    (fn,) = parse(header + "\n{ x }\n")
    base.require(fn.name == "clamp" and fn.attrs == ["total"] and
                 list(fn.args.items()) == [("x", "u32"), ("limit", "u32")] and
                 fn.ret == "u32" and [k for k, _, _ in fn.clauses] == ["requires", "ensures"],
                 "unexpected original signature or clauses")
    binding = elaborate(fn, raw, "total")
    return binding, header


def verify_pins(upstream, r2r):
    for repo, pin in ((upstream, base.RATTLE_PIN), (r2r, base.R2R_PIN)):
        p = base.run(["git", "rev-parse", "HEAD"], cwd=repo)
        base.require(p.returncode == 0 and p.stdout.strip() == pin, "replay checkout pin mismatch")
        p = base.run(["git", "status", "--porcelain", "--untracked-files=normal"], cwd=repo)
        base.require(p.returncode == 0 and not p.stdout.strip(), f"modified pinned checkout {repo}")


def replay(source, upstream, r2r, out, lean):
    verify_pins(upstream, r2r)
    os.environ["RATTLE_DIR"] = str(upstream)
    sys.path.insert(0, str(r2r))
    from frontends.rattle import compiler
    from frontends.rattle.suite import prelude
    from r2r.antt_bridge import project

    b, header = bind_source(source)
    items = [(b, {})]
    source_scalars = project([b])
    names = ["bridge." + n for n in base.keys(items)]
    base.require(set(names) == {"bridge.clamp_domain", "bridge.clamp_relation"}, "bad scalar inventory")
    table = compiler.rows(items)
    proofs = base.model_projections(items) + PACKED_PROOFS
    out.mkdir(parents=True, exist_ok=False)
    work = out / "host"
    work.mkdir()
    (out / "source.rt").write_bytes(source.read_bytes())
    (out / "SelectedHeader.rt").write_text(header + "\n")
    (work / "folders.tsv").write_text(compiler.folders())
    (work / "headers.tsv").write_text(table)
    (work / "Scalars.antt").write_text(source_scalars)
    (work / "Elaborated.antt").write_text(proofs)
    original = compiler.driver()
    compiler.driver = lambda: base.host_driver(original)
    compiler.compile_host(work)
    log = base.checked([work / "driver", "cache"], work / "host.log", cwd=work)
    base.require("Accepted 1 headers and projection proofs" in log, "header count changed")
    theorems = [f"Results.clamp_{n}" for n in ("domain_header", "relation_header", "domain_packed",
                                              "relation_packed", "signature", "effects")]
    core = upstream / "antt/target/release/antt-core"
    cmd = [core, "--kernel", "both", "--allow-native-ext", "nat,char,string", "--hashes",
           *(arg for n in theorems for arg in ("--show", n)), "cache"]
    log = base.checked(cmd, work / "kernel-audit.log", cwd=work)
    base.require("kernel: new" in log and "kernel: proved" in log and log.strip().endswith("passed")
                 and log.count("axioms: none") == len(theorems)
                 and all(f'of the statement of "{n}":' in log for n in theorems),
                 "incomplete dual-kernel header proof audit")
    hashes = base.kernel_hashes(log)
    base.require("Bindings.clamp" in hashes, "missing actual header content identity")
    exported = base.export_scalars(source_scalars, out / "accepted", upstream)
    matched = base.bind_export(exported, names, hashes)
    compared = base.lean_comparison(items, exported, names, out / "accepted", lean)

    # Independent exact-value law: not just agreement with a portable AST.
    # This generated module is what the MIR/ELF proof will import directly.
    module = out / "HeaderContracts.lean"
    module.write_text((out / "accepted/Contracts.lean").read_text() + LEAN_APPEND)
    ds = check_file(module, lean=lean, timeout=300)
    (out / "header-lean.json").write_text(json.dumps(ds, indent=2) + "\n")
    errors = [d["data"] for d in ds if d["severity"] == "error"]
    base.require(not errors, str(errors[:4]))
    audits = audit(ds)
    goals = [f"CompilerElaborated.{n}" for n in ("pre_iff", "post_iff", "post_characterizes", "clamp_spec")]
    base.require(all(g in audits and not set(audits[g]) - ALLOWED for g in goals), "header proof axiom audit")
    # Compile exactly the checked source to an importable Lean module for the
    # integration workstream. Lean checks the module again, without a stub.
    base.checked([lean, "-o", "HeaderContracts.olean", "HeaderContracts.lean"], out / "module.log", cwd=out)

    # Negative 1: valid-but-changed header precondition against fixed export.
    changed = base.replace_once(table, "0 < limit", "1 < limit")
    (work / "headers.tsv").write_text(changed)
    p = base.run([work / "driver", "changed-cache"], cwd=work)
    (work / "changed-header.log").write_text(p.stdout + p.stderr)
    base.require(p.returncode == 1 and "in `Results`" in p.stderr and
                 "0 < number_of" in p.stderr and "1 < number_of" in p.stderr and
                 "right_of args" in p.stderr,
                 "changed real header did not reject at projection proof")
    (work / "headers.tsv").write_text(table)
    (work / "changed-headers.tsv").write_text(changed)
    # Negative 2: a different valid scalar relation cannot substitute for the
    # original kernel-checked projected relation, even if it can be exported.
    bad_source = base.replace_once(source_scalars, "(result ≤ limit)", "(result < limit)")
    bad = base.export_scalars(bad_source, out / "changed-export", upstream)
    try:
        base.bind_export(bad, names, hashes)
    except base.BindingMismatch as exc:
        base.require(str(exc) == "kernel/export hash mismatch: bridge.clamp_relation", str(exc))
        negative = str(exc)
    else:
        raise ValueError("altered scalar relation accepted")

    report = {"source_sha256": base.digest(source), "selected_header_sha256": base.digest(out / "SelectedHeader.rt"),
              "function": FUNCTION, "expected_mir_function_id": FUNCTION_ID, "expected_mir_sha256": MIR_SHA,
              "rattle": base.RATTLE_PIN, "rattle2rust_helper": base.R2R_PIN,
              "prelude": prelude(), "header": {"name": "Bindings.clamp", "content_hashes": hashes["Bindings.clamp"],
                                                  "proofs": theorems, "axioms": [], "kernels": ["new", "proved"]},
              "compiler_driver_sha256": base.digest(work / "driver.rs"),
              "header_input_sha256": base.digest(work / "headers.tsv"), "header_proofs_sha256": base.digest(work / "Elaborated.antt"),
              "kernel_audit_sha256": base.digest(work / "kernel-audit.log"), "export_sha256": exported.digest,
              "scalar_content_hashes": matched, "header_module_sha256": base.digest(module),
              "negative_controls": {"header_log_sha256": base.digest(work / "changed-header.log"),
                                    "changed_export_sha256": bad.digest, "identity_rejection": negative},
              "original_clause_laws": {g: audits[g] for g in goals}, **compared}
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(theorems)} compiler-header statements, {len(matched)} exact export items, "
          f"{len(compared['equivalences'])} Lean predicate equivalences, {len(goals)} original-clause laws, "
          "2 negative controls passed for exact annotated clamp")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, required=True)
    p.add_argument("--upstream", type=Path, required=True)
    p.add_argument("--rattle2rust", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--lean", default="lean")
    a = p.parse_args()
    replay(*(p.resolve() for p in (a.source, a.upstream, a.rattle2rust, a.out)), a.lean)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError) as exc:
        print(f"annotated clamp header bridge: {exc}", file=sys.stderr)
        raise SystemExit(1)
