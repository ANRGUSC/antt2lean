"""Compose predicate equivalences with pinned RV32IM/IMC certificate archives.

This checks machine-code *models for archived bytes*, not a new ELF build.
The archived certificates are pinned by the caller's Rattle2Rust revision.
"""
from hashlib import sha256
import json
from pathlib import Path

from antt2lean.check import ALLOWED, audit, check_file
from antt2lean.translate import ident


def code(items, target):
    lines = [f"namespace Campaign6_{target}", "open Machine.RiscV RV2Lean"]
    goals = []
    correct = "Correct" if target == "rv32im" else "C.Correct"
    for b, _ in items:
        n, c = b.name, b.contract
        outer = f"Archive_Cert_{n}_{target}"
        cert = f"{outer}.Cert_{n}_{target}"
        args = list(zip("xyz", c.inputs, strict=False))
        assert len(args) == len(c.inputs)
        values = [f"{a}.val" if t.value == "nat" else f"(decide ({a}.val = 1))" for a, t in args]
        flags = [a for a, t in args if t.value == "bool"]
        extra = " ".join(f"({a}Bit : {a}.val < 2)" for a in flags)
        vals = " ".join(values)
        ret = "v" if c.result.value == "nat" else "(decide (v = 1))"
        bound = "2^32" if c.result.value == "nat" else "2"
        domain = "Antt." + ident("bridge." + n + "_domain")
        relation = "Antt." + ident("bridge." + n + "_relation")
        input = [*(a + "Bit" for a in flags), "p"]
        in_value = "⟨" + ", ".join(input) + "⟩" if flags else "p"
        # The bridge side and the archived certificate side use independent
        # definitions of the same portable AST; Lean must reduce them to the
        # same predicate to typecheck input and relation below.
        lines.append(f"""theorem {n} (x y z : {outer}.WordR) (s : State) {extra}
    (pre : {domain} {vals}) :
    ∃ v, {correct} {cert}.image (enter {cert}.image.entry x.val y.val z.val s) v ∧
      v < {bound} ∧ {relation} {ret} {vals} := by
  have p := (Bridge.{n}_domain_agrees {vals}).mp pre
  have input : {cert}.inputDomain x y z := {in_value}
  obtain ⟨v, run, range, rel⟩ := {cert}.portableCorrect x y z s input
  exact ⟨v, run, range, (Bridge.{n}_relation_agrees {ret} {vals}).mpr rel⟩
#print axioms {n}
""")
        goals.append(f"Campaign6_{target}.{n}")
    lines.append(f"end Campaign6_{target}\n")
    return "\n".join(lines), goals


def compose(items, r2r, out, lean):
    from contracts.lean import LANGUAGE
    translated = (out / "accepted/Translated.lean").read_text()
    complete = (out / "accepted/Contracts.lean").read_text()
    # Strip only the one identical portable-language definition block. Keep the
    # literal translations and Lean bridge proofs from the accepted artifact.
    prefix = translated + "\n" + LANGUAGE.read_text() + "\n"
    if not complete.startswith(prefix + "namespace Bridge\n"):
        raise ValueError("unexpected accepted bridge layout")
    bridge = complete[len(prefix):]
    report = {}
    archive = r2r / "evidence/contracts"
    recorded = json.loads((archive / "lean.json").read_text())
    for target in ("rv32im", "rv32imc"):
        path = archive / (target + ".lean")
        src = path.read_text()
        source_hash = sha256(path.read_bytes()).hexdigest()
        if source_hash != recorded[target]["sha256"] or not src.startswith("import RV2Lean.Rules\n" + LANGUAGE.read_text()):
            raise ValueError("archive or portable-language drift " + target)
        rest = src.removeprefix("import RV2Lean.Rules\n")
        theorem_code, goals = code(items, target)
        dest = out / ("Composed-" + target + ".lean")
        dest.write_text("import RV2Lean.Rules\n" + translated + "\n" + rest + "\n" + bridge + "\n" + theorem_code)
        ds = check_file(dest, lean=lean, timeout=300)
        (out / ("composed-" + target + ".json")).write_text(json.dumps(ds, indent=2) + "\n")
        errors = [d["data"] for d in ds if d["severity"] == "error"]
        if errors:
            raise ValueError("machine composition failed: " + str(errors[:3]))
        deps = audit(ds)
        if any(g not in deps or set(deps[g]) - ALLOWED for g in goals):
            raise ValueError("missing theorem or unexpected composition axiom")
        report[target] = {"source_archive_sha256": source_hash,
                          "composed_sha256": sha256(dest.read_bytes()).hexdigest(),
                          "theorems": {g: deps[g] for g in goals}}
    return report
