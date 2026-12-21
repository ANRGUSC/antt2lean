"""Check the concrete number interfaces after the original replay succeeds."""

from antt2lean.check import audit, check_file
from antt2lean.translate import ident


def obligations():
    """Tie both translated structure values to Lean operations for every input."""
    for label, item in [("native", "native.Nat.Nativeℕ"), ("mathlib", "native.Nat.Mathlibℕ")]:
        n = ident(item)
        s = f"{n}.snd"
        yield label + "_zero", f": {s}.dzero = (0 : Nat) := rfl"
        for name, op in [("suc", "Nat.succ"), ("pred", "Nat.pred")]:
            yield label + "_" + name, f"(x : Nat) : {s}.{ident(name)} x = {op} x := rfl"
        for name, op in [("add", "+"), ("mul", "*"), ("sub", "-"),
                         ("div", "/"), ("mod", "%"), ("pow", "^")]:
            field = ident("◌" + op + "◌")
            yield label + "_" + name, f"(x y : Nat) : {s}.{field} x y = x {op} y := rfl"
        for op in ("min", "max"):
            yield label + "_" + op, f"(x y : Nat) : {s}.{ident(op)} x y = Nat.{op} x y := rfl"
        for name, rel, op in [("le", f"{s}.{ident('◌≤◌')}", "≤"),
                              ("lt", f"{ident('native.Laws.◌<◌')} {n}", "<")]:
            yield label + "_" + name, f"""(x y : Nat) : Nonempty ({rel} x y) ↔ x {op} y := by
  constructor
  · rintro ⟨h⟩
    exact h.down
  · intro h
    exact ⟨⟨h⟩⟩"""
        yield label + "_dvd", f"""(x y : Nat) :
    Nonempty ({ident('native.Laws.◌∣◌')} {n} x y) ↔ x ∣ y := by
  constructor
  · rintro ⟨h⟩
    exact h.down.down.elim fun p => ⟨p.fst, p.snd⟩
  · rintro ⟨z, hz⟩
    exact ⟨⟨⟨⟨⟨z, hz⟩⟩⟩⟩⟩"""


def check_concrete(out):
    path = out / "Concrete.lean"
    lines = [(out / "Translated.lean").read_text(), "namespace Antt.Concrete"]
    names = []
    for name, claim in obligations():
        lines.extend([f"theorem {name} {claim}", f"#print axioms {name}"])
        names.append("Antt.Concrete." + name)
    path.write_text("\n".join([*lines, "end Antt.Concrete", ""]))
    diagnostics = check_file(path, timeout=600)
    for diagnostic in diagnostics:
        if diagnostic["severity"] == "error":
            raise ValueError(diagnostic["data"])
    axioms = audit(diagnostics)
    if any(axioms.get(name) != [] for name in names):
        raise ValueError("concrete operation check lost an axiom-free audit")
    return names


def check_changed_subtraction(out):
    """Require the concrete subtraction theorem itself to reject an altered field."""
    from pathlib import Path
    from tempfile import TemporaryDirectory

    source = (out / "Concrete.lean").read_text().splitlines()
    prefix = "def " + ident("native.Nat.Nativeℕ") + " : "
    positions = [i for i, line in enumerate(source) if line.startswith(prefix)]
    if len(positions) != 1:
        raise ValueError("missing or ambiguous native structure")
    i = positions[0]
    expr = "peta0_0 - peta0_1"
    # Change both the nominal and structural rendering of the same field.
    if source[i].count(expr) != 2:
        raise ValueError("unexpected subtraction rendering")
    source[i] = source[i].replace(expr, "peta0_0 + peta0_1")
    expected = [n for n, line in enumerate(source, 1) if line.startswith("theorem native_sub ")]
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "ChangedSub.lean"
        path.write_text("\n".join(source) + "\n")
        errors = [d for d in check_file(path, timeout=600) if d["severity"] == "error"]
    if len(expected) != 1 or [d["pos"]["line"] for d in errors] != expected:
        raise ValueError("changed subtraction did not fail solely at the native_sub obligation")
    return "native_sub"
