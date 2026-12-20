"""Run Lean on isolated candidates and rebuild the accepted file from scratch."""

from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HEADER = """import Std
import Lean
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option linter.unusedVariables false
namespace Antt
universe u v
open Lean in
elab "anttProj%[" f:ident "](" t:term ")" : term => do
 let expr ← Elab.Term.elabTerm t none
 let ty ← Meta.whnf (← Meta.inferType expr)
 let field := f.getId.eraseMacroScopes
 if ty.isAppOf ``And && field == `fst then
   Meta.mkAppM ``And.left #[expr]
 else if ty.isAppOf ``And && field == `snd then
   Meta.mkAppM ``And.right #[expr]
 else
   Meta.mkProjection expr field
inductive AnttDec (A : Sort u) : Type u where
 | yes : A → AnttDec A
 | no : (A → False) → AnttDec A
def antDecRec {A : Sort u} {m : AnttDec A → Sort v}
    (y : ∀ x, m (.yes x)) (n : ∀ x, m (.no x)) : (d : AnttDec A) → m d
 | .yes x => y x
 | .no x => n x
def listRec {A : Type u} {m : List A → Sort v} (z : m []) (s : ∀ a l, m l → m (a :: l)) : (l : List A) → m l
 | [] => z
 | a :: l => s a l (listRec z s l)
def optRec {A : Type u} {m : Option A → Sort v} (z : m none) (s : ∀ a, m (some a)) : (b : Option A) → m b
 | none => z
 | some a => s a
def boolRec {m : Bool → Sort v} (f : m false) (t : m true) : (b : Bool) → m b
 | false => f
 | true => t
"""


@dataclass(frozen=True)
class Candidate:
    name: str
    code: str
    kind: str

    def __post_init__(self):
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", self.name):
            raise ValueError("invalid Lean identifier")


def render(rows):
    lines = HEADER.splitlines()
    lookup = {}
    for c in rows:
        for line in c.code.splitlines() + [f"#print axioms {c.name}"]:
            lines.append(line)
            lookup[len(lines)] = c.name
    return "\n".join([*lines, "end Antt", ""]), lookup


def check_file(path, lean="lean", timeout=180):
    result = subprocess.run(
        [lean, "-j2", "--json", str(path)],
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if result.returncode not in (0, 1):
        raise RuntimeError(f"Lean exited {result.returncode}: {result.stderr[:500]}")
    diags = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    failed = any(d["severity"] == "error" for d in diags)
    if failed != bool(result.returncode):
        raise RuntimeError("unexpected Lean process status: " + result.stderr[:500])
    return diags


def audit(diagnostics):
    out = {}
    for d in diagnostics:
        if d["severity"] != "information":
            continue
        msg = d["data"].strip()
        m = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            msg,
        )
        if m:
            out[m[1]] = sorted(x.strip() for x in (m[2] or "").split(",") if x.strip())
    return out


def screen(rows, lean="lean", timeout=180):
    """An erroneous declaration can poison later declarations. Recheck survivors."""
    if len({c.name for c in rows}) != len(rows):
        raise ValueError("duplicate Lean declaration")
    failed = {}
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Trial.lean"
        while True:
            source, lookup = render(rows)
            path.write_text(source)
            ds = check_file(path, lean, timeout)
            for d in ds:
                if d["severity"] == "error":
                    line = d["pos"]["line"]
                    if line not in lookup:
                        raise RuntimeError(d["data"])
                    failed.setdefault(lookup[line], d["data"][:400])
            deps = audit(ds)
            for c in rows:
                name = "Antt." + c.name
                if name not in deps:
                    failed.setdefault(c.name, "missing axiom report")
                elif set(deps[name]) - ALLOWED:
                    failed.setdefault(
                        c.name, "unapproved dependency: " + str(deps[name])
                    )
            kept = [c for c in rows if c.name not in failed]
            if len(kept) == len(rows):
                return source, deps, failed
            rows = kept
