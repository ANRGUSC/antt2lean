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
open Lean in
elab "anttEndpoint%[" i:num "](" t:term ")" : term => do
 let expr ← Elab.Term.elabTerm t none
 let ty ← Meta.whnf (← Meta.inferType expr)
 if !ty.isAppOfArity ``Eq 3 then throwError "not a translated equality"
 let n := i.getNat
 if n == 0 then pure ty.getAppArgs[1]!
 else if n == 1 then pure ty.getAppArgs[2]!
 else throwError "not a path endpoint"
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
def charWidth (c : Char) : Nat :=
  let n := c.toNat
  if n < 128 then 1 else if n < 2048 then 2 else if n < 65536 then 3 else 4
def textLen : List Char → Nat
 | [] => 0
 | c :: cs => charWidth c + textLen cs
def textCompare : List Char → List Char → Ordering
 | [], [] => .eq
 | [], _ :: _ => .lt
 | _ :: _, [] => .gt
 | a :: as, b :: bs =>
   match compare a.toNat b.toNat with
   | .eq => textCompare as bs
   | order => order
def textAt (cs : List Char) (i : Nat) : Char :=
  match cs with
  | [] => Char.ofNat 0
  | c :: tail =>
    if i == 0 then c
    else if i < charWidth c then Char.ofNat 0
    else textAt tail (i - charWidth c)
def textSlice (cs : List Char) (lo hi : Nat) : List Char :=
  match cs with
  | [] => []
  | c :: tail =>
    let s := charWidth c
    if lo == 0 then
      if s ≤ hi then c :: textSlice tail 0 (hi - s) else []
    else textSlice tail (lo - s) (hi - s)
def textBegins : List Char → List Char → Bool
 | _, [] => true
 | [], _ :: _ => false
 | a :: as, b :: bs => a == b && textBegins as bs
def textFind (cs needle : List Char) : Nat :=
  if textBegins cs needle then 0 else
  match cs with
  | [] => 1
  | c :: tail => charWidth c + textFind tail needle
def TextPrefix (s t : List Char) : Type := PSigma (fun u : List Char => s ++ u = t)
def TextSuffix (s t : List Char) : Type := PSigma (fun u : List Char => u ++ s = t)
def textPrefixAppend (s t : List Char) : TextPrefix s (s ++ t) := ⟨t, rfl⟩
def textSuffixAppend (s t : List Char) : TextSuffix t (s ++ t) := ⟨s, rfl⟩
def textSuffixTrans (s t u : List Char) (p : TextSuffix s t) (q : TextSuffix t u) :
    TextSuffix s u :=
  ⟨q.1 ++ p.1, by rw [List.append_assoc, p.2, q.2]⟩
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
    additional_audits: tuple[str, ...] = ()

    def __post_init__(self):
        if not all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", n)
                   for n in (self.name, *self.additional_audits)):
            raise ValueError("invalid Lean identifier")


def render(rows):
    lines = HEADER.splitlines()
    lookup = {}
    for c in rows:
        audits = [f"#print axioms {n}" for n in (c.name, *c.additional_audits)]
        for line in c.code.splitlines() + audits:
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
                for declared in (c.name, *c.additional_audits):
                    name = "Antt." + declared
                    if name not in deps:
                        failed.setdefault(c.name, "missing axiom report: " + name)
                    elif set(deps[name]) - ALLOWED:
                        failed.setdefault(
                            c.name, "unapproved dependency of " + name + ": " + str(deps[name])
                        )
            kept = [c for c in rows if c.name not in failed]
            if len(kept) == len(rows):
                return source, deps, failed
            rows = kept
