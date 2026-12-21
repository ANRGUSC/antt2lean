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
set_option inductive.autoPromoteIndices false
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
namespace Antt
universe u v
-- A set-level interpretation of propositional truncation. Nonempty keeps
-- the witness inaccessible computationally, and the lifts preserve Type u.
abbrev AnttTrunc (A : Type u) : Type u := ULift.{u, 0} (PLift (Nonempty A))
abbrev AnttMaps (A : Sort u) (B : Sort v) := PProd (A → B) (B → A)
-- PSigma would put (a : A) × (f a = g a) in the universe of A alone.
-- Keep the universe of the equality's carrier as well, as AnTT does.
structure AnttPathPair (A : Sort u) (B : A → Sort v) (f g : ∀ a, B a) :
    Sort (max 1 u v) where
  fst : A
  snd : f fst = g fst
theorem anttCongrArg {A : Sort u} {B : Sort v} {a b : A}
    (e : a = b) (f : A → B) : f a = f b := congrArg f e
def anttTransport {A : Sort u} {a b : A}
    (e : a = b) (f : A → Sort v) (x : f a) : f b := Eq.ndrec (motive := f) x e
theorem anttBranch {A : Sort u} {B : Sort v} {P : Prop}
    (f : (A → PLift P) → (B → PLift P) → PLift P)
    (l : A → P) (r : B → P) : P :=
  (f (fun x => PLift.up (l x)) (fun y => PLift.up (r y))).down
structure RowCell (label : String) (A : Sort u) (rest : A → Sort v) : Sort (max 1 u v) where
  value : A
  next : rest value
open Lean Elab Term Meta in
partial def makeRow (ty : Expr) (fields : Array (Name × Syntax)) (seen : List Name := []) : TermElabM Expr := do
 let t ← whnf ty
 if t.isAppOfArity ``RowCell 3 then
   let args := t.getAppArgs
   let .lit (.strVal label) := args[0]! | throwError "row label is not concrete"
   let n := Name.mkSimple label
   let some (_, stx) := fields.find? (fun (name, _) => name == n) | throwError "missing row field {n}"
   let x ← elabTermEnsuringType stx args[1]!
   let tail ← makeRow (mkApp args[2]! x) fields (n :: seen)
   pure <| mkAppN (.const ``RowCell.mk t.getAppFn.constLevels!) (args ++ #[x, tail])
 else if t.isConstOf ``PUnit && fields.size == seen.length then
   pure (.const ``PUnit.unit t.constLevels!)
 else
   throwError "not an exactly matching structural record"
syntax "anttRow%[" term ";" term,* "]" : term
open Lean Elab Term Meta in
elab_rules : term <= expected
 | `(anttRow%[$fallback; $fields,*]) => do
   let t ← whnf expected
   if t.isAppOfArity ``RowCell 3 then
     let kv ← fields.getElems.mapM fun field =>
       match field with
       | `(($name:str, $x:term)) => pure (Name.mkSimple name.getString, x.raw)
       | _ => throwError "invalid field syntax"
     makeRow expected kv
   else
     elabTermEnsuringType fallback expected
open Lean Meta in
partial def projectRow (expr : Expr) (name : Name) : MetaM Expr := do
 let ty ← whnf (← inferType expr)
 if ty.isAppOfArity ``RowCell 3 then
   let .lit (.strVal label) := ty.getAppArgs[0]! | throwError "row label is not concrete"
   if name == Name.mkSimple label then mkProjection expr `value
   else projectRow (← mkProjection expr `next) name
 else
   throwError "structural row has no field {name}"
syntax "anttPair%[" term "," term "]" : term
open Lean Elab Term Meta in
elab_rules : term <= expected
 | `(anttPair%[$a,$b]) => do
   let t ← whnf expected
   let body ← if t.isAppOf ``And then `(And.intro $a $b)
              else if t.isAppOf ``Iff then `(Iff.intro $a $b)
              else `({ fst := $a, snd := $b })
   elabTermEnsuringType body expected
open Lean in
elab "anttProj%[" f:ident "," raw:ident "](" t:term ")" : term => do
 let expr ← Elab.Term.elabTerm t none
 let ty ← Meta.whnf (← Meta.inferType expr)
 let field := f.getId.eraseMacroScopes
 if ty.isAppOfArity ``RowCell 3 then
   projectRow expr raw.getId.eraseMacroScopes
 else if ty.isAppOf ``And && field == `fst then
   Meta.mkAppM ``And.left #[expr]
 else if ty.isAppOf ``And && field == `snd then
   Meta.mkAppM ``And.right #[expr]
 else if ty.isAppOf ``Iff && field == `fst then
   Meta.mkAppM ``Iff.mp #[expr]
 else if ty.isAppOf ``Iff && field == `snd then
   Meta.mkAppM ``Iff.mpr #[expr]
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
universe w
theorem anttCongr₂ {A : Sort u} {B : Sort v} {C : Sort w}
    {a a' : A} {b b' : B} (p : a = a') (q : b = b') (f : A → B → C) :
    f a b = f a' b' := by cases p; cases q; rfl
def psumRec {A : Sort u} {B : Sort v} {m : PSum A B → Sort w}
    (l : ∀ a, m (.inl a)) (r : ∀ b, m (.inr b)) : (s : PSum A B) → m s
 | .inl a => l a
 | .inr b => r b
def natMaxSplit (a b : Nat) (G : Sort u)
    (le : a ≤ b → Nat.max a b = b → G) (lt : b < a → Nat.max a b = a → G) : G :=
  if h : a ≤ b then le h (if_pos h) else lt (Nat.lt_of_not_ge h) (if_neg h)
theorem natCompare (a b : Nat) :
    match compare a b with
    | .lt => a < b
    | .eq => a = b
    | .gt => b < a := by
  change match (if a < b then Ordering.lt else if a = b then .eq else .gt) with
    | .lt => a < b
    | .eq => a = b
    | .gt => b < a
  by_cases h : a < b
  · rw [if_pos h]; exact h
  · rw [if_neg h]
    by_cases e : a = b
    · rw [if_pos e]; exact e
    · rw [if_neg e]; exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (Ne.symm e)
theorem natCompareEq (a b : Nat) (p : compare a b = Ordering.eq) : a = b := by
  have h := natCompare a b
  rw [p] at h
  exact h
theorem natCompareLt (a b : Nat) (p : compare a b = Ordering.lt) : a < b := by
  have h := natCompare a b
  rw [p] at h
  exact h
theorem natCompareGt (a b : Nat) (p : compare a b = Ordering.gt) : b < a := by
  have h := natCompare a b
  rw [p] at h
  exact h
def natLeCases (a b : Nat) (G : Sort u) (le : a ≤ b → G) (lt : b < a → G) : G :=
 if h : a ≤ b then le h else lt (Nat.lt_of_not_ge h)
theorem natLeBy {a b c d : Nat} (p : a = c) (q : b = d) (h : c ≤ d) : a ≤ b :=
  p.symm ▸ q.symm ▸ h
-- AnTT's order is inductive data. Here it eliminates only into Prop.
theorem natLeRec (m : (n k : Nat) → n ≤ k → Prop)
    (z : (k : Nat) → m 0 k (Nat.zero_le k))
    (s : (n k : Nat) → (p : n ≤ k) → m n k p → m n.succ k.succ (Nat.succ_le_succ p)) :
    (n k : Nat) → (p : n ≤ k) → m n k p
  | 0, k, _ => z k
  | n+1, 0, p => False.elim (Nat.not_lt_zero n p)
  | n+1, k+1, p => s n k (Nat.le_of_succ_le_succ p) (natLeRec m z s n k (Nat.le_of_succ_le_succ p))
def orderingRec {m : Ordering → Sort u} (l : m .lt) (e : m .eq) (g : m .gt) :
    (o : Ordering) → m o
 | .lt => l
 | .eq => e
 | .gt => g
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
    if any("AnttNative." in c.code for c in rows):
        from .native_reductions import HEADER as native_header
        lines.extend(native_header.splitlines())
    if any("AnttLinear." in c.code for c in rows):
        from .linear import HEADER as linear_header
        lines.extend(linear_header.splitlines())
    lookup = {}
    for c in rows:
        audits = [f"#print axioms {n}" for n in (c.name, *c.additional_audits)]
        for line in c.code.splitlines() + audits:
            lines.append(line)
            lookup[len(lines)] = c.name
    return "\n".join([*lines, "end Antt", ""]), lookup


def check_file(path, lean="lean", timeout=180):
    result = subprocess.run(
        [lean, "-j2", "-s", "32768", "--json", str(path)],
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
