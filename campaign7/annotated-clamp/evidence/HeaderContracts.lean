import Std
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
def dbridge_2e_clamp_5f_domain : (∀ (x0 : Nat) (x1 : Nat), Prop) := (fun x0 x1 => ((0 : Nat) < x1))
#print axioms dbridge_2e_clamp_5f_domain
def dbridge_2e_clamp_5f_relation : (∀ (x0 : Nat) (x1 : Nat) (x2 : Nat), Prop) := (fun x0 x1 x2 => ((x0 ≤ x2) ∧ (((@Eq Nat x0 x1) ↔ (x1 ≤ x2)) ∧ ((@Eq Nat x0 x2) ↔ (x2 ≤ x1)))))
#print axioms dbridge_2e_clamp_5f_relation
end Antt

-- Constructor names and arities are shared verbatim with Language.antt.
namespace Portable
inductive Number where
  | nLit (k : Nat)
  | nRef (i : Nat)
  | nPlus (a b : Number)
  | nMinus (a b : Number)
  | nTimes (a b : Number)
  | nDiv (a b : Number)
  | nRem (a b : Number)
  | nPick (i : Nat) (a b : Number)
open Number

inductive Flag where
  | bYes
  | bNo
  | bRef (i : Nat)
  | bNeg (a : Flag)
  | bSame (a b : Number)
  | bPick (test a b : Flag)
open Flag

inductive Formula where
  | pTop
  | pEqN (a b : Number)
  | pEqB (a b : Flag)
  | pLt (a b : Number)
  | pLe (a b : Number)
  | pBoth (a b : Formula)
  | pIff (a b : Formula)
open Formula

-- The computational equations below match the AnTT equations literally.
abbrev eqb (x y : Nat) : Bool := x == y
abbrev beq (x y : Bool) : Bool := x == y
abbrev ltb (x y : Nat) : Bool := decide (x < y)
abbrev leb (x y : Nat) : Bool := decide (x ≤ y)
abbrev not (b : Bool) : Bool := !b

def number (ns : Nat → Nat) (bs : Nat → Bool) : Number → Nat
  | nLit k => k
  | nRef i => ns i
  | nPlus a b => number ns bs a + number ns bs b
  | nMinus a b => number ns bs a - number ns bs b
  | nTimes a b => number ns bs a * number ns bs b
  | nDiv a b => number ns bs a / number ns bs b
  | nRem a b => number ns bs a % number ns bs b
  | nPick i a b => cond (bs i) (number ns bs a) (number ns bs b)

def flagValue (ns : Nat → Nat) (bs : Nat → Bool) : Flag → Bool
  | bYes => true
  | bNo => false
  | bRef i => bs i
  | bNeg a => not (flagValue ns bs a)
  | bSame a b => eqb (number ns bs a) (number ns bs b)
  | bPick t a b => cond (flagValue ns bs t) (flagValue ns bs a) (flagValue ns bs b)

def holds (ns : Nat → Nat) (bs : Nat → Bool) : Formula → Prop
  | pTop => True
  | pEqN a b => number ns bs a = number ns bs b
  | pEqB a b => flagValue ns bs a = flagValue ns bs b
  | pLt a b => number ns bs a < number ns bs b
  | pLe a b => number ns bs a ≤ number ns bs b
  | pBoth a b => holds ns bs a ∧ holds ns bs b
  | pIff a b => holds ns bs a ↔ holds ns bs b

inductive Mode where
  | partialRun
  | noPanic
  | totalRun

-- An obligation on a single observation, without a memory or scheduler model.
def outcome (m : Mode) (returned panicked : Prop) (post : Prop) : Prop :=
  match m with
  | .partialRun => returned → post
  | .noPanic => ¬panicked ∧ (returned → post)
  | .totalRun => returned ∧ ¬panicked ∧ post

theorem normalOutcome (m : Mode) (post : Prop) : outcome m True False post ↔ post := by
  cases m <;> simp [outcome]
end Portable
open Portable Portable.Number Portable.Flag Portable.Formula

namespace Portable
def accept (ns : Nat → Nat) (bs : Nat → Bool) : Formula → Bool
  | pTop => true
  | pEqN a b => eqb (number ns bs a) (number ns bs b)
  | pEqB a b => beq (flagValue ns bs a) (flagValue ns bs b)
  | pLt a b => ltb (number ns bs a) (number ns bs b)
  | pLe a b => leb (number ns bs a) (number ns bs b)
  | pBoth a b => accept ns bs a && accept ns bs b
  | pIff a b => beq (accept ns bs a) (accept ns bs b)

theorem reflects (ns : Nat → Nat) (bs : Nat → Bool) (p : Formula) :
    accept ns bs p = true ↔ holds ns bs p := by
  induction p with
  | pIff a b h k =>
    rw [accept, holds, ← h, ← k]
    cases accept ns bs a <;> cases accept ns bs b <;> decide
  | _ => simp_all [accept, holds, beq, eqb, ltb, leb]
end Portable
#print axioms Portable.reflects
#print axioms Portable.normalOutcome

namespace Portable
theorem flagDomain (n : Nat) : n < 2 ↔ ∃ b : Bool, b.toNat = n := by
  constructor
  · intro h
    have h' : n = 0 ∨ n = 1 := by omega
    rcases h' with h'|h'
    · exact ⟨false, h'.symm⟩
    · exact ⟨true, h'.symm⟩
  · rintro ⟨b,rfl⟩
    cases b <;> decide

theorem flagRoundTrip (b : Bool) : decide (b.toNat = 1) = b := by
  cases b <;> rfl
end Portable
#print axioms Portable.flagDomain
#print axioms Portable.flagRoundTrip

namespace Portable
/-- The only semantic assumptions for transporting the Boolean decision to a
second representation. No field mentions a formula or a whole contract. -/
structure ScalarModel where
  N : Type
  B : Type
  nat : Nat → N
  bit : Bool → B
  (plus minus times divide rem : N → N → N)
  (eq lt le : N → N → B)
  neg : B → B
  (same both : B → B → B)
  chooseN : B → N → N → N
  chooseB : B → B → B → B
  faithful : ∀ x y, bit x = bit y → x = y
  plus_ok : ∀ x y, plus (nat x) (nat y) = nat (x + y)
  minus_ok : ∀ x y, minus (nat x) (nat y) = nat (x - y)
  times_ok : ∀ x y, times (nat x) (nat y) = nat (x * y)
  divide_ok : ∀ x y, divide (nat x) (nat y) = nat (x / y)
  rem_ok : ∀ x y, rem (nat x) (nat y) = nat (x % y)
  eq_ok : ∀ x y, eq (nat x) (nat y) = bit (eqb x y)
  lt_ok : ∀ x y, lt (nat x) (nat y) = bit (ltb x y)
  le_ok : ∀ x y, le (nat x) (nat y) = bit (leb x y)
  neg_ok : ∀ x, neg (bit x) = bit (not x)
  same_ok : ∀ x y, same (bit x) (bit y) = bit (beq x y)
  both_ok : ∀ x y, both (bit x) (bit y) = bit (x && y)
  chooseN_ok : ∀ t x y, chooseN (bit t) (nat x) (nat y) = nat (cond t x y)
  chooseB_ok : ∀ t x y, chooseB (bit t) (bit x) (bit y) = bit (cond t x y)

namespace ScalarModel
-- A witness that the primitive laws are simultaneously satisfiable.
def standard : ScalarModel where
  N := Nat
  B := Bool
  nat := id
  bit := id
  plus := Nat.add
  minus := Nat.sub
  times := Nat.mul
  divide := Nat.div
  rem := Nat.mod
  eq := eqb
  lt := ltb
  le := leb
  neg := Portable.not
  same := beq
  both := Bool.and
  chooseN := cond
  chooseB := cond
  faithful := fun _ _ h => h
  plus_ok := fun _ _ => rfl
  minus_ok := fun _ _ => rfl
  times_ok := fun _ _ => rfl
  divide_ok := fun _ _ => rfl
  rem_ok := fun _ _ => rfl
  eq_ok := fun _ _ => rfl
  lt_ok := fun _ _ => rfl
  le_ok := fun _ _ => rfl
  neg_ok := fun _ => rfl
  same_ok := fun _ _ => rfl
  both_ok := fun _ _ => rfl
  chooseN_ok := fun _ _ _ => rfl
  chooseB_ok := fun _ _ _ => rfl

variable (m : ScalarModel) (ns : Nat → Nat) (bs : Nat → Bool)

def num : Number → m.N
  | nLit k => m.nat k
  | nRef i => m.nat (ns i)
  | nPlus a b => m.plus (num a) (num b)
  | nMinus a b => m.minus (num a) (num b)
  | nTimes a b => m.times (num a) (num b)
  | nDiv a b => m.divide (num a) (num b)
  | nRem a b => m.rem (num a) (num b)
  | nPick i a b => m.chooseN (m.bit (bs i)) (num a) (num b)

def flag : Flag → m.B
  | bYes => m.bit true
  | bNo => m.bit false
  | bRef i => m.bit (bs i)
  | bNeg a => m.neg (flag a)
  | bSame a b => m.eq (m.num ns bs a) (m.num ns bs b)
  | bPick t a b => m.chooseB (flag t) (flag a) (flag b)

def run : Formula → m.B
  | pTop => m.bit true
  | pEqN a b => m.eq (m.num ns bs a) (m.num ns bs b)
  | pEqB a b => m.same (m.flag ns bs a) (m.flag ns bs b)
  | pLt a b => m.lt (m.num ns bs a) (m.num ns bs b)
  | pLe a b => m.le (m.num ns bs a) (m.num ns bs b)
  | pBoth a b => m.both (run a) (run b)
  | pIff a b => m.same (run a) (run b)

theorem num_commutes (a : Number) : m.num ns bs a = m.nat (number ns bs a) := by
  induction a <;> simp_all [num, number, m.plus_ok, m.minus_ok, m.times_ok,
    m.divide_ok, m.rem_ok, m.chooseN_ok]

theorem flag_commutes (a : Flag) : m.flag ns bs a = m.bit (flagValue ns bs a) := by
  induction a <;> simp_all [flag, flagValue, num_commutes, m.eq_ok, m.neg_ok, m.chooseB_ok]

theorem commutes (p : Formula) : m.run ns bs p = m.bit (accept ns bs p) := by
  induction p <;> simp_all [run, accept, num_commutes, flag_commutes, m.eq_ok, m.lt_ok,
    m.le_ok, m.same_ok, m.both_ok]

theorem transport (p : Formula) : m.run ns bs p = m.bit true ↔ accept ns bs p = true := by
  rw [commutes]
  exact ⟨m.faithful _ _, congrArg m.bit⟩
end ScalarModel
end Portable
#print axioms Portable.ScalarModel.standard
#print axioms Portable.ScalarModel.transport

namespace Bridge
def clamp_domain_tree : Formula := (pLt (nLit 0) (nRef 2))
def clamp_domain (arg0 : Nat) (arg1 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) clamp_domain_tree = true
theorem clamp_domain_reflects (arg0 : Nat) (arg1 : Nat) :
    clamp_domain arg0 arg1 ↔ holds (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) clamp_domain_tree :=
  reflects _ _ _
def clamp_domain_model (m : ScalarModel) (arg0 : Nat) (arg1 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) clamp_domain_tree = m.bit true
theorem clamp_domain_transport (m : ScalarModel) (arg0 : Nat) (arg1 : Nat) :
    clamp_domain_model m arg0 arg1 ↔ clamp_domain arg0 arg1 :=
  m.transport _ _ _
#print axioms clamp_domain_transport
#print axioms clamp_domain_reflects

def clamp_relation_tree : Formula := (pBoth (pLe (nRef 0) (nRef 2)) (pBoth (pIff (pEqN (nRef 0) (nRef 1)) (pLe (nRef 1) (nRef 2))) (pIff (pEqN (nRef 0) (nRef 2)) (pLe (nRef 2) (nRef 1)))))
def clamp_relation (result : Nat) (arg0 : Nat) (arg1 : Nat) : Prop := accept (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (cond (index == 2) (arg1) (0)))) (fun index => false) clamp_relation_tree = true
theorem clamp_relation_reflects (result : Nat) (arg0 : Nat) (arg1 : Nat) :
    clamp_relation result arg0 arg1 ↔ holds (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (cond (index == 2) (arg1) (0)))) (fun index => false) clamp_relation_tree :=
  reflects _ _ _
def clamp_relation_model (m : ScalarModel) (result : Nat) (arg0 : Nat) (arg1 : Nat) : Prop :=
  m.run (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (cond (index == 2) (arg1) (0)))) (fun index => false) clamp_relation_tree = m.bit true
theorem clamp_relation_transport (m : ScalarModel) (result : Nat) (arg0 : Nat) (arg1 : Nat) :
    clamp_relation_model m result arg0 arg1 ↔ clamp_relation result arg0 arg1 :=
  m.transport _ _ _
#print axioms clamp_relation_transport
#print axioms clamp_relation_reflects

theorem clamp_domain_agrees : ∀ arg0 arg1, Antt.dbridge_2e_clamp_5f_domain arg0 arg1 ↔ clamp_domain arg0 arg1 := by
  intros
  rw [clamp_domain_reflects]
  simp [Antt.dbridge_2e_clamp_5f_domain, clamp_domain_tree, holds, number, flagValue, Portable.not, eqb]
#print axioms clamp_domain_agrees

theorem clamp_relation_agrees : ∀ result arg0 arg1, Antt.dbridge_2e_clamp_5f_relation result arg0 arg1 ↔ clamp_relation result arg0 arg1 := by
  intros
  rw [clamp_relation_reflects]
  simp [Antt.dbridge_2e_clamp_5f_relation, clamp_relation_tree, holds, number, flagValue, Portable.not, eqb]
#print axioms clamp_relation_agrees

end Bridge

namespace CompilerElaborated

def sourceDigest : String := "92ee72bfcb6f537005da025cbf5459c2b73e7549d8a28afc2f775a1572c2cc49"
def bodiesDigest : String := "cac7a2c0fa96f4a4d094069ed2ba8cfa80e3e508b6fdc7a2868882d967918002"
def functionId : String := "723838bb93a7f5b5"
def functionName : String := "rattle_preview::clamp"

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
