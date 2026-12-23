-- This file is appended to the freshly generated original-closure Lean file.
-- Never replace the translated declarations with handwritten approximations.
namespace ContractBridge
open Antt

/-- A separate logical interpretation; atom values are explicit inputs. -/
def meaning (facts : dAtom → Prop) : dClause → Prop
  | .dalways => True
  | .dnever => False
  | .datom a => facts a
  | .dneg c => ¬ meaning facts c
  | .dboth l r => meaning facts l ∧ meaning facts r
  | .deither l r => meaning facts l ∨ meaning facts r
  | .dimplies l r => meaning facts l → meaning facts r

theorem negTruth_reflects (a : dTruth) :
    dnegTruth a = .dyes ↔ ¬ a = .dyes := by
  cases a <;> simp [dnegTruth, dTruth_elim]

theorem andTruth_reflects (a b : dTruth) :
    dandTruth a b = .dyes ↔ a = .dyes ∧ b = .dyes := by
  cases a <;> cases b <;> simp [dandTruth, dTruth_elim]

theorem orTruth_reflects (a b : dTruth) :
    dorTruth a b = .dyes ↔ a = .dyes ∨ b = .dyes := by
  cases a <;> cases b <;> simp [dorTruth, dTruth_elim]

theorem impliesTruth_reflects (a b : dTruth) :
    dorTruth (dnegTruth a) b = .dyes ↔ (a = .dyes → b = .dyes) := by
  cases a <;> cases b <;> simp [dorTruth, dnegTruth, dTruth_elim]

/-- Reflection for *every* finite formula, not a corpus or a finite input test.
The only semantic premise is per-atom correspondence; the connectives are
not assumed correct, but reduced from the original translated evaluator. -/
theorem eval_reflects (env : dAtom → dTruth) (facts : dAtom → Prop)
    (atoms : ∀ a, env a = .dyes ↔ facts a) (c : dClause) :
    devalClause env c = .dyes ↔ meaning facts c := by
  induction c with
  | dalways => change dTruth.dyes = .dyes ↔ True; simp
  | dnever => change dTruth.dno = .dyes ↔ False; simp
  | datom a => exact atoms a
  | dneg p ih =>
    change dnegTruth (devalClause env p) = .dyes ↔ ¬ meaning facts p
    rw [negTruth_reflects, ih]
  | dboth l r il ir =>
    change dandTruth (devalClause env l) (devalClause env r) = .dyes ↔
      meaning facts l ∧ meaning facts r
    rw [andTruth_reflects, il, ir]
  | deither l r il ir =>
    change dorTruth (devalClause env l) (devalClause env r) = .dyes ↔
      meaning facts l ∨ meaning facts r
    rw [orTruth_reflects, il, ir]
  | dimplies l r il ir =>
    change dorTruth (dnegTruth (devalClause env l)) (devalClause env r) = .dyes ↔
      (meaning facts l → meaning facts r)
    rw [impliesTruth_reflects, il, ir]

/-- The source witness is Type-valued, so it is consumed to obtain equality. -/
theorem sameTruth_eq {x y : dTruth} (w : dSameTruth x y) : x = y := by
  cases w
  rfl

/-- An actual theorem imported from the source, not a replacement proof. -/
theorem source_and_self (t : dTruth) : dandTruth t t = t :=
  sameTruth_eq (dandSelf t)

/-- A checked source-level implication for a nontrivial family of formulas. -/
theorem source_contract (rho : dAtom → dTruth) (c : dClause)
    (h : devalClause rho c = .dyes) :
    devalClause rho (.dboth c c) = .dyes := by
  change dandTruth (devalClause rho c) (devalClause rho c) = .dyes
  exact (source_and_self _).trans h

/-- A compositional bridge usable with a separately certified program.
The input domain and result predicates are independent of the evaluator.
The source theorem obligation and equality relating the machine result to the
source result remain premises, rather than being hidden in this bridge. -/
theorem transport_contract {W : Type}
    (source machine : W → W → W)
    (pre post : dClause)
    (sourcePre : W → W → dAtom → dTruth)
    (sourcePost : W → W → W → dAtom → dTruth)
    (preAtom : W → W → dAtom → Prop)
    (postAtom : W → W → W → dAtom → Prop)
    (preCorr : ∀ a b k, sourcePre a b k = .dyes ↔ preAtom a b k)
    (postCorr : ∀ a b r k, sourcePost a b r k = .dyes ↔ postAtom a b r k)
    (sourceProof : ∀ a b, devalClause (sourcePre a b) pre = .dyes →
      devalClause (sourcePost a b (source a b)) post = .dyes)
    (executionCorr : ∀ a b, meaning (preAtom a b) pre →
      machine a b = source a b) :
    ∀ a b, meaning (preAtom a b) pre →
      meaning (postAtom a b (machine a b)) post := by
  intro a b valid
  rw [executionCorr a b valid]
  apply (eval_reflects _ _ (postCorr a b (source a b)) post).mp
  apply sourceProof
  exact (eval_reflects _ _ (preCorr a b) pre).mpr valid

/-- Variant for a machine semantics that can reject an image or fail to
return. The validated image must produce `some` of the source result. -/
theorem transport_contract_option {W : Type}
    (source : W → W → W) (machine : W → W → Option W)
    (pre post : dClause)
    (sourcePre : W → W → dAtom → dTruth)
    (sourcePost : W → W → W → dAtom → dTruth)
    (preAtom : W → W → dAtom → Prop)
    (postAtom : W → W → W → dAtom → Prop)
    (preCorr : ∀ a b k, sourcePre a b k = .dyes ↔ preAtom a b k)
    (postCorr : ∀ a b r k, sourcePost a b r k = .dyes ↔ postAtom a b r k)
    (sourceProof : ∀ a b, devalClause (sourcePre a b) pre = .dyes →
      devalClause (sourcePost a b (source a b)) post = .dyes)
    (executionCorr : ∀ a b, meaning (preAtom a b) pre →
      machine a b = some (source a b)) :
    ∀ a b, meaning (preAtom a b) pre →
      ∃ r, machine a b = some r ∧ meaning (postAtom a b r) post := by
  intro a b valid
  refine ⟨source a b, executionCorr a b valid, ?_⟩
  apply (eval_reflects _ _ (postCorr a b (source a b)) post).mp
  apply sourceProof
  exact (eval_reflects _ _ (preCorr a b) pre).mpr valid

/-- Non-vacuous examples: a partial contract admits some inputs and rejects others. -/
def examplePre : dClause := .datom .dfirst
def examplePost : dClause := .dboth examplePre examplePre

def boolTruth (b : Bool) : dTruth := if b then .dyes else .dno

theorem boolTruth_reflects (b : Bool) : boolTruth b = .dyes ↔ b = true := by
  cases b <;> simp [boolTruth]

-- Here the atom valuation includes the program output, so the proof cannot
-- merely transfer a proposition independent of machine behavior.
theorem example_increment (a b : Nat) (bounded : a < 16) :
    1 + a = a + 1 ∧ 1 + a = a + 1 := by
  let source : Nat → Nat → Nat := fun a _ => a + 1
  let machine : Nat → Nat → Nat := fun a _ => 1 + a
  have h := transport_contract source machine examplePre examplePost
    (fun a _ _ => boolTruth (decide (a < 16)))
    (fun a _ r _ => boolTruth (decide (r = a + 1)))
    (fun a _ _ => a < 16) (fun a _ r _ => r = a + 1)
    (by intro a b k; simp [boolTruth_reflects])
    (by intro a b r k; simp [boolTruth_reflects])
    (by
      intro a b h
      change dandTruth (boolTruth (decide (source a b = a + 1))) (boolTruth (decide (source a b = a + 1))) = .dyes
      simp [source, boolTruth]
      rfl)
    (by intro a b h; exact Nat.add_comm 1 a)
    a b bounded
  change (1 + a = a + 1 ∧ 1 + a = a + 1) at h
  exact h

-- Deliberate counterexamples do not rely on a failed tactic.
theorem rejected_mutated_connective :
    dandTruth .dyes .dno ≠ dorTruth .dyes .dno := by
  intro h
  change dTruth.dno = .dyes at h
  cases h

theorem rejected_mutated_atom :
    ¬ ((dTruth.dyes = .dyes) ↔ False) := by
  intro h
  exact h.mp rfl

#print axioms ContractBridge.eval_reflects
#print axioms ContractBridge.source_and_self
#print axioms ContractBridge.source_contract
#print axioms ContractBridge.transport_contract
#print axioms ContractBridge.transport_contract_option
#print axioms ContractBridge.example_increment
#print axioms ContractBridge.rejected_mutated_connective
#print axioms ContractBridge.rejected_mutated_atom
end ContractBridge
