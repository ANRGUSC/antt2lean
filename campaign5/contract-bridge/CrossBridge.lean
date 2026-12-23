/- Checked against regenerated original AnTT export + Rattle2Rust's exact
   pinned Composition module, with the common Lean 4.37.1 toolchain. -/
import Proof
import Composition

namespace Campaign5CrossBridge
open Antt ContractBridge

def pre : dClause := .datom .dfirst
def postAtomFormula : dClause := .datom .dfirst
-- Repeated conjunction is equivalent to the single postcondition atom.
def post : dClause := .dboth postAtomFormula postAtomFormula

def preFact (a b : Campaign5.W) (_ : dAtom) : Prop := a = b
def preTruth (a b : Campaign5.W) (_ : dAtom) : dTruth :=
  boolTruth (decide (a = b))
def postFact (_ _ r : Campaign5.W) (_ : dAtom) : Prop := r = 0
def postTruth (_ _ r : Campaign5.W) (_ : dAtom) : dTruth :=
  boolTruth (decide (r = 0))

theorem preCorr (a b : Campaign5.W) (k : dAtom) :
    preTruth a b k = .dyes ↔ preFact a b k := by
  simp [preTruth, preFact, boolTruth_reflects]

theorem postCorr (a b r : Campaign5.W) (k : dAtom) :
    postTruth a b r k = .dyes ↔ postFact a b r k := by
  simp [postTruth, postFact, boolTruth_reflects]

/-- Source contract proof specialized to equal_sub's intended result.
    Conjunction consumes the actual translated AnTT idempotence witness. -/
theorem equal_sub_source_contract (a b : Campaign5.W)
    (h : devalClause (preTruth a b) pre = .dyes) :
    devalClause (postTruth a b (Campaign5.sourceEval [.wrapSub] a b)) post = .dyes := by
  change preTruth a b .dfirst = .dyes at h
  have eq : a = b := (preCorr a b .dfirst).mp h
  apply source_contract
  change postTruth a b (Campaign5.sourceEval [.wrapSub] a b) .dfirst = .dyes
  apply (postCorr a b (Campaign5.sourceEval [.wrapSub] a b) .dfirst).mpr
  exact Campaign5.equalSub_satisfies a b eq

/-- No free source/machine equality premise. The independent RV32 byte
    validator discharges it for every accepted linked ELF. -/
theorem equal_sub_elf_contract (elf : List Nat)
    (accepted : Campaign5.validateElf [.wrapSub] elf = true)
    (a b : Campaign5.W) (eq : a = b) :
    ∃ r, Campaign5.runElf elf a b = some r ∧ r = 0 := by
  have h := transport_contract_option
    (Campaign5.sourceEval [.wrapSub]) (Campaign5.runElf elf)
    pre post preTruth postTruth preFact postFact preCorr postCorr
    equal_sub_source_contract
    (fun a b _ => Campaign5.validated_elf_correct [.wrapSub] elf accepted a b)
    a b eq
  obtain ⟨r, run, proof⟩ := h
  exact ⟨r, run, proof.1⟩

-- The actual source and linked fixture are freshly built by cross_replay.py
-- directly from the pinned Rattle2Rust translation.
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
open Lean in
elab "fixture_equal_sub_elf" : term => do
  let data := (← IO.FS.readBinFile "equal_sub_rv32im.elf").data.toList
  Meta.mkListLit (mkConst ``Nat) (data.map (fun b => mkNatLit b.toNat))
def image : List Nat := fixture_equal_sub_elf
def sourceText : String := include_str "equal_sub.rt"

theorem actual_source_recognized : sourceText = Campaign5.equalSubText := by rfl

theorem actual_image_accepted : Campaign5.validateElf [.wrapSub] image = true := by
  rfl

theorem actual_equal_sub_contract (a b : Campaign5.W) (eq : a = b) :
    ∃ r, Campaign5.runElf image a b = some r ∧ r = 0 :=
  equal_sub_elf_contract image actual_image_accepted a b eq

#print axioms Campaign5CrossBridge.equal_sub_source_contract
#print axioms Campaign5CrossBridge.equal_sub_elf_contract
#print axioms Campaign5CrossBridge.actual_source_recognized
#print axioms Campaign5CrossBridge.actual_image_accepted
#print axioms Campaign5CrossBridge.actual_equal_sub_contract
end Campaign5CrossBridge
