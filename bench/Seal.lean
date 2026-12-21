/- The permission fragment used by the seal benchmark. Giving every symbol the
   value True preserves the orders imposed at declaration time. A sealed object
   is represented by a value and its conditional equation, for any Sort. -/
namespace SealAudit
set_option autoImplicit false

inductive Face where
  | top
  | atom (index : Nat)
  | meet (left right : Face)

def Holds (ρ : Nat → Prop) : Face → Prop
  | .top => True
  | .atom i => ρ i
  | .meet p q => Holds ρ p ∧ Holds ρ q

def opened (_ : Nat) := True

theorem total (φ : Face) : Holds opened φ := by
  induction φ with
  | top => exact True.intro
  | atom _ => exact True.intro
  | meet _ _ a b => exact ⟨a, b⟩

def Respects (ρ : Nat → Prop) (index : Nat) (bound : Face) : Prop :=
  ρ index → Holds ρ bound

theorem preserves (i : Nat) (φ : Face) : Respects opened i φ :=
  fun _ => total φ

universe u

/-- The body can depend on evidence of an earlier permission. -/
def Sealed {A : Sort u} (ρ : Nat → Prop) (i : Nat) (φ : Face)
    (allow : Respects ρ i φ) (value : A) (body : Holds ρ φ → A) : Prop :=
  ∀ h : ρ i, value = body (allow h)

/-- Opening makes the original conditional equation characterize the value
    uniquely. Includes shared permissions as well as fresh, bounded ones. -/
theorem opening {A : Sort u} (i : Nat) (φ : Face)
    (value : A) (body : Holds opened φ → A) :
    Sealed opened i φ (preserves i φ) value body ↔ value = body (total φ) :=
  ⟨fun holds => holds True.intro, fun eq _ => eq⟩

/-- A translated, unguarded body witnesses the opened conditional equation. -/
theorem link {A : Sort u} (i : Nat) (bound : Face) (value body : A) (eq : value = body) :
    Sealed opened i bound (preserves i bound) value (fun _ => body) :=
  (opening i bound value (fun _ => body)).mpr eq

#print axioms opening
#print axioms link
end SealAudit
