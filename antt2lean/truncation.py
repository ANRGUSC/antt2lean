"""Explicit quotient model of the pinned primitive propositional truncation.

This is a named interpretation, never an original inductive. Only the
nondependent fragment of the eliminator is supported. All its methods,
including the source coherence argument, are passed to the model.
"""
from .check import Candidate

FAMILY = "Prim.∥◌∥₁"
POINT = (FAMILY, "Prim.∣◌∣₁")
SQUASH = (FAMILY, "Prim.squash₁")
# Formation, constructors, eliminator and computation rules in one data message.
DIGEST = "241b14dca2efd470d5349e5888b4007fa027e4f9a3c4a99639009d0ebede6a33"

MODEL = Candidate("AnttQuotTrunc", """\
abbrev AnttQuotTrunc (A : Type u) : Type u := Quot (fun _ _ : A => True)
def anttTruncate {A : Type u} (a : A) : AnttQuotTrunc A := Quot.mk _ a
theorem anttSquash (A : Type u) (x y : AnttQuotTrunc A) : x = y :=
  Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => Quot.sound True.intro
def anttTruncRec (A : Type u) (B : Type v) (point : A → B)
    (squash : ∀ _ : AnttQuotTrunc A, ∀ x : B, ∀ _ : AnttQuotTrunc A, ∀ y : B, x = y)
    (t : AnttQuotTrunc A) : B :=
  Quot.lift point (fun a b _ => squash (anttTruncate a) (point a) (anttTruncate b) (point b)) t
theorem anttTruncBeta (A : Type u) (B : Type v) (point : A → B)
    (squash : ∀ _ : AnttQuotTrunc A, ∀ x : B, ∀ _ : AnttQuotTrunc A, ∀ y : B, x = y)
    (a : A) : anttTruncRec A B point squash (anttTruncate a) = point a := rfl
theorem anttTruncSquashBeta (A : Type u) (B : Type v) (point : A → B)
    (squash : ∀ _ : AnttQuotTrunc A, ∀ x : B, ∀ _ : AnttQuotTrunc A, ∀ y : B, x = y)
    (x y : AnttQuotTrunc A) :
    let f := anttTruncRec A B point squash
    congrArg f (anttSquash A x y) = squash x (f x) y (f y) := rfl
theorem anttTruncNonempty (A : Type u) : Nonempty (AnttQuotTrunc A) ↔ Nonempty A :=
  ⟨fun ⟨x⟩ => Quot.inductionOn x fun a => ⟨a⟩, fun ⟨a⟩ => ⟨anttTruncate a⟩⟩""",
    "interpretation", ("anttTruncate", "anttSquash", "anttTruncRec", "anttTruncBeta",
                       "anttTruncSquashBeta", "anttTruncNonempty"))


def validate(export, names, original_names):
    if FAMILY not in names or FAMILY in original_names:
        raise ValueError("select truncation as a named interpretation outside original_names")
    item = export.items[FAMILY]
    if (item.kind != 2 or item.name != FAMILY or item.digests() != [DIGEST]
            or item.mentions or export.assumptions[FAMILY]):
        raise ValueError("unexpected primitive truncation declaration")
