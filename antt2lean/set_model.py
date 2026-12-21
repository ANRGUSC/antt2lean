"""A universe-preserving model of paths for original-body replay.

The carrier is a subsingleton in Type u. This keeps path types usable as
arguments of exported type polymorphic definitions, including Prim.Dec.
It does not model univalence or general dependent cubical operations.
"""

from . import boundary, truncation
from .check import Candidate


PATHS = """\
structure AnttPath {A : Type u} (x y : A) : Type u where
  proof : x = y
theorem anttPathUnique {A : Type u} {x y : A} (p q : AnttPath x y) : p = q := by
  cases p
  cases q
  rfl
theorem anttPathReflect {A : Type u} (x y : A) : Nonempty (AnttPath x y) ↔ x = y :=
  ⟨fun ⟨p⟩ => p.proof, fun e => ⟨⟨e⟩⟩⟩
def anttPathTruncRec (A : Type u) (B : Type v) (point : A → B)
    (squash : ∀ _ : AnttQuotTrunc A, ∀ x : B, ∀ _ : AnttQuotTrunc A, ∀ y : B, AnttPath x y)
    (t : AnttQuotTrunc A) : B :=
  anttTruncRec A B point (fun a x b y => (squash a x b y).proof) t
theorem anttPathTruncBeta (A : Type u) (B : Type v) (point : A → B)
    (squash : ∀ _ : AnttQuotTrunc A, ∀ x : B, ∀ _ : AnttQuotTrunc A, ∀ y : B, AnttPath x y)
    (a : A) : anttPathTruncRec A B point squash (anttTruncate a) = point a := rfl
"""

MODEL = Candidate(truncation.MODEL.name, truncation.MODEL.code + "\n" + PATHS + boundary.LINES,
                  "interpretation", truncation.MODEL.additional_audits + boundary.AUDITS + (
                      "AnttPath", "anttPathUnique", "anttPathReflect",
                      "anttPathTruncRec", "anttPathTruncBeta"))
