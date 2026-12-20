/-- Any ordinary Lean type-equality proof at Bool is the reflexive one. -/
theorem castBoolLoop (p : Bool = Bool) : cast p true = true := by
  have same : p = (rfl : Bool = Bool) := Subsingleton.elim _ _
  rw [same] <;> rfl

/-- Hence interpreting AnTT's universe paths as ordinary Lean equality
    and its transport as cast cannot preserve the upstream UaNot reduction. -/
theorem castBoolLoopDoesNotFlip (p : Bool = Bool) : cast p true ≠ false := by
  rw [castBoolLoop p] <;> decide
