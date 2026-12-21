-- Consume the translated witness instead of doing a fresh induction.
namespace FrameProof
open Antt

theorem eqOfSame {x y : dCount} (w : dSame x y) : x = y := by
  cases w
  rfl

theorem length_matches (n : dCount) (frame : dFrame n) :
    dobserved n frame = n :=
  eqOfSame (dlengthWitness n frame)

example : dobserved _ dpair = dCount.dnext (dCount.dnext dCount.dzero) := rfl

#print axioms FrameProof.length_matches
end FrameProof
