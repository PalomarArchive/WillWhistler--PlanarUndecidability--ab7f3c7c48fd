module

public import Undec.Core.Holant.Complexity.TM2.FramedListFirstIndex.Bounds

/-!
# Standard endpoint for framed-list first index

The finite scanner, exact raw-word correctness theorem, quadratic physical
bit-time bound, and encoded-output bound are packaged here under Undec.Core.Holant's
standard polynomial-time interface.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListFirstIndex

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Explicit standard-machine witness for first occurrence in a
self-delimiting list of raw words. -/
noncomputable def firstIndexPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      inputEncoding.encode
      outputEncoding.encode
      firstIndexWords where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := firstIndexTimePolynomial
  outputsFun input := by
    unfold Turing.TM2OutputsInTime
    rcases input with ⟨target, values⟩
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            (inputEncoding.encode
              (target, values)).length
            firstIndexTimePolynomial)
        (firstIndex_evalsInTime target values)
        (by
          rw [firstIndexTimePolynomial_eval]
          simpa [BitEncoding.size] using
            firstIndexTime_le target values)
    convert run using 1 <;> simp

/-- Raw-word first occurrence is polynomial-time. -/
theorem firstIndex_polytime :
    PolytimeComputable
      inputEncoding outputEncoding firstIndexWords :=
  ⟨firstIndexPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2FramedListFirstIndex
