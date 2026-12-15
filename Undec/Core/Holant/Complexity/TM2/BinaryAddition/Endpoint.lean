module

public import Undec.Core.Holant.Complexity.TM2.BinaryAddition.Bounds

/-!
# Standard raw-word binary-addition endpoint

This module packages the finite machine, exact run, linear time bound, and
output-size theorem into mathlib's standard polynomial-time TM2 endpoint.
It contains no new transition or arithmetic proof.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAddition

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Explicit standard-machine witness for raw-word addition with a fixed
incoming carry. -/
noncomputable def sumWordsPolytimeWitness
    (incomingCarry : Bool) :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).encode
      bitstringEncoding.encode
      (sumWords incomingCarry) where
  tm := machine incomingCarry
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 4 * Polynomial.X + 4
  outputsFun words := by
    rcases words with ⟨first, second⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((prodBitEncoding
                bitstringEncoding
                bitstringEncoding).encode
              (first, second)).length
            (4 * Polynomial.X + 4))
        (sumWords_evalsInTime
          incomingCarry first second)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            additionTime_le
              incomingCarry first second)
    convert run using 1 <;> simp

/-- Raw-word addition with a fixed incoming carry reaches Undec.Core.Holant's standard
polynomial-time endpoint. -/
theorem sumWords_polytime
    (incomingCarry : Bool) :
    PolytimeComputable
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      bitstringEncoding
      (sumWords incomingCarry) :=
  ⟨sumWordsPolytimeWitness incomingCarry⟩

end Undec.Core.Holant.Complexity.TM2BinaryAddition
