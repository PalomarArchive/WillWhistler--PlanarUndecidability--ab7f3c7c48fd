module

public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase.Bounds

/-!
# Standard endpoint for framed-list select/erase

The finite machine, exact in-range/out-of-range runs, quadratic physical
bit-time bound, and affine output-size theorem are packaged here under
Undec.Core.Holant's standard polynomial-time interface.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Explicit standard-machine witness for optional selection paired with
same-position erasure on a self-delimiting semantic list. -/
noncomputable def selectErasePolytimeWitness
    {α : Type}
    (encoding : BitEncoding α) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding encoding).encode
      (outputEncoding encoding).encode
      selectEraseValues where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := selectEraseTimePolynomial
  outputsFun input := by
    unfold Turing.TM2OutputsInTime
    rcases input with ⟨index, values⟩
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((inputEncoding encoding).encode
              (index, values)).length
            selectEraseTimePolynomial)
        (selectErase_evalsInTime encoding index values)
        (by
          rw [selectEraseTimePolynomial_eval]
          simpa [BitEncoding.size] using
            selectEraseTime_le encoding index values)
    convert run using 1 <;> simp

/-- Bounded framed-list selection and erasure are polynomial-time under
every element encoding. -/
theorem selectErase_polytime
    {α : Type}
    (encoding : BitEncoding α) :
    PolytimeComputable
      (inputEncoding encoding)
      (outputEncoding encoding)
      selectEraseValues :=
  ⟨selectErasePolytimeWitness encoding⟩

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
