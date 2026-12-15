module

public import Undec.Core.Holant.Complexity.TM2.FramedListAppend.Bounds

/-!
# Standard endpoint for framed-list append

The finite machine, exact run, affine time bound, and output-size theorem are
packaged here without adding a transition or asymptotic argument.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListAppend

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Explicit standard-machine witness for semantic list append under every
element encoding. -/
noncomputable def appendPolytimeWitness
    {α : Type}
    (encoding : BitEncoding α) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding encoding).encode
      (outputEncoding encoding).encode
      appendValues where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2 * Polynomial.X + 1
  outputsFun values := by
    rcases values with ⟨first, second⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((inputEncoding encoding).encode
              (first, second)).length
            (2 * Polynomial.X + 1))
        (append_evalsInTime
          encoding first second)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            appendTime_le
              encoding first second)
    convert run using 1 <;> simp [appendValues]

/-- Append of arbitrary self-delimiting semantic lists is polynomial-time
without inspecting element payloads. -/
theorem append_polytime
    {α : Type}
    (encoding : BitEncoding α) :
    PolytimeComputable
      (inputEncoding encoding)
      (outputEncoding encoding)
      appendValues :=
  ⟨appendPolytimeWitness encoding⟩

end Undec.Core.Holant.Complexity.TM2FramedListAppend
