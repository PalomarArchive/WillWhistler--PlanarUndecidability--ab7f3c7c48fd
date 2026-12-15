module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.BooleanSelect.Run

/-!
# Standard endpoint for opaque Boolean selection

The exact true and false routes are packaged under every explicit payload
encoding. Running time is linear in the complete public input word, and the
selected output is no larger than that input.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BooleanSelect

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Displayed uniform linear running-time polynomial. -/
noncomputable def selectTimePolynomial :
    Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X

@[simp]
theorem selectTimePolynomial_eval
    (inputSize : ℕ) :
    selectTimePolynomial.eval inputSize =
      2 * inputSize := by
  simp [selectTimePolynomial]

/-- Boolean selection does not enlarge either opaque candidate. -/
theorem select_polynomialOutputSize
    {α : Type}
    (encoding : BitEncoding α) :
    PolynomialOutputSize
      (inputEncoding encoding)
      encoding
      (select : Bool × (α × α) → α) := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨condition, whenTrue, whenFalse⟩
  cases condition <;>
    simp [select, inputEncoding] <;>
    omega

/-- Explicit standard finite-machine witness for Boolean selection. -/
noncomputable def selectPolytimeWitness
    {α : Type}
    (encoding : BitEncoding α) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding encoding).encode
      encoding.encode
      (select : Bool × (α × α) → α) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := selectTimePolynomial
  outputsFun input := by
    rcases input with
      ⟨condition, whenTrue, whenFalse⟩
    unfold Turing.TM2OutputsInTime
    cases condition
    · have run :=
        EvalsToInTime.mono
          (secondBound :=
            selectTimePolynomial.eval
              ((inputEncoding encoding).encode
                (false, (whenTrue, whenFalse))).length)
          (selectFalse_evalsInTime
            (encoding.encode whenTrue)
            (encoding.encode whenFalse))
          (by
            rw [selectTimePolynomial_eval]
            simp [inputEncoding,
              prodBitEncoding_encode,
              productFirstFrame_length]
            omega)
      convert run using 1 <;>
        simp [inputEncoding, select,
          prodBitEncoding_encode,
          List.append_assoc]
    · have run :=
        EvalsToInTime.mono
          (secondBound :=
            selectTimePolynomial.eval
              ((inputEncoding encoding).encode
                (true, (whenTrue, whenFalse))).length)
          (selectTrue_evalsInTime
            (encoding.encode whenTrue)
            (encoding.encode whenFalse))
          (by
            rw [selectTimePolynomial_eval]
            simp [inputEncoding,
              prodBitEncoding_encode,
              productFirstFrame_length]
            omega)
      convert run using 1 <;>
        simp [inputEncoding, select,
          prodBitEncoding_encode,
          List.append_assoc]

/-- Boolean selection is polynomial-time under every explicit payload
encoding. -/
theorem select_polytime
    {α : Type}
    (encoding : BitEncoding α) :
    PolytimeComputable
      (inputEncoding encoding)
      encoding
      (select : Bool × (α × α) → α) :=
  ⟨selectPolytimeWitness encoding⟩

end Undec.Core.Holant.Complexity.TM2BooleanSelect
