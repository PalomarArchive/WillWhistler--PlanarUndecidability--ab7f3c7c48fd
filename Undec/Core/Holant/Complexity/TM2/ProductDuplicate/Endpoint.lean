module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.ProductDuplicate.Run

/-!
# Standard endpoint for opaque product duplication

The exact finite-machine run is packaged as a linear-time standard-bit
program under every explicit payload encoding. Output growth is linear and
is recorded independently for structured composition.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductDuplicate

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Displayed linear running-time polynomial. -/
noncomputable def duplicateTimePolynomial :
    Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X + 4

@[simp]
theorem duplicateTimePolynomial_eval
    (inputSize : ℕ) :
    duplicateTimePolynomial.eval inputSize =
      3 * inputSize + 4 := by
  simp [duplicateTimePolynomial]

/-- Exact encoded output length of opaque duplication. -/
@[simp]
theorem duplicate_size
    {α : Type}
    (encoding : BitEncoding α)
    (value : α) :
    (outputEncoding encoding).size
        (duplicate value) =
      3 * encoding.size value + 1 := by
  simp [outputEncoding, duplicate]
  omega

/-- Opaque duplication has linear encoded-output growth. -/
theorem duplicate_polynomialOutputSize
    {α : Type}
    (encoding : BitEncoding α) :
    PolynomialOutputSize
      (inputEncoding encoding)
      (outputEncoding encoding)
      (duplicate : α → α × α) := by
  refine ⟨3, 1, ?_⟩
  intro value
  change
    (outputEncoding encoding).size
        (duplicate value) ≤
      3 * (encoding.size value + 1) ^ 1
  rw [duplicate_size]
  simp only [pow_one]
  omega

/-- Explicit standard finite-machine witness for opaque duplication. -/
noncomputable def duplicatePolytimeWitness
    {α : Type}
    (encoding : BitEncoding α) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding encoding).encode
      (outputEncoding encoding).encode
      (duplicate : α → α × α) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := duplicateTimePolynomial
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    have run :=
      duplicate_evalsInTime (encoding.encode value)
    convert run using 1 <;>
      simp [inputEncoding, outputEncoding,
        duplicate, prodBitEncoding_encode]

/-- Opaque semantic duplication is polynomial-time under every explicit bit
encoding. -/
theorem duplicate_polytime
    {α : Type}
    (encoding : BitEncoding α) :
    PolytimeComputable
      (inputEncoding encoding)
      (outputEncoding encoding)
      (duplicate : α → α × α) :=
  ⟨duplicatePolytimeWitness encoding⟩

end Undec.Core.Holant.Complexity.TM2ProductDuplicate
