module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.ProductProjection.Run

/-!
# Standard endpoints for opaque product projections

The exact machines are packaged with uniform linear bounds for arbitrary
component encodings.  Neither projection decodes a component payload.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductProjection

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Displayed time polynomial for the first projection. -/
noncomputable def firstTimePolynomial : Polynomial ℕ :=
  Polynomial.C 4 * (Polynomial.X + 1)

/-- Displayed time polynomial for the second projection. -/
noncomputable def secondTimePolynomial : Polynomial ℕ :=
  Polynomial.C 3 * (Polynomial.X + 1)

@[simp]
theorem firstTimePolynomial_eval
    (inputSize : ℕ) :
    firstTimePolynomial.eval inputSize =
      4 * (inputSize + 1) := by
  simp [firstTimePolynomial]

@[simp]
theorem secondTimePolynomial_eval
    (inputSize : ℕ) :
    secondTimePolynomial.eval inputSize =
      3 * (inputSize + 1) := by
  simp [secondTimePolynomial]

theorem projectFirst_time_le
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second)
    (first : First)
    (second : Second) :
    3 * firstEncoding.size first +
          secondEncoding.size second + 3 ≤
      firstTimePolynomial.eval
        ((inputEncoding firstEncoding
          secondEncoding).size (first, second)) := by
  rw [firstTimePolynomial_eval]
  simp only [inputEncoding, prodBitEncoding_size]
  omega

theorem projectSecond_time_le
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second)
    (first : First)
    (second : Second) :
    2 * firstEncoding.size first +
          2 * secondEncoding.size second + 3 ≤
      secondTimePolynomial.eval
        ((inputEncoding firstEncoding
          secondEncoding).size (first, second)) := by
  rw [secondTimePolynomial_eval]
  simp only [inputEncoding, prodBitEncoding_size]
  omega

theorem projectFirst_polynomialOutputSize
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    PolynomialOutputSize
      (inputEncoding firstEncoding secondEncoding)
      firstEncoding
      (projectFirst : First × Second → First) := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨first, second⟩
  simp only [projectFirst, one_mul, pow_one,
    inputEncoding, prodBitEncoding_size]
  omega

theorem projectSecond_polynomialOutputSize
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    PolynomialOutputSize
      (inputEncoding firstEncoding secondEncoding)
      secondEncoding
      (projectSecond : First × Second → Second) := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨first, second⟩
  simp only [projectSecond, one_mul, pow_one,
    inputEncoding, prodBitEncoding_size]
  omega

noncomputable def projectFirstPolytimeWitness
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding firstEncoding secondEncoding).encode
      firstEncoding.encode
      (projectFirst : First × Second → First) where
  tm := firstMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := firstTimePolynomial
  outputsFun input := by
    rcases input with ⟨first, second⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          firstTimePolynomial.eval
            ((inputEncoding firstEncoding
              secondEncoding).encode
              (first, second)).length)
        (projectFirst_evalsInTime
          firstEncoding secondEncoding first second)
        (by
          simpa [BitEncoding.size] using
            projectFirst_time_le
              firstEncoding secondEncoding first second)
    convert run using 1 <;> simp

noncomputable def projectSecondPolytimeWitness
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding firstEncoding secondEncoding).encode
      secondEncoding.encode
      (projectSecond : First × Second → Second) where
  tm := secondMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := secondTimePolynomial
  outputsFun input := by
    rcases input with ⟨first, second⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          secondTimePolynomial.eval
            ((inputEncoding firstEncoding
              secondEncoding).encode
              (first, second)).length)
        (projectSecond_evalsInTime
          firstEncoding secondEncoding first second)
        (by
          simpa [BitEncoding.size] using
            projectSecond_time_le
              firstEncoding secondEncoding first second)
    convert run using 1 <;> simp

theorem projectFirst_polytime
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    PolytimeComputable
      (inputEncoding firstEncoding secondEncoding)
      firstEncoding
      (projectFirst : First × Second → First) :=
  ⟨projectFirstPolytimeWitness
    firstEncoding secondEncoding⟩

theorem projectSecond_polytime
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    PolytimeComputable
      (inputEncoding firstEncoding secondEncoding)
      secondEncoding
      (projectSecond : First × Second → Second) :=
  ⟨projectSecondPolytimeWitness
    firstEncoding secondEncoding⟩

end Undec.Core.Holant.Complexity.TM2ProductProjection
