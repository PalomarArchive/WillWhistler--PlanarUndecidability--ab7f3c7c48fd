module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.ProductSwap.Run

/-!
# Standard endpoint for opaque product exchange

The exact finite-machine run is packaged as a linear-time program under any
two explicit component encodings. Output-size growth is recorded separately
for structured composition.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductSwap

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Displayed linear running-time polynomial. -/
noncomputable def swapTimePolynomial :
    Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X + 2

@[simp]
theorem swapTimePolynomial_eval
    (inputSize : ℕ) :
    swapTimePolynomial.eval inputSize =
      3 * inputSize + 2 := by
  simp [swapTimePolynomial]

/-- The exact physical run fits the displayed public-input polynomial. -/
theorem swap_time_le
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second)
    (first : First)
    (second : Second) :
    3 * firstEncoding.size first +
          2 * secondEncoding.size second + 5 ≤
      swapTimePolynomial.eval
        ((inputEncoding firstEncoding
          secondEncoding).size (first, second)) := by
  rw [swapTimePolynomial_eval]
  simp only [inputEncoding, prodBitEncoding_size]
  omega

/-- Exchanged products have linear encoded-output growth. -/
theorem swap_polynomialOutputSize
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    PolynomialOutputSize
      (inputEncoding firstEncoding secondEncoding)
      (outputEncoding firstEncoding secondEncoding)
      (swap : First × Second → Second × First) := by
  refine ⟨2, 1, ?_⟩
  rintro ⟨first, second⟩
  change
    (outputEncoding firstEncoding secondEncoding).size
        (swap (first, second)) ≤
      2 *
        ((inputEncoding firstEncoding secondEncoding).size
          (first, second) + 1) ^ 1
  simp only [outputEncoding, inputEncoding, swap,
    prodBitEncoding_size, pow_one]
  omega

/-- Explicit standard finite-machine witness for opaque product exchange. -/
noncomputable def swapPolytimeWitness
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding
        firstEncoding secondEncoding).encode
      (outputEncoding
        firstEncoding secondEncoding).encode
      (swap : First × Second → Second × First) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := swapTimePolynomial
  outputsFun input := by
    rcases input with ⟨first, second⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          swapTimePolynomial.eval
            ((inputEncoding firstEncoding
              secondEncoding).encode
                (first, second)).length)
        (swap_evalsInTime
          (firstEncoding.encode first)
          (secondEncoding.encode second))
        (by
          simpa [BitEncoding.size] using
            swap_time_le firstEncoding secondEncoding
              first second)
    convert run using 1 <;>
      simp [inputEncoding, outputEncoding,
        swap, prodBitEncoding_encode]

/-- Opaque product exchange is polynomial-time under arbitrary explicit
component encodings. -/
theorem swap_polytime
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    PolytimeComputable
      (inputEncoding firstEncoding secondEncoding)
      (outputEncoding firstEncoding secondEncoding)
      (swap : First × Second → Second × First) :=
  ⟨swapPolytimeWitness firstEncoding secondEncoding⟩

end Undec.Core.Holant.Complexity.TM2ProductSwap
