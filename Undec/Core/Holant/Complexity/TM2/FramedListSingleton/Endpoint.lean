module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.FramedListSingleton.Run

/-!
# Standard endpoint for opaque singleton framing

The exact singleton-framing run is packaged as a linear-time standard-bit
program under every explicit element encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSingleton

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Displayed linear running-time polynomial. -/
noncomputable def singletonTimePolynomial :
    Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + 3

@[simp]
theorem singletonTimePolynomial_eval
    (inputSize : ℕ) :
    singletonTimePolynomial.eval inputSize =
      2 * inputSize + 3 := by
  simp [singletonTimePolynomial]

/-- Exact encoded length of a framed singleton. -/
@[simp]
theorem singleton_size
    {α : Type}
    (encoding : BitEncoding α)
    (value : α) :
    (outputEncoding encoding).size
        (singleton value) =
      2 * encoding.size value + 4 := by
  simp [outputEncoding, singleton,
    listBitEncoding_size,
    listEncodingTokenCount]
  omega

/-- Framed singleton construction has linear encoded-output growth. -/
theorem singleton_polynomialOutputSize
    {α : Type}
    (encoding : BitEncoding α) :
    PolynomialOutputSize
      (inputEncoding encoding)
      (outputEncoding encoding)
      (singleton : α → List α) := by
  refine ⟨4, 1, ?_⟩
  intro value
  change
    (outputEncoding encoding).size
        (singleton value) ≤
      4 * (encoding.size value + 1) ^ 1
  rw [singleton_size]
  simp only [pow_one]
  omega

/-- Explicit standard finite-machine witness for framed singleton
construction. -/
noncomputable def singletonPolytimeWitness
    {α : Type}
    (encoding : BitEncoding α) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding encoding).encode
      (outputEncoding encoding).encode
      (singleton : α → List α) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := singletonTimePolynomial
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    have run :=
      singleton_evalsInTime
        (encoding.encode value)
    convert run using 1
    · simp [inputEncoding]
    · rw [listBitEncoding_encode_eq_body]
      simp [singleton, framedListBody,
        framedListElement]
    · simp

/-- Framed singleton construction is polynomial-time under every explicit
element encoding. -/
theorem singleton_polytime
    {α : Type}
    (encoding : BitEncoding α) :
    PolytimeComputable
      (inputEncoding encoding)
      (outputEncoding encoding)
      (singleton : α → List α) :=
  ⟨singletonPolytimeWitness encoding⟩

end Undec.Core.Holant.Complexity.TM2FramedListSingleton
