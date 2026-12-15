module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.OptionDefault.Run

/-!
# Standard endpoint for encoded option defaulting

For each fixed default value, the finite host is linear-time in the tagged
option input.  The constant records the size of the fixed default word.
The `some` branch remains completely opaque to the element encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2OptionDefault

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Displayed uniform time polynomial for one fixed default word. -/
noncomputable def timePolynomial
    {α : Type}
    (encoding : BitEncoding α)
    (default : α) :
    Polynomial ℕ :=
  Polynomial.C (encoding.size default + 3) *
    (Polynomial.X + 1)

@[simp]
theorem timePolynomial_eval
    {α : Type}
    (encoding : BitEncoding α)
    (default : α)
    (inputSize : ℕ) :
    (timePolynomial encoding default).eval inputSize =
      (encoding.size default + 3) *
        (inputSize + 1) := by
  simp [timePolynomial]

theorem getD_time_le
    {α : Type}
    (encoding : BitEncoding α)
    (default : α)
    (value : Option α) :
    (match value with
      | none => encoding.size default + 2
      | some present =>
          2 * encoding.size present + 3) ≤
      (timePolynomial encoding default).eval
        ((optionBitEncoding encoding).size value) := by
  rw [timePolynomial_eval]
  cases value with
  | none =>
      simp only [optionBitEncoding_size_none]
      omega
  | some present =>
      simp only [optionBitEncoding_size_some]
      calc
        2 * encoding.size present + 3 ≤
            3 * (encoding.size present + 2) := by
          omega
        _ ≤
            (encoding.size default + 3) *
              (encoding.size present + 2) :=
          Nat.mul_le_mul_right _
            (by omega)

/-- Defaulting does not enlarge a present payload; an absent payload emits
only the fixed default word. -/
theorem getD_polynomialOutputSize
    {α : Type}
    (encoding : BitEncoding α)
    (default : α) :
    PolynomialOutputSize
      (optionBitEncoding encoding)
      encoding
      (getD default : Option α → α) := by
  refine ⟨encoding.size default + 1, 1, ?_⟩
  intro value
  cases value with
  | none =>
      simp only [getD, Option.getD_none,
        optionBitEncoding_size_none, pow_one]
      omega
  | some present =>
      simp only [getD, Option.getD_some,
        optionBitEncoding_size_some, pow_one]
      calc
        encoding.size present ≤
            1 * (encoding.size present + 2) := by
          omega
        _ ≤
            (encoding.size default + 1) *
              (encoding.size present + 2) :=
          Nat.mul_le_mul_right _
            (by omega)

/-- Explicit standard bit-machine witness for one fixed default value. -/
noncomputable def getDPolytimeWitness
    {α : Type}
    (encoding : BitEncoding α)
    (default : α) :
    Turing.TM2ComputableInPolyTime
      (optionBitEncoding encoding).encode
      encoding.encode
      (getD default : Option α → α) where
  tm := machine (encoding.encode default)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timePolynomial encoding default
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          (timePolynomial encoding default).eval
            ((optionBitEncoding encoding).encode
              value).length)
        (getD_evalsInTime encoding default value)
        (by
          change
            (match value with
              | none => encoding.size default + 2
              | some present =>
                  2 * encoding.size present + 3) ≤
              (timePolynomial encoding default).eval
                ((optionBitEncoding encoding).size value)
          exact getD_time_le encoding default value)
    convert run using 1 <;> simp

/-- Encoded option defaulting reaches the project's exact FP endpoint. -/
theorem getD_polytime
    {α : Type}
    (encoding : BitEncoding α)
    (default : α) :
    PolytimeComputable
      (optionBitEncoding encoding)
      encoding
      (getD default : Option α → α) :=
  ⟨getDPolytimeWitness encoding default⟩

end Undec.Core.Holant.Complexity.TM2OptionDefault
