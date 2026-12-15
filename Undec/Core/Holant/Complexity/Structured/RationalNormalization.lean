module

public import Undec.Core.Holant.Complexity.Structured.NaturalGcd
public import Undec.Core.Holant.Complexity.Structured.RawRational
public import Mathlib.Tactic

/-!
# Canonical rational normalization

The natural gcd and quotient-remainder programs allow an integer numerator
and natural denominator to be reduced to the unique canonical rational
encoding. The zero-denominator convention agrees with `mkRat`.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

local notation "rawRationalEncoding" =>
  prodBitEncoding intBitEncoding natBitEncoding

/-- Divide the magnitude while retaining the integer's sign. This is
truncating division; when the divisor divides the magnitude it equals
integer Euclidean division. -/
def signedNatQuotient (numerator : ℤ) (divisor : ℕ) : ℤ :=
  let signed := integerSignedMagnitude numerator
  integerOfSignedMagnitude
    (signed.1, signed.2 / divisor)

/-- A standard TM2 computes signed magnitude quotient. -/
noncomputable def signedNatQuotientProgram :
    Program (ℤ × ℕ) ℤ
      rawRationalEncoding intBitEncoding := by
  let numerator :=
    projectFirst intBitEncoding natBitEncoding
  let divisor :=
    projectSecond intBitEncoding natBitEncoding
  let signed :=
    integerSignedMagnitudeProgram.comp numerator
  let sign :=
    (projectFirst boolBitEncoding natBitEncoding).comp
      signed
  let magnitude :=
    (projectSecond boolBitEncoding natBitEncoding).comp
      signed
  let quotient :=
    (projectFirst natBitEncoding natBitEncoding).comp
      (naturalDivMod.comp
        (magnitude.fanout divisor))
  exact
    (integerOfSignedMagnitudeProgram.comp
      (sign.fanout quotient)).transport
        (fun input =>
          signedNatQuotient input.1 input.2)
        (by rintro ⟨numerator, divisor⟩; rfl)

@[simp] theorem signedNatQuotientProgram_run
    (numerator : ℤ) (divisor : ℕ) :
    signedNatQuotientProgram.run
      (numerator, divisor) =
        signedNatQuotient numerator divisor :=
  rfl

theorem signedNatQuotient_eq_ediv_of_dvd
    (numerator : ℤ) (divisor : ℕ)
    (hdivides : divisor ∣ numerator.natAbs) :
    signedNatQuotient numerator divisor =
      numerator / (divisor : ℤ) := by
  cases numerator with
  | ofNat magnitude =>
      change integerOfSignedMagnitude
          (false, magnitude / divisor) =
        (magnitude : ℤ) / (divisor : ℤ)
      simp
  | negSucc magnitude =>
      have hcast :
          (divisor : ℤ) ∣
            ((magnitude + 1 : ℕ) : ℤ) := by
        exact_mod_cast hdivides
      simp only [signedNatQuotient,
        integerSignedMagnitude_negSucc,
        integerOfSignedMagnitude_true]
      rw [show Int.negSucc magnitude =
          -((magnitude + 1 : ℕ) : ℤ) by
            simp [Int.negSucc_eq]]
      rw [Int.neg_ediv_of_dvd hcast]
      simp

@[simp] theorem integerSignedMagnitude_magnitude
    (value : ℤ) :
    (integerSignedMagnitude value).2 =
      value.natAbs := by
  cases value <;> rfl

/-- The canonical numerator-denominator pair, with `mkRat`'s zero
denominator convention. -/
def rawRationalCanonicalParts
    (input : ℤ × ℕ) : ℤ × ℕ :=
  if input.2 = 0 then (0, 1)
  else
    let divisor :=
      Nat.gcd
        (integerSignedMagnitude input.1).2
        input.2
    (signedNatQuotient input.1 divisor,
      input.2 / divisor)

/-- A standard TM2 reduces a raw integer-natural fraction pair. -/
noncomputable def rawRationalCanonicalPartsProgram :
    Program (ℤ × ℕ) (ℤ × ℕ)
      rawRationalEncoding rawRationalEncoding := by
  let numerator :=
    projectFirst intBitEncoding natBitEncoding
  let denominator :=
    projectSecond intBitEncoding natBitEncoding
  let signed :=
    integerSignedMagnitudeProgram.comp numerator
  let magnitude :=
    (projectSecond boolBitEncoding natBitEncoding).comp
      signed
  let divisor :=
    naturalGcd.comp
      (magnitude.fanout denominator)
  let numeratorQuotient :=
    signedNatQuotientProgram.comp
      (numerator.fanout divisor)
  let denominatorQuotient :=
    (projectFirst natBitEncoding natBitEncoding).comp
      (naturalDivMod.comp
        (denominator.fanout divisor))
  let reduced :=
    numeratorQuotient.fanout denominatorQuotient
  let zero :=
    constant rawRationalEncoding natBitEncoding 0
  let denominatorIsZero :=
    equal.comp (denominator.fanout zero)
  let zeroPair :=
    constant rawRationalEncoding
      rawRationalEncoding (0, 1)
  exact
    ((selectByBool rawRationalEncoding).comp
      (denominatorIsZero.fanout
        (zeroPair.fanout reduced))).transport
          rawRationalCanonicalParts
          (by
            rintro ⟨n, d⟩
            by_cases hzero : d = 0
            · simp [rawRationalCanonicalParts,
                hzero, denominator,
                denominatorIsZero, zero,
                zeroPair, reduced]
            · simp [rawRationalCanonicalParts,
                hzero, numerator, denominator,
                signed, magnitude, divisor,
                numeratorQuotient,
                denominatorQuotient, reduced,
                denominatorIsZero, zero,
                zeroPair])

@[simp] theorem rawRationalCanonicalPartsProgram_run
    (input : ℤ × ℕ) :
    rawRationalCanonicalPartsProgram.run input =
      rawRationalCanonicalParts input :=
  rfl

/-- The produced pair is literally the canonical representation of
`mkRat` for all raw pairs. -/
theorem rawRationalCanonicalParts_correct
    (numerator : ℤ) (denominator : ℕ) :
    rawRationalCanonicalParts
        (numerator, denominator) =
      ((mkRat numerator denominator).num,
        (mkRat numerator denominator).den) := by
  by_cases hzero : denominator = 0
  · subst denominator
    simp [rawRationalCanonicalParts, mkRat]
  · have hdivides :
        Nat.gcd numerator.natAbs denominator ∣
          numerator.natAbs :=
      Nat.gcd_dvd_left _ _
    simp only [rawRationalCanonicalParts,
      integerSignedMagnitude_magnitude,
      ite_eq_right hzero]
    rw [signedNatQuotient_eq_ediv_of_dvd
      numerator (Nat.gcd numerator.natAbs denominator)
      hdivides]
    simp [Rat.num_mkRat, Rat.den_mkRat,
      hzero, Nat.gcd_comm]

/-- Canonical rational construction is polynomial-time in the encoded
raw numerator and denominator, including a zero denominator. -/
noncomputable def rationalNormalize :
    Program (ℤ × ℕ) ℚ
      rawRationalEncoding ratBitEncoding where
  run := fun input => mkRat input.1 input.2
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (id : ℤ × ℕ → ℤ × ℕ)
      (fun input => mkRat input.1 input.2)
      (by intro input; rfl)
      (by
        rintro ⟨numerator, denominator⟩
        rw [rawRationalCanonicalPartsProgram_run,
          rawRationalCanonicalParts_correct]
        rfl)
      rawRationalCanonicalPartsProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (id : ℤ × ℕ → ℤ × ℕ)
      (fun input => mkRat input.1 input.2)
      (by intro input; rfl)
      (by
        rintro ⟨numerator, denominator⟩
        rw [rawRationalCanonicalPartsProgram_run,
          rawRationalCanonicalParts_correct]
        rfl)
      rawRationalCanonicalPartsProgram.polytime

@[simp] theorem rationalNormalize_run
    (numerator : ℤ) (denominator : ℕ) :
    rationalNormalize.run
      (numerator, denominator) =
        mkRat numerator denominator :=
  rfl

/-- Exact canonical rational addition with a standard TM2 certificate. -/
noncomputable def rationalAddition :
    Program (ℚ × ℚ) ℚ
      (prodBitEncoding ratBitEncoding ratBitEncoding)
      ratBitEncoding :=
  (rationalNormalize.comp
    rationalRawAddition).transport
      (fun input => input.1 + input.2)
      (by
        rintro ⟨first, second⟩
        simp only [Program.comp_run]
        rw [rationalNormalize_run,
          ← Rat.divInt_ofNat]
        exact rationalRawAddition_value first second)

@[simp] theorem rationalAddition_run
    (first second : ℚ) :
    rationalAddition.run (first, second) =
      first + second :=
  rfl

/-- Exact canonical rational multiplication with a standard TM2
certificate. -/
noncomputable def rationalMultiplication :
    Program (ℚ × ℚ) ℚ
      (prodBitEncoding ratBitEncoding ratBitEncoding)
      ratBitEncoding :=
  (rationalNormalize.comp
    rationalRawMultiplication).transport
      (fun input => input.1 * input.2)
      (by
        rintro ⟨first, second⟩
        simp only [Program.comp_run]
        rw [rationalNormalize_run,
          ← Rat.divInt_ofNat]
        exact rationalRawMultiplication_value first second)

@[simp] theorem rationalMultiplication_run
    (first second : ℚ) :
    rationalMultiplication.run (first, second) =
      first * second :=
  rfl

/-- Canonical rational negation follows from multiplication by `-1`. -/
noncomputable def rationalNegation :
    Program ℚ ℚ ratBitEncoding ratBitEncoding :=
  (rationalMultiplication.comp
    ((Program.identity ratBitEncoding).fanout
      (constant ratBitEncoding ratBitEncoding (-1)))).transport
        (fun value => -value)
        (by intro value; simp)

@[simp] theorem rationalNegation_run (value : ℚ) :
    rationalNegation.run value = -value :=
  rfl

/-- Canonical rational subtraction follows from addition and negation. -/
noncomputable def rationalSubtraction :
    Program (ℚ × ℚ) ℚ
      (prodBitEncoding ratBitEncoding ratBitEncoding)
      ratBitEncoding := by
  let first := projectFirst ratBitEncoding ratBitEncoding
  let second := projectSecond ratBitEncoding ratBitEncoding
  exact
    (rationalAddition.comp
      (first.fanout
        (rationalNegation.comp second))).transport
          (fun input => input.1 - input.2)
          (by rintro ⟨left, right⟩;
              simp [first, second, sub_eq_add_neg])

@[simp] theorem rationalSubtraction_run
    (first second : ℚ) :
    rationalSubtraction.run (first, second) =
      first - second :=
  rfl

/-- A raw reciprocal swaps the denominator with the numerator's
absolute magnitude and transfers the numerator's sign. -/
noncomputable def rationalRawInverse :
    Program ℚ (ℤ × ℕ)
      ratBitEncoding rawRationalEncoding := by
  let numerator :=
    (projectFirst intBitEncoding natBitEncoding).comp
      rationalPartsProgram
  let denominator :=
    (projectSecond intBitEncoding natBitEncoding).comp
      rationalPartsProgram
  let signed :=
    integerSignedMagnitudeProgram.comp numerator
  let sign :=
    (projectFirst boolBitEncoding natBitEncoding).comp
      signed
  let magnitude :=
    (projectSecond boolBitEncoding natBitEncoding).comp
      signed
  let signedDenominator :=
    integerOfSignedMagnitudeProgram.comp
      (sign.fanout denominator)
  exact
    (signedDenominator.fanout magnitude).transport
      (fun value =>
        (integerOfSignedMagnitude
            ((integerSignedMagnitude value.num).1,
              value.den),
          (integerSignedMagnitude value.num).2))
      (by intro value; rfl)

private theorem rawInverse_value
    (numerator : ℤ) (denominator : ℕ) :
    mkRat
        (integerOfSignedMagnitude
          ((integerSignedMagnitude numerator).1,
            denominator))
        (integerSignedMagnitude numerator).2 =
      Rat.divInt (denominator : ℤ) numerator := by
  cases numerator with
  | ofNat magnitude =>
      rfl
  | negSucc magnitude =>
      have h :
          mkRat (-(denominator : ℤ))
              (magnitude + 1) =
            Rat.divInt (denominator : ℤ)
              (Int.negSucc magnitude) := by
        rw [show Int.negSucc magnitude =
            -((magnitude + 1 : ℕ) : ℤ) by
              simp [Int.negSucc_eq]]
        rw [Rat.divInt_neg, Rat.divInt_ofNat]
      simpa only [integerSignedMagnitude_negSucc,
        integerOfSignedMagnitude_true] using h

/-- Canonical rational inversion, including Lean's `0⁻¹ = 0`, has a
polynomial-time standard TM2 implementation. -/
noncomputable def rationalInverse :
    Program ℚ ℚ ratBitEncoding ratBitEncoding :=
  (rationalNormalize.comp
    rationalRawInverse).transport
      (fun value => value⁻¹)
      (by
        intro value
        change mkRat
            (integerOfSignedMagnitude
              ((integerSignedMagnitude value.num).1,
                value.den))
            (integerSignedMagnitude value.num).2 =
          value⁻¹
        rw [rawInverse_value, Rat.inv_def])

@[simp] theorem rationalInverse_run (value : ℚ) :
    rationalInverse.run value = value⁻¹ :=
  rfl

/-- Exact canonical rational division is multiplication by the proved
inverse program. -/
noncomputable def rationalDivision :
    Program (ℚ × ℚ) ℚ
      (prodBitEncoding ratBitEncoding ratBitEncoding)
      ratBitEncoding := by
  let first := projectFirst ratBitEncoding ratBitEncoding
  let second := projectSecond ratBitEncoding ratBitEncoding
  exact
    (rationalMultiplication.comp
      (first.fanout
        (rationalInverse.comp second))).transport
          (fun input => input.1 / input.2)
          (by rintro ⟨left, right⟩;
              simp [first, second, div_eq_mul_inv])

@[simp] theorem rationalDivision_run
    (first second : ℚ) :
    rationalDivision.run (first, second) =
      first / second :=
  rfl

end Undec.Core.Holant.Complexity.Structured
