module

public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.Structured.IntegerAddition
public import Undec.Core.Holant.Encoding.Rational
public import Mathlib.Tactic

/-!
# Raw numerator-denominator arithmetic

The canonical rational encoding is literally a product of its reduced
numerator and positive denominator. A raw pair can represent the same
rational value without being reduced. This module exposes the canonical
pair and implements multiplication of raw pairs with proved standard
machines. Reduction back to the canonical rational code is a separate
normalization operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

local notation "rawRationalEncoding" =>
  prodBitEncoding intBitEncoding natBitEncoding

def rationalParts (value : ℚ) : ℤ × ℕ :=
  (value.num, value.den)

@[simp] theorem rationalParts_encode (value : ℚ) :
    (rawRationalEncoding).encode (rationalParts value) =
      ratBitEncoding.encode value :=
  rfl

/-- The numerator and denominator of an already canonical rational are
exposed by the identity bit machine. -/
def rationalPartsProgram :
    Program ℚ (ℤ × ℕ)
      ratBitEncoding rawRationalEncoding where
  run := rationalParts
  outputSize := by
    refine ⟨1, 1, ?_⟩
    intro value
    change
      (rawRationalEncoding).size (rationalParts value) ≤
        1 * (ratBitEncoding.size value + 1) ^ 1
    have hsize :
        (rawRationalEncoding).size (rationalParts value) =
          ratBitEncoding.size value :=
      congrArg List.length (rationalParts_encode value)
    simp only [pow_one, one_mul]
    omega
  polytime :=
    PolytimeComputable.transport_encoding
      (id : ℚ → ℚ) rationalParts
      (by intro value; rfl)
      (by intro value; exact (rationalParts_encode value).symm)
      (identity_polytime ratBitEncoding)

@[simp] theorem rationalPartsProgram_run (value : ℚ) :
    rationalPartsProgram.run value =
      (value.num, value.den) :=
  rfl

/-- Multiplication in an unreduced numerator-denominator representation. -/
def rawRationalMul
    (input : (ℤ × ℕ) × (ℤ × ℕ)) : ℤ × ℕ :=
  (input.1.1 * input.2.1,
    input.1.2 * input.2.2)

/-- The raw rational multiplier is an explicit composition of the proved
integer and natural multiplication programs. -/
noncomputable def rawRationalMultiplication :
    Program ((ℤ × ℕ) × (ℤ × ℕ)) (ℤ × ℕ)
      (prodBitEncoding rawRationalEncoding
        rawRationalEncoding)
      rawRationalEncoding := by
  let first :=
    projectFirst rawRationalEncoding rawRationalEncoding
  let second :=
    projectSecond rawRationalEncoding rawRationalEncoding
  let firstNumerator :=
    (projectFirst intBitEncoding natBitEncoding).comp first
  let secondNumerator :=
    (projectFirst intBitEncoding natBitEncoding).comp second
  let firstDenominator :=
    (projectSecond intBitEncoding natBitEncoding).comp first
  let secondDenominator :=
    (projectSecond intBitEncoding natBitEncoding).comp second
  let numerator :=
    integerMultiplication.comp
      (firstNumerator.fanout secondNumerator)
  let denominator :=
    multiplication.comp
      (firstDenominator.fanout secondDenominator)
  exact
    (numerator.fanout denominator).transport
      rawRationalMul
      (by
        rintro ⟨⟨firstNum, firstDen⟩,
          ⟨secondNum, secondDen⟩⟩
        rfl)

@[simp] theorem rawRationalMultiplication_run
    (input : (ℤ × ℕ) × (ℤ × ℕ)) :
    rawRationalMultiplication.run input =
      rawRationalMul input :=
  rfl

theorem rawRationalMul_den_pos
    (first second : ℤ × ℕ)
    (hfirst : 0 < first.2)
    (hsecond : 0 < second.2) :
    0 < (rawRationalMul (first, second)).2 := by
  simpa [rawRationalMul] using
    Nat.mul_pos hfirst hsecond

/-- Raw pair multiplication represents the exact rational product, before
canonical numerator-denominator reduction. -/
theorem rawRationalMul_value
    (first second : ℤ × ℕ) :
    Rat.divInt
        (rawRationalMul (first, second)).1
        ((rawRationalMul (first, second)).2 : ℤ) =
      Rat.divInt first.1 (first.2 : ℤ) *
        Rat.divInt second.1 (second.2 : ℤ) := by
  rcases first with ⟨firstNum, firstDen⟩
  rcases second with ⟨secondNum, secondDen⟩
  simp only [rawRationalMul, Rat.divInt_eq_div,
    Int.cast_mul, Nat.cast_mul]
  ring

/-- The ordinary common-denominator formula on raw fraction pairs. -/
def rawRationalAdd
    (input : (ℤ × ℕ) × (ℤ × ℕ)) : ℤ × ℕ :=
  (input.1.1 * (input.2.2 : ℤ) +
      input.2.1 * (input.1.2 : ℤ),
    input.1.2 * input.2.2)

/-- Raw fraction addition is a polynomial-time composition of integer and
natural addition, multiplication, cast and product routing. -/
noncomputable def rawRationalAddition :
    Program ((ℤ × ℕ) × (ℤ × ℕ)) (ℤ × ℕ)
      (prodBitEncoding rawRationalEncoding
        rawRationalEncoding)
      rawRationalEncoding := by
  let first :=
    projectFirst rawRationalEncoding rawRationalEncoding
  let second :=
    projectSecond rawRationalEncoding rawRationalEncoding
  let firstNumerator :=
    (projectFirst intBitEncoding natBitEncoding).comp first
  let secondNumerator :=
    (projectFirst intBitEncoding natBitEncoding).comp second
  let firstDenominator :=
    (projectSecond intBitEncoding natBitEncoding).comp first
  let secondDenominator :=
    (projectSecond intBitEncoding natBitEncoding).comp second
  let firstDenominatorInt :=
    naturalToInteger.comp firstDenominator
  let secondDenominatorInt :=
    naturalToInteger.comp secondDenominator
  let firstCross :=
    integerMultiplication.comp
      (firstNumerator.fanout secondDenominatorInt)
  let secondCross :=
    integerMultiplication.comp
      (secondNumerator.fanout firstDenominatorInt)
  let numerator :=
    integerAddition.comp
      (firstCross.fanout secondCross)
  let denominator :=
    multiplication.comp
      (firstDenominator.fanout secondDenominator)
  exact
    (numerator.fanout denominator).transport
      rawRationalAdd
      (by
        rintro ⟨⟨firstNum, firstDen⟩,
          ⟨secondNum, secondDen⟩⟩
        rfl)

@[simp] theorem rawRationalAddition_run
    (input : (ℤ × ℕ) × (ℤ × ℕ)) :
    rawRationalAddition.run input =
      rawRationalAdd input :=
  rfl

theorem rawRationalAdd_den_pos
    (first second : ℤ × ℕ)
    (hfirst : 0 < first.2)
    (hsecond : 0 < second.2) :
    0 < (rawRationalAdd (first, second)).2 := by
  simpa [rawRationalAdd] using
    Nat.mul_pos hfirst hsecond

theorem rawRationalAdd_value
    (first second : ℤ × ℕ)
    (hfirst : 0 < first.2)
    (hsecond : 0 < second.2) :
    Rat.divInt
        (rawRationalAdd (first, second)).1
        ((rawRationalAdd (first, second)).2 : ℤ) =
      Rat.divInt first.1 (first.2 : ℤ) +
        Rat.divInt second.1 (second.2 : ℤ) := by
  rcases first with ⟨firstNum, firstDen⟩
  rcases second with ⟨secondNum, secondDen⟩
  have hfirst' : (firstDen : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hfirst)
  have hsecond' : (secondDen : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hsecond)
  simp only [rawRationalAdd, Rat.divInt_eq_div,
    Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]
  field_simp [hfirst', hsecond']

/-- Multiply canonical rational inputs into a raw numerator-denominator
pair. The encoded output may require gcd normalization. -/
noncomputable def rationalRawMultiplication :
    Program (ℚ × ℚ) (ℤ × ℕ)
      (prodBitEncoding ratBitEncoding ratBitEncoding)
      rawRationalEncoding :=
  rawRationalMultiplication.comp
    (rationalPartsProgram.parallel rationalPartsProgram)

/-- Add canonical rational inputs into a raw numerator-denominator pair. -/
noncomputable def rationalRawAddition :
    Program (ℚ × ℚ) (ℤ × ℕ)
      (prodBitEncoding ratBitEncoding ratBitEncoding)
      rawRationalEncoding :=
  rawRationalAddition.comp
    (rationalPartsProgram.parallel rationalPartsProgram)

theorem rationalRawMultiplication_value
    (first second : ℚ) :
    Rat.divInt
        (rationalRawMultiplication.run
          (first, second)).1
        ((rationalRawMultiplication.run
          (first, second)).2 : ℤ) =
      first * second := by
  simpa [rationalRawMultiplication,
    rationalParts, rawRationalMul,
    Rat.num_divInt_den] using
    rawRationalMul_value
      (rationalParts first) (rationalParts second)

theorem rationalRawAddition_value
    (first second : ℚ) :
    Rat.divInt
        (rationalRawAddition.run
          (first, second)).1
        ((rationalRawAddition.run
          (first, second)).2 : ℤ) =
      first + second := by
  simpa [rationalRawAddition,
    rationalParts, rawRationalAdd,
    Rat.num_divInt_den] using
    rawRationalAdd_value
      (rationalParts first) (rationalParts second)
      first.den_pos second.den_pos

end Undec.Core.Holant.Complexity.Structured
