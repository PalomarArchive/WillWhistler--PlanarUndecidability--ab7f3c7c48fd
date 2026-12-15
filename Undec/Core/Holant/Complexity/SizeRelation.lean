module

public import Undec.Core.Holant.Encoding.Basic

/-!
# Polynomial relations between representation sizes

This module records representation-growth obligations independently of
algorithmic running time.  `PolynomiallyBoundedBy outputSize inputSize`
means that one natural-valued size measure is bounded by a fixed monomial in
the other.  `PolynomialOutputSize` specialises this relation to a function
between two explicit bit encodings.

These predicates are necessary bookkeeping for later bit-complexity proofs;
they do not by themselves assert computability or polynomial running time.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity

/-- The first size measure is bounded by a fixed monomial in one plus the
second size measure.  The constant and exponent are uniform in the input. -/
def PolynomiallyBoundedBy {α : Type*}
    (outputSize inputSize : α → ℕ) : Prop :=
  ∃ constant exponent : ℕ,
    ∀ input,
      outputSize input ≤
        constant * (inputSize input + 1) ^ exponent

/-- Every size measure is polynomially bounded by itself. -/
theorem polynomiallyBoundedBy_refl
    {α : Type*} (size : α → ℕ) :
    PolynomiallyBoundedBy size size := by
  refine ⟨1, 1, ?_⟩
  intro input
  simp

/-- Pointwise decreasing the output measure preserves a polynomial size
bound. -/
theorem PolynomiallyBoundedBy.monoOutput
    {α : Type*} {first second inputSize : α → ℕ}
    (hbound : PolynomiallyBoundedBy second inputSize)
    (hle : ∀ input, first input ≤ second input) :
    PolynomiallyBoundedBy first inputSize := by
  rcases hbound with ⟨constant, exponent, hbound⟩
  exact
    ⟨constant, exponent,
      fun input => (hle input).trans (hbound input)⟩

/-- Pointwise increasing the input measure preserves a polynomial size
bound. -/
theorem PolynomiallyBoundedBy.monoInput
    {α : Type*} {outputSize first second : α → ℕ}
    (hbound : PolynomiallyBoundedBy outputSize first)
    (hle : ∀ input, first input ≤ second input) :
    PolynomiallyBoundedBy outputSize second := by
  rcases hbound with ⟨constant, exponent, hbound⟩
  refine ⟨constant, exponent, ?_⟩
  intro input
  exact
    (hbound input).trans
      (Nat.mul_le_mul_left constant
        (Nat.pow_le_pow_left
          (Nat.add_le_add_right (hle input) 1)
          exponent))

/-- Polynomial size bounds compose through an intermediate measure. -/
theorem PolynomiallyBoundedBy.trans
    {α : Type*} {finalSize middleSize inputSize : α → ℕ}
    (hfinal :
      PolynomiallyBoundedBy finalSize middleSize)
    (hmiddle :
      PolynomiallyBoundedBy middleSize inputSize) :
    PolynomiallyBoundedBy finalSize inputSize := by
  rcases hfinal with
    ⟨finalConstant, finalExponent, hfinal⟩
  rcases hmiddle with
    ⟨middleConstant, middleExponent, hmiddle⟩
  refine
    ⟨finalConstant * (middleConstant + 1) ^ finalExponent,
      middleExponent * finalExponent, ?_⟩
  intro input
  let base := inputSize input + 1
  have hbase : 1 ≤ base := by
    dsimp [base]
    omega
  have hbasePower :
      1 ≤ base ^ middleExponent :=
    Nat.one_le_pow middleExponent base (by omega)
  have hmiddlePlus :
      middleSize input + 1 ≤
        (middleConstant + 1) *
          base ^ middleExponent := by
    calc
      middleSize input + 1 ≤
          middleConstant * base ^ middleExponent + 1 :=
        Nat.add_le_add_right (hmiddle input) 1
      _ ≤
          middleConstant * base ^ middleExponent +
            base ^ middleExponent :=
        Nat.add_le_add_left hbasePower _
      _ =
          (middleConstant + 1) *
            base ^ middleExponent := by
        simp [Nat.add_mul]
  calc
    finalSize input ≤
        finalConstant *
          (middleSize input + 1) ^ finalExponent :=
      hfinal input
    _ ≤
        finalConstant *
          ((middleConstant + 1) *
            base ^ middleExponent) ^ finalExponent :=
      Nat.mul_le_mul_left finalConstant
        (Nat.pow_le_pow_left hmiddlePlus finalExponent)
    _ =
        (finalConstant *
            (middleConstant + 1) ^ finalExponent) *
          (inputSize input + 1) ^
            (middleExponent * finalExponent) := by
      simp [base, mul_pow, pow_mul, Nat.mul_assoc]

/-- The encoded output length of a function is polynomially bounded by its
encoded input length.  This is a representation-size claim only. -/
def PolynomialOutputSize {Input Output : Type*}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) : Prop :=
  PolynomiallyBoundedBy
    (fun input => outputEncoding.size (function input))
    (fun input => inputEncoding.size input)

/-- Identity has a polynomial output-size bound under any bit encoding. -/
theorem polynomialOutputSize_id
    {Input : Type*} (encoding : BitEncoding Input) :
    PolynomialOutputSize encoding encoding id :=
  polynomiallyBoundedBy_refl _

/-- Polynomial output-size bounds compose. -/
theorem PolynomialOutputSize.comp
    {Input Middle Output : Type*}
    {inputEncoding : BitEncoding Input}
    {middleEncoding : BitEncoding Middle}
    {outputEncoding : BitEncoding Output}
    {second : Middle → Output}
    {first : Input → Middle}
    (hsecond :
      PolynomialOutputSize middleEncoding outputEncoding second)
    (hfirst :
      PolynomialOutputSize inputEncoding middleEncoding first) :
    PolynomialOutputSize inputEncoding outputEncoding
      (second ∘ first) := by
  rcases hsecond with
    ⟨constant, exponent, hsecond⟩
  have hpulled :
      PolynomiallyBoundedBy
        (fun input =>
          outputEncoding.size (second (first input)))
        (fun input =>
          middleEncoding.size (first input)) :=
    ⟨constant, exponent, fun input => hsecond (first input)⟩
  exact hpulled.trans hfirst

/-- One encoding is polynomially no larger than another encoding of the same
semantic values. -/
def EncodingSizeBoundedBy {α : Type*}
    (outputEncoding inputEncoding : BitEncoding α) : Prop :=
  PolynomiallyBoundedBy
    outputEncoding.size inputEncoding.size

/-- Two encodings of the same semantic type have polynomially equivalent
lengths. -/
def PolynomiallyRelatedEncodings {α : Type*}
    (first second : BitEncoding α) : Prop :=
  EncodingSizeBoundedBy first second ∧
    EncodingSizeBoundedBy second first

end Undec.Core.Holant.Complexity
