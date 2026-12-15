module

public import Undec.Core.Holant.Complexity.SizeRelation
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Concrete polynomial majorants over the natural numbers

Mathlib's standard TM2 endpoint stores its time bound as a polynomial over
`ℕ`.  Undec.Core.Holant's representation-size layer deliberately uses the simpler
existential monomial predicate `PolynomiallyBoundedBy`.  This module is the
narrow bridge between those two bound formats.

It also proves monotonicity of every natural-coefficient polynomial under
evaluation.  That fact is needed when the second machine in a composition is
run on an intermediate word whose encoded length is bounded rather than
known exactly.

No algorithm or machine is imported here.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity

/-- The natural-coefficient polynomial representing the standard Undec.Core.Holant
monomial bound `constant * (inputSize + 1) ^ exponent`. -/
noncomputable def monomialMajorant
    (constant exponent : ℕ) : Polynomial ℕ :=
  Polynomial.C constant *
    (Polynomial.X + 1) ^ exponent

@[simp]
theorem monomialMajorant_eval
    (constant exponent inputSize : ℕ) :
    (monomialMajorant constant exponent).eval inputSize =
      constant * (inputSize + 1) ^ exponent := by
  simp [monomialMajorant]

/-- Evaluation of a polynomial with natural coefficients is monotone in its
natural argument. -/
theorem polynomial_eval_mono
    (polynomial : Polynomial ℕ) :
    Monotone polynomial.eval := by
  intro first second hle
  induction polynomial using Polynomial.induction_on' with
  | add left right hleft hright =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add hleft hright
  | monomial exponent coefficient =>
      simp only [Polynomial.eval_monomial]
      exact
        Nat.mul_le_mul_left coefficient
          (Nat.pow_le_pow_left hle exponent)

/-- A natural-coefficient polynomial is bounded by one monomial in `n + 1`.
This converts explicit polynomial transcript bounds to the structured
program interface without selecting a degree convention. -/
theorem polynomial_eval_le_monomial
    (polynomial : Polynomial ℕ) :
    ∃ constant exponent : ℕ, ∀ n : ℕ,
      polynomial.eval n ≤ constant * (n + 1) ^ exponent := by
  induction polynomial using Polynomial.induction_on' with
  | add left right hleft hright =>
      obtain ⟨firstConstant, firstExponent, hfirst⟩ := hleft
      obtain ⟨secondConstant, secondExponent, hsecond⟩ := hright
      refine ⟨firstConstant + secondConstant,
        firstExponent + secondExponent, ?_⟩
      intro n
      have hfirstPower :
          (n + 1) ^ firstExponent ≤
            (n + 1) ^ (firstExponent + secondExponent) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hsecondPower :
          (n + 1) ^ secondExponent ≤
            (n + 1) ^ (firstExponent + secondExponent) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      calc
        (left + right).eval n = left.eval n + right.eval n := by simp
        _ ≤ firstConstant * (n + 1) ^ firstExponent +
              secondConstant * (n + 1) ^ secondExponent :=
          Nat.add_le_add (hfirst n) (hsecond n)
        _ ≤ firstConstant * (n + 1) ^
              (firstExponent + secondExponent) +
              secondConstant * (n + 1) ^
                (firstExponent + secondExponent) :=
          Nat.add_le_add
            (Nat.mul_le_mul_left _ hfirstPower)
            (Nat.mul_le_mul_left _ hsecondPower)
        _ = (firstConstant + secondConstant) *
              (n + 1) ^ (firstExponent + secondExponent) := by
          rw [Nat.add_mul]
  | monomial exponent coefficient =>
      refine ⟨coefficient, exponent, ?_⟩
      intro n
      simpa only [Polynomial.eval_monomial] using
        (Nat.mul_le_mul_left coefficient
          (Nat.pow_le_pow_left (Nat.le_succ n) exponent))

/-- An explicit polynomial bound on encoded output length supplies the
`PolynomialOutputSize` certificate required by structured machines. -/
theorem PolynomialOutputSize.of_polynomial_bound
    {Input Output : Type*}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    {function : Input → Output}
    (bound : Polynomial ℕ)
    (hbound : ∀ input,
      outputEncoding.size (function input) ≤
        bound.eval (inputEncoding.size input)) :
    PolynomialOutputSize inputEncoding outputEncoding function := by
  obtain ⟨constant, exponent, hpolynomial⟩ :=
    polynomial_eval_le_monomial bound
  exact ⟨constant, exponent,
    fun input => (hbound input).trans
      (hpolynomial (inputEncoding.size input))⟩

/-- Every Undec.Core.Holant monomial size relation supplies a concrete
natural-coefficient polynomial majorant. -/
theorem PolynomiallyBoundedBy.exists_polynomial_majorant
    {α : Type*} {outputSize inputSize : α → ℕ}
    (hbound :
      PolynomiallyBoundedBy outputSize inputSize) :
    ∃ bound : Polynomial ℕ,
      ∀ input,
        outputSize input ≤
          bound.eval (inputSize input) := by
  rcases hbound with
    ⟨constant, exponent, hbound⟩
  exact
    ⟨monomialMajorant constant exponent,
      fun input => by
        simpa using hbound input⟩

/-- A polynomial output-size certificate therefore supplies the concrete
intermediate-length polynomial needed by standard-machine composition. -/
theorem PolynomialOutputSize.exists_polynomial_majorant
    {Input Output : Type*}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    {function : Input → Output}
    (hbound :
      PolynomialOutputSize
        inputEncoding outputEncoding function) :
    ∃ bound : Polynomial ℕ,
      ∀ input,
        outputEncoding.size (function input) ≤
          bound.eval (inputEncoding.size input) :=
  PolynomiallyBoundedBy.exists_polynomial_majorant
    hbound

end Undec.Core.Holant.Complexity
