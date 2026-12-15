module

public import Mathlib.Algebra.Polynomial.Div

/-!
# Coefficients in a monic polynomial base

The specialized diagonal Tutte reduction uses a long series expansion
whose answer has the form `a₀ + P * (a₁ + P * …)`. The degree of every
`aᵢ` is smaller than the degree of the monic polynomial `P`. Repeated
monic division therefore recovers the coefficient list exactly.

This is an algebraic statement. It does not construct an encoded
polynomial machine or prove a bit-cost bound.
-/

@[expose] public section

namespace Undec.Core.Holant.Core

open Polynomial

variable {R : Type*} [Ring R]

/-- Evaluate a low-degree polynomial digit list in the base `base`,
with the lowest power first. -/
noncomputable def monicPolynomialDigitValue (base : Polynomial R) :
    List (Polynomial R) → Polynomial R
  | [] => 0
  | digit :: rest =>
      digit + base * monicPolynomialDigitValue base rest

/-- Recover a specified number of polynomial digits by successive
monic remainder and quotient operations. -/
noncomputable def monicPolynomialDigits (base : Polynomial R) :
    ℕ → Polynomial R → List (Polynomial R)
  | 0, _ => []
  | count + 1, value =>
      value %ₘ base ::
        monicPolynomialDigits base count (value /ₘ base)

/-- The first low-degree digit is the monic remainder. -/
theorem monicPolynomialDigitValue_mod
    (base digit : Polynomial R) (rest : List (Polynomial R))
    (hbase : base.Monic)
    (hdigit : degree digit < degree base) :
    monicPolynomialDigitValue base (digit :: rest) %ₘ base =
      digit := by
  exact (div_modByMonic_unique
    (monicPolynomialDigitValue base rest) digit hbase
    ⟨rfl, hdigit⟩).2

/-- Dividing removes precisely the first low-degree digit. -/
theorem monicPolynomialDigitValue_div
    (base digit : Polynomial R) (rest : List (Polynomial R))
    (hbase : base.Monic)
    (hdigit : degree digit < degree base) :
    monicPolynomialDigitValue base (digit :: rest) /ₘ base =
      monicPolynomialDigitValue base rest := by
  exact (div_modByMonic_unique
    (monicPolynomialDigitValue base rest) digit hbase
    ⟨rfl, hdigit⟩).1

/-- Repeated division recovers every digit in its original order. -/
theorem monicPolynomialDigits_value
    (base : Polynomial R) (digits : List (Polynomial R))
    (hbase : base.Monic)
    (hdigits : ∀ digit ∈ digits, degree digit < degree base) :
    monicPolynomialDigits base digits.length
      (monicPolynomialDigitValue base digits) = digits := by
  induction digits with
  | nil => rfl
  | cons digit rest ih =>
      have hfirst : degree digit < degree base :=
        hdigits digit (by simp)
      have hrest : ∀ entry ∈ rest, degree entry < degree base := by
        intro entry hentry
        exact hdigits entry (by simp [hentry])
      simp only [List.length_cons, monicPolynomialDigits]
      rw [monicPolynomialDigitValue_mod base digit rest hbase hfirst,
        monicPolynomialDigitValue_div base digit rest hbase hfirst,
        ih hrest]

end Undec.Core.Holant.Core
