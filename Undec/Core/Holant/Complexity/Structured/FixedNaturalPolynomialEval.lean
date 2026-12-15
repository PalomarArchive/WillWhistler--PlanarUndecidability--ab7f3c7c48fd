module

public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Physical evaluation of a fixed natural-coefficient polynomial

A polynomial is fixed when constructing the machine. Its finite
support becomes a fixed list of unary monomial programs, and the
program adds their results. The input is unary, so each intermediate
value has a polynomial physical size in the input length.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open scoped Classical

local notation "U" => unaryNatBitEncoding

/-- One fixed coefficient times a fixed power of the input. -/
noncomputable def fixedNaturalMonomial
    (coefficient exponent : ℕ) :
    Program ℕ ℕ U U :=
  mulUnary.comp
    ((constant U U coefficient).fanout
      (powerUnary exponent))

@[simp] theorem fixedNaturalMonomial_run
    (coefficient exponent input : ℕ) :
    (fixedNaturalMonomial coefficient exponent).run input =
      coefficient * input ^ exponent := by
  simp [fixedNaturalMonomial]

/-- Add a fixed ordered list of polynomial terms. -/
noncomputable def fixedNaturalTerms
    (p : Polynomial ℕ) : List ℕ → Program ℕ ℕ U U
  | [] => constant U U 0
  | exponent :: exponents =>
      addUnary.comp
        ((fixedNaturalMonomial (p.coeff exponent)
          exponent).fanout
          (fixedNaturalTerms p exponents))

@[simp] theorem fixedNaturalTerms_run
    (p : Polynomial ℕ) (exponents : List ℕ)
    (input : ℕ) :
    (fixedNaturalTerms p exponents).run input =
      (exponents.map fun exponent =>
        p.coeff exponent * input ^ exponent).sum := by
  induction exponents with
  | nil => rfl
  | cons exponent exponents ih =>
      simp [fixedNaturalTerms, ih]

/-- A finite standard TM2 with polynomial running time computes
`p.eval input` from a unary input, for any polynomial `p` fixed at
machine construction time. -/
noncomputable def fixedNaturalPolynomialEval
    (p : Polynomial ℕ) :
    Program ℕ ℕ U U :=
  (fixedNaturalTerms p p.support.toList).transport
    (fun input => p.eval input)
    (by
      intro input
      rw [fixedNaturalTerms_run,
        Polynomial.eval_eq_sum,
        Polynomial.sum_def]
      simp)

@[simp] theorem fixedNaturalPolynomialEval_run
    (p : Polynomial ℕ) (input : ℕ) :
    (fixedNaturalPolynomialEval p).run input =
      p.eval input := rfl

end Undec.Core.Holant.Complexity.Structured
