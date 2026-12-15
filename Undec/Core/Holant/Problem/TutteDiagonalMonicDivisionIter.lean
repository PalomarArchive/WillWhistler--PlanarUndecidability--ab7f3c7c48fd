module

public import Undec.Core.Holant.Problem.TutteDiagonalMonicDivisionStepCorrect
public import Mathlib.Tactic

/-!
# Repeated geometric-base division using the physical local step

The input and quotient vectors have descending coefficients. One call to
`diagonalMonicStepProgram` removes a leading coefficient and subtracts its
shifted copy of `1 + X + ⋯ + X^k`. This file proves that the exact number
of such calls computes the ordinary monic quotient and remainder. The
recursive driver here specifies the iteration; a costed threaded host and
its intermediate-bit bound are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial

/-- Run a specified number of long-division steps, collecting quotient
coefficients in descending order. The empty-vector branch makes the
operation total on malformed requests. -/
noncomputable def diagonalMonicDivideSteps (k : ℕ) :
    ℕ → List ℤ → List ℤ × List ℤ
  | 0, coefficients => ([], coefficients)
  | _ + 1, [] => ([], [])
  | steps + 1, lead :: tail =>
      let next := diagonalMonicStepProgram.run (k, lead :: tail)
      let result := diagonalMonicDivideSteps k steps next.2
      (next.1 :: result.1, result.2)

/-- The exact long-division count is the excess of the coefficient-list
length over the base degree. Short inputs have zero steps. -/
noncomputable def diagonalMonicDivide (k : ℕ) (coefficients : List ℤ) :
    List ℤ × List ℤ :=
  diagonalMonicDivideSteps k (coefficients.length - k) coefficients

theorem diagonalMonicStep_tail_length
    (k : ℕ) (lead : ℤ) (tail : List ℤ) :
    (diagonalMonicStepProgram.run (k, lead :: tail)).2.length =
      tail.length := by
  rw [diagonalMonicStepProgram_run]
  simp only [diagonalMonicStep, List.getElem?_cons_zero,
    Option.getD_some, List.drop_one, List.tail_cons,
    List.length_append, List.length_map, List.length_take,
    List.length_drop]
  omega

/-- Each legal recursive call emits exactly one quotient coefficient;
its final vector has degree below the base degree and satisfies the
ordinary quotient/remainder polynomial identity. -/
theorem diagonalMonicDivideSteps_correct
    (k steps : ℕ) (coefficients : List ℤ)
    (hlength : coefficients.length = k + steps) :
    (diagonalMonicDivideSteps k steps coefficients).1.length = steps ∧
      (diagonalMonicDivideSteps k steps coefficients).2.length = k ∧
      descendingPolynomial coefficients =
        descendingPolynomial
            (diagonalMonicDivideSteps k steps coefficients).1 *
          diagonalSeriesBase k +
        descendingPolynomial
          (diagonalMonicDivideSteps k steps coefficients).2 := by
  induction steps generalizing coefficients with
  | zero =>
      simp [diagonalMonicDivideSteps, hlength]
  | succ steps ih =>
      cases coefficients with
      | nil => simp at hlength
      | cons lead tail =>
          have htail : tail.length = k + steps := by
            simp only [List.length_cons] at hlength
            omega
          let next := diagonalMonicStepProgram.run (k, lead :: tail)
          have hnext : next.1 = lead := by
            simp [next, diagonalMonicStepProgram_run, diagonalMonicStep]
          have hnextLength : next.2.length = k + steps := by
            simpa [next, htail] using
              diagonalMonicStep_tail_length k lead tail
          obtain ⟨hquotient, hremainder, hpoly⟩ :=
            ih next.2 hnextLength
          have hk : k ≤ tail.length := by omega
          have hshift : tail.length - k = steps := by omega
          have hstep :=
            diagonalMonicStepProgram_polynomial_correct k lead tail hk
          change descendingPolynomial (lead :: tail) =
            C lead * X ^ (tail.length - k) * diagonalSeriesBase k +
              descendingPolynomial next.2 at hstep
          change
            (next.1 :: (diagonalMonicDivideSteps k steps next.2).1).length =
                steps + 1 ∧
              (diagonalMonicDivideSteps k steps next.2).2.length = k ∧
              descendingPolynomial (lead :: tail) =
                descendingPolynomial
                    (next.1 :: (diagonalMonicDivideSteps k steps next.2).1) *
                  diagonalSeriesBase k +
                descendingPolynomial
                  (diagonalMonicDivideSteps k steps next.2).2
          refine ⟨by simp [hquotient], hremainder, ?_⟩
          rw [hstep, hpoly, hshift, hnext,
            descendingPolynomial_cons, hquotient]
          ring

/-- A descending vector of `n` entries always has degree below `n`;
leading zero entries are allowed. -/
theorem descendingPolynomial_degree_lt_length
    (coefficients : List ℤ) :
    (descendingPolynomial coefficients).degree <
      (coefficients.length : WithBot ℕ) := by
  induction coefficients with
  | nil => simp
  | cons lead tail ih =>
      rw [descendingPolynomial_cons]
      have hfirst :
          (C lead * (X : Polynomial ℤ) ^ tail.length).degree ≤
            (tail.length : WithBot ℕ) :=
        degree_C_mul_X_pow_le tail.length lead
      have htail :
          (descendingPolynomial tail).degree ≤
            (tail.length : WithBot ℕ) := le_of_lt ih
      exact (degree_add_le_of_degree_le hfirst htail).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self tail.length))

/-- One complete run has the quotient/remainder identity and the
expected lengths, including an input shorter than the base degree. -/
theorem diagonalMonicDivide_correct
    (k : ℕ) (coefficients : List ℤ) :
    (diagonalMonicDivide k coefficients).1.length =
        coefficients.length - k ∧
      (diagonalMonicDivide k coefficients).2.length =
        min coefficients.length k ∧
      descendingPolynomial coefficients =
        descendingPolynomial (diagonalMonicDivide k coefficients).1 *
          diagonalSeriesBase k +
        descendingPolynomial (diagonalMonicDivide k coefficients).2 := by
  by_cases hk : k ≤ coefficients.length
  · have hlength :
        coefficients.length = k + (coefficients.length - k) := by
      omega
    obtain ⟨hq, hr, hp⟩ :=
      diagonalMonicDivideSteps_correct k
        (coefficients.length - k) coefficients hlength
    simpa [diagonalMonicDivide, Nat.min_eq_right hk] using
      And.intro hq (And.intro hr hp)
  · have hshort : coefficients.length - k = 0 := by omega
    simp [diagonalMonicDivide, hshort, diagonalMonicDivideSteps,
      Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hk))]

/-- The repeated calls to the actual standard-TM2 local client agree
with mathlib's monic polynomial quotient and remainder. -/
theorem diagonalMonicDivide_eq_monicQuotientRemainder
    (k : ℕ) (coefficients : List ℤ) :
    descendingPolynomial (diagonalMonicDivide k coefficients).1 =
        descendingPolynomial coefficients /ₘ diagonalSeriesBase k ∧
      descendingPolynomial (diagonalMonicDivide k coefficients).2 =
        descendingPolynomial coefficients %ₘ diagonalSeriesBase k := by
  obtain ⟨_, hlength, hidentity⟩ :=
    diagonalMonicDivide_correct k coefficients
  have hdegree :
      (descendingPolynomial
        (diagonalMonicDivide k coefficients).2).degree <
        (diagonalSeriesBase k).degree := by
    have hbound := descendingPolynomial_degree_lt_length
      (diagonalMonicDivide k coefficients).2
    rw [hlength, min_def] at hbound
    rw [degree_eq_natDegree (diagonalSeriesBase_monic k).ne_zero,
      diagonalSeriesBase_natDegree]
    exact hbound.trans_le (WithBot.coe_le_coe.mpr (min_le_right _ _))
  have hunique := div_modByMonic_unique
    (descendingPolynomial (diagonalMonicDivide k coefficients).1)
    (descendingPolynomial (diagonalMonicDivide k coefficients).2)
    (diagonalSeriesBase_monic k)
    (show
      descendingPolynomial (diagonalMonicDivide k coefficients).2 +
          diagonalSeriesBase k *
            descendingPolynomial (diagonalMonicDivide k coefficients).1 =
          descendingPolynomial coefficients ∧
      (descendingPolynomial
        (diagonalMonicDivide k coefficients).2).degree <
          (diagonalSeriesBase k).degree from
        ⟨by rw [hidentity]; ring, hdegree⟩)
  exact ⟨hunique.1.symm, hunique.2.symm⟩

end Undec.Core.Holant.Problem
