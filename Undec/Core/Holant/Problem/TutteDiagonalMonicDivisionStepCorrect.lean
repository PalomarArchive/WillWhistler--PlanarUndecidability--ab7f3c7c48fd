module

public import Undec.Core.Holant.Problem.TutteDiagonalMonicDivisionStepProgram
public import Undec.Core.Holant.Problem.TutteDiagonalOnePathBase
public import Mathlib.Tactic

/-!
# Polynomial meaning of one physical all-ones division step

The standard-TM2 local operation removes the leading coefficient from
a descending vector and subtracts it from the next `k` positions.
These lemmas identify that update with subtraction of one shifted copy
of the monic geometric polynomial `diagonalSeriesBase k`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial

/-- Descending coefficient vector as an integer polynomial. -/
noncomputable def descendingPolynomial : List ℤ → Polynomial ℤ
  | [] => 0
  | coefficient :: rest =>
      C coefficient * X ^ rest.length + descendingPolynomial rest

@[simp] theorem descendingPolynomial_nil :
    descendingPolynomial [] = 0 := rfl

@[simp] theorem descendingPolynomial_cons
    (coefficient : ℤ) (rest : List ℤ) :
    descendingPolynomial (coefficient :: rest) =
      C coefficient * X ^ rest.length + descendingPolynomial rest := rfl

theorem descendingPolynomial_append
    (first second : List ℤ) :
    descendingPolynomial (first ++ second) =
      descendingPolynomial first * X ^ second.length +
        descendingPolynomial second := by
  induction first with
  | nil => simp
  | cons coefficient rest ih =>
      simp only [List.cons_append, descendingPolynomial_cons,
        List.length_append]
      rw [ih, pow_add]
      ring

private noncomputable def shortGeometric (count : ℕ) : Polynomial ℤ :=
  ∑ index ∈ Finset.range count, X ^ index

private theorem shortGeometric_succ (count : ℕ) :
    shortGeometric (count + 1) =
      X ^ count + shortGeometric count := by
  simp [shortGeometric, Finset.sum_range_succ]
  ring

private theorem diagonalSeriesBase_eq_shortGeometric
    (k : ℕ) :
    diagonalSeriesBase k = X ^ k + shortGeometric k := by
  simpa [diagonalSeriesBase, shortGeometric,
    Finset.sum_range_succ] using
      (show ∑ i ∈ Finset.range (k + 1),
          (X : Polynomial ℤ) ^ i =
        X ^ k + ∑ i ∈ Finset.range k,
          (X : Polynomial ℤ) ^ i by
        rw [Finset.sum_range_succ]
        ring)

private theorem descendingPolynomial_map_sub_const
    (values : List ℤ) (constant : ℤ) :
    descendingPolynomial (values.map (· - constant)) =
      descendingPolynomial values -
        C constant * shortGeometric values.length := by
  induction values with
  | nil =>
      simp [shortGeometric]
  | cons value rest ih =>
      simp only [List.map_cons, List.length_cons,
        descendingPolynomial_cons]
      rw [ih, shortGeometric_succ]
      simp only [map_sub, List.length_map]
      ring

private theorem descendingPolynomial_subtract_prefix
    (tail : List ℤ) (constant : ℤ) (k : ℕ)
    (hk : k ≤ tail.length) :
    descendingPolynomial
        ((tail.take k).map (· - constant) ++ tail.drop k) =
      descendingPolynomial tail -
        C constant * X ^ (tail.length - k) * shortGeometric k := by
  have htail := descendingPolynomial_append
    (tail.take k) (tail.drop k)
  rw [List.take_append_drop] at htail
  have htake : (tail.take k).length = k := by
    simp [hk]
  have hdrop : (tail.drop k).length = tail.length - k := by
    simp
  rw [descendingPolynomial_append,
    descendingPolynomial_map_sub_const,
    hdrop]
  rw [htail, htake, hdrop]
  ring

/-- One checked physical division step cancels exactly the leading
shifted copy of the monic base. The condition `k≤tail.length` is the
ordinary long-division branch; the machine remains total otherwise. -/
theorem diagonalMonicStep_polynomial_correct
    (k : ℕ) (lead : ℤ) (tail : List ℤ)
    (hk : k ≤ tail.length) :
    descendingPolynomial (lead :: tail) =
      C lead * X ^ (tail.length - k) * diagonalSeriesBase k +
        descendingPolynomial
          (diagonalMonicStep k (lead :: tail)).2 := by
  simp only [descendingPolynomial_cons, diagonalMonicStep,
    List.drop_one, List.tail_cons, List.getElem?_cons_zero,
    Option.getD_some]
  rw [descendingPolynomial_subtract_prefix tail lead k hk,
    diagonalSeriesBase_eq_shortGeometric]
  have hpow : X ^ (tail.length - k) *
      (X : Polynomial ℤ) ^ k = X ^ tail.length := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [mul_add, mul_assoc, hpow]
  ring

/-- The same identity stated for the actual standard-TM2 client. -/
theorem diagonalMonicStepProgram_polynomial_correct
    (k : ℕ) (lead : ℤ) (tail : List ℤ)
    (hk : k ≤ tail.length) :
    descendingPolynomial (lead :: tail) =
      C lead * X ^ (tail.length - k) * diagonalSeriesBase k +
        descendingPolynomial
          (diagonalMonicStepProgram.run (k, lead :: tail)).2 := by
  rw [diagonalMonicStepProgram_run]
  exact diagonalMonicStep_polynomial_correct k lead tail hk

end Undec.Core.Holant.Problem
