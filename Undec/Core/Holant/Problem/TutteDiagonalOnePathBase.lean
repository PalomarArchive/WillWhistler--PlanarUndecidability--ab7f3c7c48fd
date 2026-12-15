module

public import Undec.Core.Holant.Problem.TutteDiagonalStretchAlgebra
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum

/-!
# One incomplete series path contributes the geometric base

For a path with `k+1` edge positions, sum the rank weights of all
proper selected subsets. The result is `1 + X + ⋯ + X^k`. This is
the local algebraic factor needed to regroup the all-edge series
diagonal rank sum; it is independent of a graph representation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial

noncomputable def diagonalSeriesBase (k : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (k + 1), X ^ i

noncomputable def diagonalIncompletePathWeight (k : ℕ) : Polynomial ℤ :=
  ∑ selected : Finset (Fin (k + 1)),
    if selected = Finset.univ then 0
    else (X - C 1) ^ (k - selected.card)

private theorem diagonalSeriesBase_mul_add (k : ℕ) :
    (X - C (1 : ℤ)) * diagonalSeriesBase k + 1 = X ^ (k + 1) := by
  unfold diagonalSeriesBase
  rw [show (X - C (1 : ℤ) : Polynomial ℤ) = X - 1 by simp,
    mul_geom_sum]
  ring

private theorem diagonalFullPathSubsetSum (k : ℕ) :
    (∑ selected : Finset (Fin (k + 1)),
      (X - C (1 : ℤ)) ^ ((k + 1) - selected.card)) =
      X ^ (k + 1) := by
  have h := Fintype.sum_pow_mul_eq_add_pow
    (Fin (k + 1)) (1 : Polynomial ℤ) (X - C 1)
  simpa only [one_pow, one_mul, Fintype.card_fin,
    show (1 : Polynomial ℤ) + (X - C 1) = X by simp] using h

private theorem diagonalIncompletePathWeight_mul_add (k : ℕ) :
    (X - C (1 : ℤ)) * diagonalIncompletePathWeight k + 1 =
      X ^ (k + 1) := by
  classical
  let all : Finset (Fin (k + 1)) := Finset.univ
  have hsumOne :
      (∑ selected : Finset (Fin (k + 1)),
        if selected = all then (1 : Polynomial ℤ) else 0) = 1 := by
    simp [all]
  calc
    (X - C (1 : ℤ)) * diagonalIncompletePathWeight k + 1 =
      ∑ selected : Finset (Fin (k + 1)),
        ((X - C 1) *
            (if selected = all then 0
              else (X - C 1) ^ (k - selected.card)) +
          if selected = all then 1 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp only [all] at hsumOne ⊢
        simp only [diagonalIncompletePathWeight, hsumOne]
    _ = ∑ selected : Finset (Fin (k + 1)),
        (X - C 1) ^ ((k + 1) - selected.card) := by
      apply Finset.sum_congr rfl
      intro selected _
      by_cases hfull : selected = all
      · subst selected
        simp [all]
      · have hcard : selected.card < k + 1 := by
          have hproper : selected ⊂ all :=
            (Finset.ssubset_univ_iff).mpr hfull
          simpa [all] using Finset.card_lt_card hproper
        have hexponent : k - selected.card + 1 =
            k + 1 - selected.card := by omega
        simp only [ite_eq_right hfull, add_zero]
        rw [mul_comm, ← pow_succ, hexponent]
    _ = X ^ (k + 1) := diagonalFullPathSubsetSum k

/-- The exact incomplete-path factor in the diagonal stretch
identity. -/
theorem diagonalIncompletePathWeight_eq_base (k : ℕ) :
    diagonalIncompletePathWeight k = diagonalSeriesBase k := by
  have hfirst := diagonalIncompletePathWeight_mul_add k
  have hsecond := diagonalSeriesBase_mul_add k
  have hmul :
      (X - C (1 : ℤ)) * diagonalIncompletePathWeight k =
        (X - C 1) * diagonalSeriesBase k :=
    add_right_cancel (hfirst.trans hsecond.symm)
  exact mul_left_cancel₀ (X_sub_C_ne_zero (1 : ℤ)) hmul

/-- The base polynomial has leading coefficient one. -/
theorem diagonalSeriesBase_monic (k : ℕ) :
    (diagonalSeriesBase k).Monic := by
  have hlow :
      (∑ i ∈ Finset.range k, (X : Polynomial ℤ) ^ i).degree < k := by
    simpa only [← Fin.sum_univ_eq_sum_range, C_1, one_mul] using
      (Polynomial.degree_sum_fin_lt
        (fun _ : Fin k => (1 : ℤ)))
  unfold diagonalSeriesBase
  rw [Finset.sum_range_succ]
  simpa only [add_comm] using monic_X_pow_add hlow

/-- The exact base degree is the number of inserted path vertices. -/
theorem diagonalSeriesBase_natDegree (k : ℕ) :
    (diagonalSeriesBase k).natDegree = k := by
  have hlow :
      (∑ i ∈ Finset.range k, (X : Polynomial ℤ) ^ i).degree < k := by
    simpa only [← Fin.sum_univ_eq_sum_range, C_1, one_mul] using
      (Polynomial.degree_sum_fin_lt
        (fun _ : Fin k => (1 : ℤ)))
  unfold diagonalSeriesBase
  rw [Finset.sum_range_succ, add_comm]
  have hdegree :
      (∑ i ∈ Finset.range k, (X : Polynomial ℤ) ^ i).degree <
        ((X : Polynomial ℤ) ^ k).degree := by
    rwa [degree_X_pow]
  rw [natDegree_add_eq_left_of_degree_lt hdegree, natDegree_X_pow]

end Undec.Core.Holant.Problem
