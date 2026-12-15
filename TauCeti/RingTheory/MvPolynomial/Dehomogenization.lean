/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Modified for use with Lean and Mathlib v4.35.0 in this formalization.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.MvPolynomial.Tower

/-! # Dehomogenizing a homogeneous polynomial in an affine chart -/

public section

namespace TauCeti

open MvPolynomial

variable {n : ℕ}

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The substitution setting coordinate `i` to one and keeping the other coordinates,
indexed in increasing order by `i.succAbove`. -/
noncomputable def dehomogenize (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (i.insertNth 1 X)

/-- Variables are substituted by inserting one at the chosen coordinate. -/
@[simp]
theorem dehomogenize_X (i j : Fin (n + 1)) :
    dehomogenize (R := R) i (X j) =
      Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin n) R) i 1 X j := by
  simp [dehomogenize]

/-- Dehomogenizing a monomial drops the exponent of the chosen coordinate and keeps the others,
indexed by `i.succAbove`. -/
theorem dehomogenize_monomial (i : Fin (n + 1)) (s : Fin (n + 1) →₀ ℕ) (c : R) :
    dehomogenize i (monomial s c) =
      monomial (Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove)) c := by
  rw [monomial_eq, monomial_eq, map_mul, dehomogenize, algHom_C,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), map_prod,
    Fin.prod_univ_succAbove _ i]
  simp

/-- Substituting after adjoining the omitted variable recovers the original polynomial.
In particular, every affine polynomial is the dehomogenization of a polynomial. -/
@[simp]
theorem dehomogenize_rename_succAbove (i : Fin (n + 1)) (p : MvPolynomial (Fin n) R) :
    dehomogenize i (rename i.succAbove p) = p := by
  rw [dehomogenize, aeval_rename, Fin.insertNth_comp_succAbove, aeval_X_left_apply]

/-- Evaluation in an affine chart at a point of an `R`-algebra is evaluation of the homogeneous
coordinates with the chosen coordinate equal to one. -/
@[simp]
theorem aeval_dehomogenize {S : Type*} [CommSemiring S] [Algebra R S] (i : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) R) (a : Fin n → S) :
    aeval a (dehomogenize i p) = aeval (i.insertNth 1 a) p := by
  have h : (aeval a).comp (dehomogenize (R := R) i) = aeval (i.insertNth 1 a) := by
    ext j
    refine Fin.succAboveCases i ?_ (fun l ↦ ?_) j <;> simp
  exact AlgHom.congr_fun h p

/-- Evaluation in an affine chart is evaluation of the homogeneous coordinates with
the chosen coordinate equal to one. -/
@[simp]
theorem eval_dehomogenize (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R)
    (a : Fin n → R) :
    eval a (dehomogenize i p) = eval (i.insertNth 1 a) p :=
  aeval_dehomogenize i p a

/-- For a homogeneous `p` of degree `d` and an exponent `s` of total degree `d`, the coefficient
of `p` at `s` is the coefficient of the affine equation at the restriction of `s` to the retained
coordinates. The `i`-th entry of `s` is determined by the others, so no information is lost. -/
theorem coeff_dehomogenize_of_isHomogeneous {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (i : Fin (n + 1)) {s : Fin (n + 1) →₀ ℕ} (hs : s.degree = d) :
    (dehomogenize i p).coeff (Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove)) = p.coeff s := by
  classical
  -- The total degree of an exponent splits into its `i`-th entry and the retained entries.
  have hdeg (t : Fin (n + 1) →₀ ℕ) : t.degree = t i + ∑ m, t (i.succAbove m) := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succAbove _ i]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  simp_rw [dehomogenize_monomial, coeff_monomial]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t ht hne
    refine ite_eq_right fun h ↦ hne ?_
    have hts : ∀ m, t (i.succAbove m) = s (i.succAbove m) := fun m ↦ by
      simpa using DFunLike.congr_fun h m
    -- By homogeneity `t` has total degree `d`, which fixes its `i`-th entry.
    have ht' : t.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp ht)
    have hti : t i = s i := by
      have h1 := hdeg t
      have h2 := hdeg s
      simp only [hts] at h1
      omega
    ext l
    exact Fin.succAboveCases i hti hts l
  · intro h
    simp [notMem_support_iff.mp h]

/-- For a homogeneous `p` of degree `d`, the coefficient of `X_j ^ d` in the affine equation is
the coefficient of the corresponding power `X_{i.succAbove j} ^ d` in `p`. -/
theorem coeff_dehomogenize_single {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (i : Fin (n + 1)) (j : Fin n) :
    (dehomogenize i p).coeff (Finsupp.single j d) =
      p.coeff (Finsupp.single (i.succAbove j) d) := by
  rw [← coeff_dehomogenize_of_isHomogeneous hp i (by simp)]
  congr 1
  ext l
  simp [Finsupp.single_apply, Fin.succAbove_right_injective.eq_iff]

/-- **Dehomogenization is injective on homogeneous polynomials of a fixed degree**: a homogeneous
polynomial is determined by its degree and its equation in any standard affine chart. -/
theorem dehomogenize_injOn (i : Fin (n + 1)) (d : ℕ) :
    Set.InjOn (dehomogenize (R := R) i) {p | p.IsHomogeneous d} := by
  intro p hp q hq h
  ext s
  by_cases hs : s.degree = d
  · rw [← coeff_dehomogenize_of_isHomogeneous hp i hs,
      ← coeff_dehomogenize_of_isHomogeneous hq i hs, h]
  · rw [hp.coeff_eq_zero hs, hq.coeff_eq_zero hs]

/-- Dehomogenizing a nonzero homogeneous polynomial in any standard affine chart produces a nonzero
polynomial. -/
theorem dehomogenize_ne_zero_of_isHomogeneous {d : ℕ} (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} (hp : p.IsHomogeneous d) (hne : p ≠ 0) :
    dehomogenize i p ≠ 0 := fun hzero ↦
  hne <| dehomogenize_injOn i d hp (isHomogeneous_zero _ _ _) (by simpa using hzero)

end CommSemiring

end TauCeti
