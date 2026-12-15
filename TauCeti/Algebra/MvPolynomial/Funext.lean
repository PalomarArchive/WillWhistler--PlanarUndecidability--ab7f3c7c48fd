/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Modified for use with Lean and Mathlib v4.35.0 in this formalization.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext

/-! # Nonvanishing of polynomials over infinite domains -/

public section

namespace MvPolynomial

/-- Over an infinite integral domain, a nonzero multivariate polynomial takes a nonzero value at
some assignment of the variables. -/
theorem exists_eval_ne_zero {σ R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) : ∃ x : σ → R, eval x p ≠ 0 := by
  contrapose! hp
  exact funext fun x ↦ by simp [hp x]

end MvPolynomial
