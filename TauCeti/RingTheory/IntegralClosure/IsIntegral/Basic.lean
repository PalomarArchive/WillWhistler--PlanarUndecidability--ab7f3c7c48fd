/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Modified for use with Lean and Mathlib v4.35.0 in this formalization.
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Lifts

/-! # Transitivity of integrality over two rings in a common algebra -/

public section

namespace TauCeti

/-- If every element of `P` maps to an element of `L` integral over `R`, then every element of `L`
integral over `P` is integral over `R`. No algebra structure between `R` and `P` is needed. -/
theorem isIntegral_trans_common {R P L : Type*} [CommRing R] [CommRing P]
    [CommRing L] [Algebra R L] [Algebra P L]
    (hP : ∀ x : P, IsIntegral R (algebraMap P L x)) {x : L}
    (hx : IsIntegral P x) : IsIntegral R x := by
  -- Lift the monic equation of `x` over `P` to the integral closure of `R` in `L`, following the
  -- proof of Mathlib's `IsIntegral.of_aeval_monic_of_isIntegral_coeff`.
  obtain ⟨p, hpm, hpx⟩ := hx
  obtain ⟨q, hqp, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (integralClosure R L) L) (p := p.map (algebraMap P L))
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun i ↦
      ⟨⟨_, hP (p.coeff i)⟩, (Polynomial.coeff_map _ i).symm⟩) (hpm.map _)
  exact isIntegral_trans x ⟨q, hqm, by rw [← Polynomial.eval_map, hqp, Polynomial.eval_map, hpx]⟩

end TauCeti
