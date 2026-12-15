/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
Adapted for this formalization to retain the linear shear lemmas.
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import TauCeti.RingTheory.MvPolynomial.GenericShear
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Linear shears for Noether normalization

This file retains the shear elimination and descent lemmas used in Appendix A.
-/

public section

open MvPolynomial

namespace TauCeti

section Shear

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {r : ℕ}

/-- **Shear integrality over a commutative ring.** If `p(x) = 0` for `x : Fin (r + 1) → A` and the
top homogeneous component of `p` evaluates at `i.insertNth 1 a` to a unit of `R`, then `x i` is
integral over `R[Z₀, …, Zᵣ₋₁]` acting via `Zⱼ ↦ x (i.succAbove j) - a j • x i`. -/
theorem isIntegralElem_aeval_shear_self {x : Fin (r + 1) → A} {p : MvPolynomial (Fin (r + 1)) R}
    {i : Fin (r + 1)} {a : Fin r → R} (hp : aeval x p = 0)
    (hu : IsUnit (eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p))) :
    (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).toRingHom.IsIntegralElem (x i) := by
  let u : Rˣ := hu.unit
  let q : Polynomial (MvPolynomial (Fin r) R) :=
    Polynomial.C (C (↑u⁻¹ : R)) * shearToPolynomial i a p
  have hmonic : q.Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one p.totalDegree
      ((Polynomial.natDegree_C_mul_le _ _).trans (p.natDegree_shearToPolynomial_le i a)) ?_
    rw [Polynomial.coeff_C_mul, p.coeff_shearToPolynomial_totalDegree i a, ← hu.unit_spec,
      ← map_mul, Units.inv_mul, map_one]
  refine ⟨q, hmonic, ?_⟩
  dsimp only [q]
  rw [Polynomial.eval₂_mul, AlgHom.toRingHom_eq_coe, p.eval₂_aeval_shearToPolynomial i a _ (x i)]
  have hpt : (i.insertNth (x i) fun j ↦ x (i.succAbove j) - a j • x i + a j • x i) = x := by
    funext k
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k <;> simp
  rw [hpt, hp, mul_zero]

/-- Under the hypotheses of `isIntegralElem_aeval_shear_self`, every coordinate `x k` is integral
over `R[Z₀, …, Zᵣ₋₁]` acting via `Zⱼ ↦ x (i.succAbove j) - a j • x i`. -/
theorem isIntegralElem_aeval_shear {x : Fin (r + 1) → A} {p : MvPolynomial (Fin (r + 1)) R}
    {i : Fin (r + 1)} {a : Fin r → R} (hp : aeval x p = 0)
    (hu : IsUnit (eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p)))
    (k : Fin (r + 1)) :
    (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).toRingHom.IsIntegralElem (x k) := by
  set f := (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).toRingHom
  refine Fin.succAboveCases i (isIntegralElem_aeval_shear_self hp hu) (fun j ↦ ?_) k
  have hz : f.IsIntegralElem (x (i.succAbove j) - a j • x i) := by
    simpa [f] using RingHom.isIntegralElem_map f (x := X j)
  have ha : f.IsIntegralElem (a j • x i) := by
    have hc : f.IsIntegralElem (algebraMap R A (a j)) := by
      simpa [f] using RingHom.isIntegralElem_map f (x := C (a j))
    simpa [Algebra.smul_def] using
      RingHom.IsIntegralElem.mul f hc (isIntegralElem_aeval_shear_self hp hu)
  simpa using RingHom.IsIntegralElem.add f hz ha

/-- **Descent of integrality along a good shear.** If `A` is integral over `R[x₀, …, xᵣ]` and `x`
satisfies a relation `p(x) = 0` whose top homogeneous part is a unit in direction `i.insertNth 1 a`,
then `A` is integral over `R[x (i.succAbove 0) - a 0 • x i, …]`. -/
theorem isIntegral_aeval_shear {x : Fin (r + 1) → A} {p : MvPolynomial (Fin (r + 1)) R}
    {i : Fin (r + 1)} {a : Fin r → R} (hp : aeval x p = 0)
    (hu : IsUnit (eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p)))
    (hx : (aeval (R := R) x).toRingHom.IsIntegral) :
    (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).toRingHom.IsIntegral := by
  algebraize [(aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).toRingHom,
    (aeval (R := R) x).toRingHom]
  have hrange : ∀ q : MvPolynomial (Fin (r + 1)) R,
      IsIntegral (MvPolynomial (Fin r) R) (algebraMap (MvPolynomial (Fin (r + 1)) R) A q) := by
    intro q
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    induction q using MvPolynomial.induction_on with
    | C c =>
      have hc : aeval x (C c) = algebraMap (MvPolynomial (Fin r) R) A (C c) := by
        simp [RingHom.algebraMap_toAlgebra]
      rw [hc]
      exact isIntegral_algebraMap
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add]
      exact h₁.add h₂
    | mul_X q₁ k h₁ =>
      rw [map_mul, aeval_X]
      exact h₁.mul (isIntegralElem_aeval_shear hp hu k)
  exact fun t ↦ isIntegral_trans_common hrange (hx t)

/-- **Descent of module-finiteness along a good shear.** Under the hypotheses of
`isIntegral_aeval_shear`, if `MvPolynomial.aeval x` is module-finite, then so is the sheared map
`MvPolynomial.aeval (fun j ↦ x (i.succAbove j) - a j • x i)`. -/
theorem finite_aeval_shear {x : Fin (r + 1) → A} {p : MvPolynomial (Fin (r + 1)) R}
    {i : Fin (r + 1)} {a : Fin r → R} (hp : aeval x p = 0)
    (hu : IsUnit (eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p)))
    (hx : (aeval (R := R) x).Finite) :
    (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).Finite := by
  have hint := isIntegral_aeval_shear hp hu hx.to_isIntegral
  have hftA : (algebraMap R A).FiniteType := by
    rw [← (aeval (R := R) x).comp_algebraMap]
    exact hx.to_finiteType.comp (RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType R (MvPolynomial (Fin (r + 1)) R)))
  rw [← (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).comp_algebraMap] at hftA
  exact hint.to_finite (RingHom.FiniteType.of_comp_finiteType hftA)

end Shear

end TauCeti
