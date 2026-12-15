module

public import Undec.SingleConstraint.ShearedRelations
public import Undec.SingleConstraint.OrbitOrigin
public import Undec.SingleConstraint.CubicRelationCount

/-! A cubic-degree equation separating a projected determinant-one orbit from the origin. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators

variable {K A R : Type} [Field K] [Infinite K]
variable [CommRing A] [IsDomain A] [Algebra K A] [CommRing R] [Algebra K R]

/-- A projected orbit with four homogeneous coordinates and transcendence
degree three has an equation of cubic degree with nonzero constant term,
provided an integral homogeneous invariant separates the original orbit
from zero. A dimension estimate for the subalgebra containing the
coordinates and the determinant gives the corresponding bound on the
equation's degree. The four coordinates are allowed a linear shear. -/
theorem exists_cubicSeparator {j k factor : ℕ} (hj : 0 < j) (hk : 0 < k)
    (a b c d : R) (det : a * d = b * c + 1)
    (embed : A →ₐ[K] R) (injective : Function.Injective embed)
    (x : Fin 4 → A) (trdeg : Algebra.trdeg K A = 3)
    (generated : (aeval (R := K) x).toRingHom.IsIntegral)
    (y : Fin 4 → MvPolynomial (Fin 4) K) (hy : ∀ i, (y i).IsHomogeneous (2 * j))
    (S : Subalgebra K (MvPolynomial (Fin 4) K))
    (det_mem : X 0 * X 3 - X 1 * X 2 ∈ S) (y_mem : ∀ i, y i ∈ S)
    (dimension : ∀ N : ℕ,
      factor * Module.finrank K ↥(homogeneousSubmodule (Fin 4) K (2 * N) ⊓ S.toSubmodule) ≤
        (2 * N + 3).choose 3 + 3 * (N + 1))
    (specializes : ∀ i, aeval ![a, b, c, d] (y i) = embed (x i))
    (f : MvPolynomial (Fin 4) K) (hf : f.IsHomogeneous (2 * j * k))
    (integral : (aeval (R := K) y).toRingHom.IsIntegralElem f)
    (value_one : aeval ![a, b, c, d] f = 1) :
    ∃ (s : Fin 3 → K) (p : MvPolynomial (Fin 4) K), factor * p.totalDegree ≤ (2 * j)^3 ∧
      p.constantCoeff ≠ 0 ∧
      aeval (fun i => aeval ![a, b, c, d] (Fin.cases (y 0) (fun k => y k.succ - s k • y 0) i)) p = 0 := by
  obtain ⟨s, p, pne, d_eq, kernel⟩ := exists_shearedPrincipalRelation x trdeg generated
  let x' : Fin 4 → A := Fin.cases (x 0) (fun i => x i.succ - s i • x 0)
  let y' : Fin 4 → MvPolynomial (Fin 4) K := Fin.cases (y 0) (fun i => y i.succ - s i • y 0)
  let spec := aeval (R := K) ![a, b, c, d]
  have yd (i : Fin 4) : (y' i).IsHomogeneous (2 * j) := by
    refine Fin.cases ?_ (fun j' => ?_) i
    · exact hy 0
    · change (y j'.succ - s j' • y 0).IsHomogeneous _
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hy j'.succ).sub ((hy 0).C_mul _)
  have coord (i : Fin 4) : spec (y' i) = embed (x' i) := by
    refine Fin.cases ?_ (fun j' => ?_) i
    · exact specializes 0
    · change spec (y j'.succ - s j' • y 0) = embed (x j'.succ - s j' • x 0)
      rw [map_sub, map_smul, map_sub, map_smul, specializes, specializes]
  have spec_eq (q : MvPolynomial (Fin 4) K) :
      aeval (fun i => spec (y' i)) q = embed ((aeval (R := K) x') q) := by
    exact (congrArg (fun values : Fin 4 → R => aeval values q) (funext coord)).trans
      (comp_aeval_apply x' embed q).symm
  have divides (q : MvPolynomial (Fin 4) K)
      (h : aeval (fun i => spec (y' i)) q = 0) : p ∣ q := by
    apply (kernel q).mp
    exact injective ((spec_eq q).symm.trans (h.trans (map_zero embed).symm))
  have noSmaller (q : MvPolynomial (Fin 4) K) (low : q.degreeOf 0 < p.degreeOf 0)
      (h : aeval (fun i => spec (y' i)) q = 0) : q = 0 := by
    by_contra hq
    obtain ⟨t, rfl⟩ := divides q h
    have ht : t ≠ 0 := by
      intro zero
      apply hq
      rw [zero, mul_zero]
    rw [degreeOf_mul_eq pne ht] at low
    omega
  have y'_mem (i : Fin 4) : y' i ∈ S := by
    refine Fin.cases (y_mem 0) (fun t => ?_) i
    exact S.sub_mem (y_mem t.succ) (S.toSubmodule.smul_mem (s t) (y_mem 0))
  have degreeBound :=
    relationDegree_le_of_dimension_count a b c d det y' yd S det_mem y'_mem dimension noSmaller
  obtain ⟨q, origin, vanishes⟩ :=
    exists_originSeparating_relation (by omega : 0 < 2 * j) hk y hy f hf integral spec value_one
  have transformed : aeval (fun i => spec (y' i)) (linearShear s q) = 0 := by
    let xval (i : Fin 4) := spec (y i)
    have eq : (fun i => spec (y' i)) = Fin.cases (xval 0) (fun j' => xval j'.succ - s j' • xval 0) := by
      funext i
      refine Fin.cases ?_ (fun j' => ?_) i
      · rfl
      · exact (map_sub spec _ _).trans (congrArg (spec (y j'.succ) - ·) (map_smul spec (s j') (y 0)))
    rw [eq, aeval_sheared_linearShear]
    exact vanishes
  have nonOrigin : p.constantCoeff ≠ 0 := by
    intro zero
    obtain ⟨t, exactEq⟩ := divides (linearShear s q) transformed
    have r := congrArg (constantCoeff : MvPolynomial (Fin 4) K →+* K) exactEq
    rw [linearShear_constantCoeff, origin, map_mul, zero, zero_mul] at r
    exact one_ne_zero r
  refine ⟨s, p, d_eq ▸ degreeBound, nonOrigin, ?_⟩
  rw [spec_eq, (kernel p).mpr dvd_rfl, map_zero]

end Undec.SingleConstraint
