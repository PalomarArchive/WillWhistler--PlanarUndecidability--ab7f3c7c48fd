module

public import Undec.SingleConstraint.OrbitTranscendence
public import Undec.SingleConstraint.LinearNormalization
public import Undec.SingleConstraint.CubicSeparator

/-! Cubic-degree separation of a binary-form orbit from the zero form. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Cardinal

variable {K : Type} [Field K]

theorem specialize_genericOrbitCoefficient {n : ℕ} (p : BinaryForm K n)
    (g : Matrix (Fin 2) (Fin 2) K) (i : Fin (n + 1)) :
    aeval ![g 0 0, g 0 1, g 1 0, g 1 1] (genericOrbitCoefficient p i) =
      binaryCoefficients n (binarySubstitute n g p) i := by
  unfold genericOrbitCoefficient
  rw [aeval_genericAffineOrbit_coeff]
  change (affineMatrixSubstitution (g 0 0) (g 0 1) (g 1 0) (g 1 1) p.val).coeff i =
    (binaryAffine K (binarySubstitution K g p.val)).coeff i
  rw [affineMatrixSubstitution_eq_binaryAffine, ← Matrix.eta_fin_two g]
  simp [MvPolynomial.map_id]

private theorem totalDegree_aeval_linear {σ τ : Type*}
    (p : MvPolynomial σ K) (linear : σ → MvPolynomial τ K)
    (degree : ∀ i, (linear i).IsHomogeneous 1) :
    (aeval linear p).totalDegree ≤ p.totalDegree := by
  have expanded : aeval linear p = ∑ e ∈ p.support, aeval linear (monomial e (p.coeff e)) := by
    rw [← map_sum, ← p.as_sum]
  rw [expanded]
  apply totalDegree_finsetSum_le
  intro e he
  have homogeneous : (monomial e (p.coeff e)).IsHomogeneous e.degree := isHomogeneous_monomial _ rfl
  have substituted := (homogeneous.aeval linear degree).totalDegree_le
  rw [one_mul, Finsupp.degree_apply] at substituted
  exact substituted.trans (le_totalDegree he)

private theorem constantCoeff_aeval_linear {σ τ : Type*}
    (p : MvPolynomial σ K) (linear : σ → MvPolynomial τ K)
    (degree : ∀ i, (linear i).IsHomogeneous 1) :
    (aeval linear p).constantCoeff = p.constantCoeff := by
  rw [← eval_zero, ← eval_zero, ← aeval_eq_eval, ← aeval_eq_eval, comp_aeval_apply]
  have vanishes (i : σ) : aeval (0 : τ → K) (linear i) = 0 := by
    rw [aeval_eq_eval, eval_zero, constantCoeff_eq]
    exact (degree i).coeff_eq_zero (by simp)
  rw [show (fun i => aeval (0 : τ → K) (linear i)) = (0 : σ → K) from funext vanishes]

private theorem restrict_integral {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {σ : Type*} (x : σ → A) (ψ : A →ₐ[K] B) (surjective : Function.Surjective ψ)
    (integral : (aeval (R := K) x).toRingHom.IsIntegral) :
    (aeval (R := K) (fun i => ψ (x i))).toRingHom.IsIntegral := by
  intro b
  obtain ⟨a, rfl⟩ := surjective b
  have mapped := (integral a).map ψ.toRingHom
  exact (congrArg AlgHom.toRingHom (comp_aeval x ψ)) ▸ mapped

private theorem exists_cubicProjection [Infinite K] {j k factor : ℕ} (hj : 0 < j) (hk : 0 < k)
    (Θ : BinaryForm K (2 * j))
    (generic_trdeg : Algebra.trdeg K (Algebra.adjoin K (Set.range (genericOrbitCoefficient Θ))) = 4)
    (detOne_trdeg : Algebra.trdeg K (Algebra.adjoin K (Set.range (detOneOrbitCoefficient Θ))) = 3)
    (S : Subalgebra K (MvPolynomial (Fin 4) K))
    (det_mem : X 0 * X 3 - X 1 * X 2 ∈ S) (coeff_mem : ∀ i, genericOrbitCoefficient Θ i ∈ S)
    (dimension : ∀ N : ℕ,
      factor * Module.finrank K ↥(homogeneousSubmodule (Fin 4) K (2 * N) ⊓ S.toSubmodule) ≤
        (2 * N + 3).choose 3 + 3 * (N + 1))
    (q : MvPolynomial (Fin (2 * j + 1)) K) (hq : q.IsHomogeneous k)
    (givenOne : aeval (fun i => detOneOrbitCoefficient Θ i) q = 1) :
    ∃ (w : Fin 4 → MvPolynomial (Fin (2 * j + 1)) K) (r : MvPolynomial (Fin 4) K),
      (∀ i, (w i).IsHomogeneous 1) ∧ factor * r.totalDegree ≤ (2 * j)^3 ∧ r.constantCoeff ≠ 0 ∧
      aeval (fun i => aeval (detOneOrbitCoefficient Θ) (w i)) r = 0 := by
  let M := MvPolynomial (Fin 4) K
  let B := Algebra.adjoin K (Set.range (genericOrbitCoefficient Θ))
  let coeff (i : Fin (2 * j + 1)) : B :=
    ⟨genericOrbitCoefficient Θ i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
  have reads : B.val.comp (aeval (R := K) coeff) = aeval (genericOrbitCoefficient Θ) :=
    comp_aeval coeff B.val
  have generates : Function.Surjective (aeval (R := K) coeff) := by
    intro b
    have member := b.property
    change b.val ∈ Algebra.adjoin K (Set.range (genericOrbitCoefficient Θ)) at member
    rw [Algebra.adjoin_range_eq_range_aeval] at member
    obtain ⟨s, hs⟩ := member
    exact ⟨s, Subtype.ext ((congrArg (fun f : MvPolynomial (Fin (2 * j + 1)) K →ₐ[K] M => f s)
      reads).trans hs)⟩
  have trdeg : Algebra.trdeg K B = 4 := generic_trdeg
  have enough : 4 ≤ 2 * j + 1 := by
    have le := trdeg_le_of_surjective (aeval (R := K) coeff) generates
    rw [trdeg, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin] at le
    exact_mod_cast le
  obtain ⟨z, span, zIntegral⟩ := exists_linearNormalization coeff enough trdeg.le
    ((aeval (R := K) coeff).toRingHom.isIntegral_of_surjective generates)
  have linear (i : Fin 4) : ∃ weights : Fin (2 * j + 1) → K, ∑ t, weights t • coeff t = z i :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (span i)
  choose weight coefficientEq using linear
  let w (i : Fin 4) : MvPolynomial (Fin (2 * j + 1)) K := ∑ t, C (weight i t) * X t
  have wLinear (i : Fin 4) : (w i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun t _ => (isHomogeneous_X K t).C_mul _
  have evalW (i : Fin 4) : aeval coeff (w i) = z i := by
    rw [← coefficientEq i]
    simp only [w, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
  let y (i : Fin 4) : M := B.val (z i)
  have yRead (i : Fin 4) : y i = aeval (genericOrbitCoefficient Θ) (w i) := by
    change B.val (z i) = _
    rw [← evalW i]
    exact comp_aeval_apply coeff B.val (w i)
  have coeffHom (i : Fin (2 * j + 1)) : (genericOrbitCoefficient Θ i).IsHomogeneous (2 * j) :=
    genericAffineOrbit_coeff_homogeneous Θ.property i
  have yHom (i : Fin 4) : (y i).IsHomogeneous (2 * j) := by
    rw [yRead i]
    simpa only [mul_one] using (wLinear i).aeval _ coeffHom
  have yMem (i : Fin 4) : y i ∈ S := by
    let t (a : Fin (2 * j + 1)) : S := ⟨genericOrbitCoefficient Θ a, coeff_mem a⟩
    rw [yRead i, ← show S.val (aeval t (w i)) = aeval (genericOrbitCoefficient Θ) (w i) from
      comp_aeval_apply t S.val (w i)]
    exact (aeval t (w i)).property
  let spec := aeval (R := K) (genericDetOneEntries K)
  let A := B.map spec
  let restrict := spec.subalgebraMap B
  let x (i : Fin 4) : A := restrict (z i)
  have A_trdeg : Algebra.trdeg K A = 3 := by
    have same : A = Algebra.adjoin K (Set.range (detOneOrbitCoefficient Θ)) := by
      unfold A B
      rw [AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    rw [same]
    exact detOne_trdeg
  have xIntegral : (aeval (R := K) x).toRingHom.IsIntegral :=
    restrict_integral z restrict (AlgHom.subalgebraMap_surjective _ _) zIntegral
  let f := aeval (genericOrbitCoefficient Θ) q
  have fHom : f.IsHomogeneous (2 * j * k) := hq.aeval _ coeffHom
  have fIntegral : (aeval (R := K) y).toRingHom.IsIntegralElem f := by
    have h := (zIntegral (aeval coeff q)).map B.val.toRingHom
    change (B.val.toRingHom.comp (aeval (R := K) z).toRingHom).IsIntegralElem
      (B.val (aeval coeff q)) at h
    rw [show B.val (aeval coeff q) = f from comp_aeval_apply coeff B.val q] at h
    exact (congrArg AlgHom.toRingHom (comp_aeval z B.val)) ▸ h
  have fOne : spec f = 1 := (comp_aeval_apply (genericOrbitCoefficient Θ) spec q).trans givenOne
  have etaDet : (![genericDetOneEntries K 0, genericDetOneEntries K 1, genericDetOneEntries K 2,
      genericDetOneEntries K 3] : Fin 4 → GenericDetOne K) = genericDetOneEntries K := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨s, r, deg, constant, vanishes⟩ :=
    exists_cubicSeparator hj hk (genericDetOneEntries K 0) (genericDetOneEntries K 1)
      (genericDetOneEntries K 2) (genericDetOneEntries K 3) (genericDetOneEntries_det K)
      A.val Subtype.val_injective x A_trdeg xIntegral y yHom S det_mem yMem dimension
      (fun i => by rw [etaDet]; rfl)
      f fHom fIntegral (by rwa [etaDet])
  let w' : Fin 4 → MvPolynomial (Fin (2 * j + 1)) K := Fin.cases (w 0) (fun i => w i.succ - s i • w 0)
  have w'Linear (i : Fin 4) : (w' i).IsHomogeneous 1 := by
    refine Fin.cases (wLinear 0) (fun i => ?_) i
    change (w i.succ - s i • w 0).IsHomogeneous 1
    rw [MvPolynomial.smul_eq_C_mul]
    exact (wLinear i.succ).sub ((wLinear 0).C_mul _)
  refine ⟨w', r, w'Linear, deg, constant, ?_⟩
  have read' (i : Fin 4) :
      aeval (detOneOrbitCoefficient Θ) (w' i) =
        spec (Fin.cases (y 0) (fun t => y t.succ - s t • y 0) i) := by
    have read (i : Fin 4) : aeval (detOneOrbitCoefficient Θ) (w i) = spec (y i) := by
      rw [yRead]
      exact (comp_aeval_apply (genericOrbitCoefficient Θ) spec (w i)).symm
    refine Fin.cases (read 0) (fun i => ?_) i
    change aeval (detOneOrbitCoefficient Θ) (w i.succ - s i • w 0) =
      spec (y i.succ - s i • y 0)
    rw [map_sub, map_sub, map_smul, map_smul, read, read]
  rw [funext read']
  simpa only [etaDet] using vanishes

set_option maxHeartbeats 650000 in
private theorem genericInvariantValue [Infinite K] {n : ℕ}
    (Θ : BinaryForm K n) (q : MvPolynomial (Fin (n + 1)) K)
    (invariant : IsBinaryInvariant q) :
    aeval (detOneOrbitCoefficient Θ) q = algebraMap K (GenericDetOne K) (aeval (binaryCoefficients n Θ) q) := by
  let f := aeval (genericOrbitCoefficient Θ) q
  let Q := aeval (binaryCoefficients n Θ) q
  have vanishes : aeval (genericDetOneEntries K) (f - C Q) = 0 := by
    rw [aeval_genericDetOne_eq_zero_iff]
    intro a b c d det
    let g : Matrix.SpecialLinearGroup (Fin 2) K :=
      ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of, det, add_sub_cancel_left]⟩
    rw [map_sub, aeval_C, Algebra.algebraMap_self_apply, sub_eq_zero, comp_aeval_apply]
    have coord (i : Fin (n + 1)) : aeval ![a, b, c, d] (genericOrbitCoefficient Θ i) =
        binaryCoefficients n (binaryRepresentation n g⁻¹ Θ) i := by
      change aeval ![a, b, c, d] (genericOrbitCoefficient Θ i) =
        binaryCoefficients n (binarySubstitute n (g⁻¹)⁻¹.val Θ) i
      rw [inv_inv]
      exact specialize_genericOrbitCoefficient Θ g.val i
    rw [funext coord]
    exact invariant g⁻¹ Θ
  rw [map_sub, aeval_C, sub_eq_zero, comp_aeval_apply] at vanishes
  exact vanishes

/-- A binary-form orbit with the given transcendence degrees admits a polynomial
that vanishes on it and is nonzero at the zero form. Its degree is bounded
by the dimensions of the homogeneous spaces containing its orbit coefficients. -/
theorem exists_polynomialOrbitSeparator [Infinite K] {j k factor : ℕ} (hj : 0 < j) (hk : 0 < k)
    (Θ : BinaryForm K (2 * j))
    (generic_trdeg : Algebra.trdeg K (Algebra.adjoin K (Set.range (genericOrbitCoefficient Θ))) = 4)
    (detOne_trdeg : Algebra.trdeg K (Algebra.adjoin K (Set.range (detOneOrbitCoefficient Θ))) = 3)
    (S : Subalgebra K (MvPolynomial (Fin 4) K))
    (det_mem : X 0 * X 3 - X 1 * X 2 ∈ S) (coeff_mem : ∀ i, genericOrbitCoefficient Θ i ∈ S)
    (dimension : ∀ N : ℕ,
      factor * Module.finrank K ↥(homogeneousSubmodule (Fin 4) K (2 * N) ⊓ S.toSubmodule) ≤
        (2 * N + 3).choose 3 + 3 * (N + 1))
    (q : MvPolynomial (Fin (2 * j + 1)) K) (hq : q.IsHomogeneous k)
    (invariant : IsBinaryInvariant q) (value : aeval (binaryCoefficients (2 * j) Θ) q ≠ 0) :
    ∃ s : MvPolynomial (Fin (2 * j + 1)) K, factor * s.totalDegree ≤ (2 * j)^3 ∧
      s.constantCoeff ≠ 0 ∧ ∀ g : Matrix.SpecialLinearGroup (Fin 2) K,
        aeval (binaryCoefficients (2 * j) (binaryRepresentation (2 * j) g Θ)) s = 0 := by
  let q' := C ((aeval (binaryCoefficients (2 * j) Θ) q)⁻¹) * q
  have q'H : q'.IsHomogeneous k := hq.C_mul _
  have q'One : aeval (detOneOrbitCoefficient Θ) q' = 1 := by
    rw [show q' = _ from rfl, map_mul, aeval_C, genericInvariantValue Θ q invariant,
      ← map_mul, inv_mul_cancel₀ value, map_one]
  obtain ⟨w, r, wLinear, deg, constant, vanishes⟩ :=
    exists_cubicProjection hj hk Θ generic_trdeg detOne_trdeg S det_mem coeff_mem dimension q' q'H q'One
  let s := aeval w r
  refine ⟨s, (Nat.mul_le_mul_left factor (totalDegree_aeval_linear r w wLinear)).trans deg, ?_, ?_⟩
  · rw [show s = aeval w r from rfl, constantCoeff_aeval_linear r w wLinear]
    exact constant
  · have genericZero : aeval (genericDetOneEntries K) (aeval (genericOrbitCoefficient Θ) s) = 0 := by
      rw [comp_aeval_apply, show s = aeval w r from rfl, comp_aeval_apply]
      exact vanishes
    have all := (aeval_genericDetOne_eq_zero_iff (aeval (genericOrbitCoefficient Θ) s)).mp genericZero
    intro g
    let h := (g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K).val
    have det : h 0 0 * h 1 1 = h 0 1 * h 1 0 + 1 := by
      have eq := (g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K).property
      rw [Matrix.det_fin_two] at eq
      exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
    have evalZero := all (h 0 0) (h 0 1) (h 1 0) (h 1 1) det
    rw [comp_aeval_apply] at evalZero
    exact (congrArg (fun coord : Fin (2 * j + 1) → K => aeval coord s)
      (funext (specialize_genericOrbitCoefficient Θ h))).symm.trans evalZero

end Undec.SingleConstraint
