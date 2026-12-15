module

public import Undec.SingleConstraint.LinearNormalization
public import Undec.SingleConstraint.MonicRelation
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-! Reinterpreting a multivariate relation after a linear shear. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Cardinal

variable {K : Type} [Field K] {n : ℕ}

private noncomputable def shearHom (s : Fin n → K) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  aeval (Fin.cases (X 0) (fun j => X j.succ + C (s j) * X 0))

@[simp] private theorem shearHom_X_zero (s : Fin n → K) :
    shearHom s (X 0) = X 0 := by simp [shearHom]

@[simp] private theorem shearHom_X_succ (s : Fin n → K) (j : Fin n) :
    shearHom s (X j.succ) = X j.succ + C (s j) * X 0 := by simp [shearHom]

private theorem shearHom_comp_neg (s : Fin n → K) :
    (shearHom s).comp (shearHom (-s)) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, shearHom_X_zero, shearHom_X_succ,
      map_add, map_mul, algHom_C, MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg]
    ring

/-- A linear shear of the noninitial variables by the first variable. -/
@[no_expose] noncomputable def linearShear (s : Fin n → K) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  AlgEquiv.ofAlgHom (shearHom s) (shearHom (-s)) (shearHom_comp_neg s)
    (by simpa only [neg_neg] using shearHom_comp_neg (-s))

/-- The opposite shear on a tuple cancels the linear shear on its polynomial. -/
theorem aeval_sheared_linearShear {A : Type*} [CommRing A] [Algebra K A]
    (s : Fin n → K) (x : Fin (n + 1) → A) (p : MvPolynomial (Fin (n + 1)) K) :
    aeval (Fin.cases (x 0) (fun j => x j.succ - s j • x 0)) (linearShear s p) =
      aeval x p := by
  let y : Fin (n + 1) → A := Fin.cases (x 0) (fun j => x j.succ - s j • x 0)
  have hom : (aeval (R := K) y).comp (linearShear s).toAlgHom = aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [linearShear, y]
    · simp [linearShear, y, algHom_C, Algebra.smul_def]
  exact AlgHom.congr_fun hom p

/-- A linear shear fixes the origin. -/
@[simp] theorem linearShear_constantCoeff (s : Fin n → K) (p : MvPolynomial (Fin (n + 1)) K) :
    (linearShear s p).constantCoeff = p.constantCoeff := by
  have h := aeval_sheared_linearShear s (fun _ => (0 : K)) p
  have eq : Fin.cases (0 : K) (fun _ : Fin n => 0) = fun _ => 0 := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  simpa only [smul_zero, sub_zero, eq, aeval_eq_eval, eval_zero'] using h

private theorem shearHom_isHomogeneous (s : Fin n → K) {p : MvPolynomial (Fin (n + 1)) K}
    {degree : ℕ} (homogeneous : p.IsHomogeneous degree) : (shearHom s p).IsHomogeneous degree := by
  let image : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K :=
    Fin.cases (X 0) (fun j => X j.succ + C (s j) * X 0)
  have h (i : Fin (n + 1)) : (image i).IsHomogeneous 1 := by
    induction i using Fin.cases with
    | zero => exact isHomogeneous_X K _
    | succ j => exact (isHomogeneous_X K _).add ((isHomogeneous_X K _).C_mul _)
  simpa only [shearHom, one_mul] using homogeneous.aeval _ h

/-- A linear shear does not increase total degree. -/
theorem linearShear_totalDegree_le (s : Fin n → K) (p : MvPolynomial (Fin (n + 1)) K) :
    (linearShear s p).totalDegree ≤ p.totalDegree := by
  change (shearHom s p).totalDegree ≤ _
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  exact (shearHom_isHomogeneous s (homogeneousComponent_isHomogeneous _ _)).totalDegree_le.trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private theorem shearToPolynomial_eq_finSucc (s : Fin n → K) :
    shearToPolynomial (0 : Fin (n + 1)) s =
      (MvPolynomial.finSuccEquiv K n).toAlgHom.comp (linearShear s).toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [linearShear, finSuccEquiv_X_zero]
  · have above : (0 : Fin (n + 1)).succAbove j = j.succ := congrFun Fin.succAbove_zero j
    rw [← above, shearToPolynomial_X_succAbove, above]
    simp [linearShear, finSuccEquiv_apply]

@[simp] private theorem linearShear_zero :
    (linearShear (0 : Fin n → K)).toAlgHom = AlgHom.id K _ := by
  change shearHom (0 : Fin n → K) = AlgHom.id K _
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun _ => ?_) i <;>
    simp only [shearHom_X_zero, shearHom_X_succ, Pi.zero_apply, map_zero, zero_mul,
      add_zero, AlgHom.id_apply]

private theorem integral_adjoin_of_integral_aeval {A : Type} [CommRing A] [Algebra K A]
    (x : Fin n → A) (integral : (aeval (R := K) x).toRingHom.IsIntegral) :
    Algebra.IsIntegral (Algebra.adjoin K (Set.range x)) A := by
  let S := Algebra.adjoin K (Set.range x)
  let liftVar (i : Fin n) : S := ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let lift := aeval (R := K) liftVar
  have commute : S.val.comp lift = aeval (R := K) x := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lift, liftVar]
  constructor
  intro y
  obtain ⟨q, monic, zero⟩ := integral y
  refine ⟨q.map lift.toRingHom, monic.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact (congrArg (fun f : MvPolynomial (Fin n) K →ₐ[K] A => q.eval₂ f.toRingHom y) commute).trans
    zero

set_option maxHeartbeats 800000 in
/-- In an integral domain, an integral family of one more generator than its
transcendence degree admits a linear shear with a principal relation
whose total degree is its degree in the first variable. -/
theorem exists_shearedPrincipalRelation {L : Type} [CommRing L] [IsDomain L] [Algebra K L] [Infinite K]
    (x : Fin (n + 1) → L) (degree : Algebra.trdeg K L = n)
    (integral : (aeval (R := K) x).toRingHom.IsIntegral) :
    ∃ (s : Fin n → K) (p : MvPolynomial (Fin (n + 1)) K),
      p ≠ 0 ∧ p.totalDegree = p.degreeOf 0 ∧
      ∀ q : MvPolynomial (Fin (n + 1)) K,
        aeval (Fin.cases (x 0) (fun j => x j.succ - s j • x 0)) q = 0 ↔ p ∣ q := by
  classical
  let f := (aeval (R := K) x).toRingHom
  let I := RingHom.ker f
  have nonzero : I ≠ ⊥ := by
    intro eq
    have free : AlgebraicIndependent K x := algebraicIndependent_iff_injective_aeval.mpr
      ((RingHom.injective_iff_ker_eq_bot f).mpr eq)
    have card := free.cardinalMk_le_trdeg
    rw [degree, Cardinal.mk_fin] at card
    exact Nat.not_succ_le_self _ (by exact_mod_cast card)
  obtain ⟨rel, hrel, prime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (RingHom.ker_isPrime f) nonzero
  have relNe : rel ≠ 0 := prime.ne_zero
  have relZero : aeval (R := K) x rel = 0 := hrel
  obtain ⟨s, good⟩ := TauCeti.exists_eval_insertNth_homogeneousComponent_ne_zero relNe 0
  let y (j : Fin n) := x j.succ - s j • x 0
  have yIntegral : (aeval (R := K) y).toRingHom.IsIntegral := by
    simpa only [y, Fin.succAbove_zero] using TauCeti.isIntegral_aeval_shear relZero
      (isUnit_iff_ne_zero.mpr good) integral
  let _ : Algebra.IsIntegral (Algebra.adjoin K (Set.range y)) L :=
    integral_adjoin_of_integral_aeval y yIntegral
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) L := inferInstance
  have yFree := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K y (by simp [degree])).1
  have faithful : Function.Injective (aeval (R := K) y).toRingHom :=
    algebraicIndependent_iff_injective_aeval.mp yFree
  let inverse := (eval (Fin.insertNth 0 1 s) (homogeneousComponent rel.totalDegree rel))⁻¹
  let raw := shearToPolynomial (0 : Fin (n + 1)) s rel
  let univariate := Polynomial.C (C inverse) * raw
  have lead : raw.leadingCoeff = C (inverse⁻¹) := by
    rw [show raw = shearToPolynomial (0 : Fin (n + 1)) s rel from rfl,
      leadingCoeff_shearToPolynomial_of_eval_ne_zero rel _ _ good]
    simp [inverse]
  have rawDegree : raw.natDegree = rel.totalDegree :=
    natDegree_shearToPolynomial_eq_of_eval_ne_zero rel _ _ good
  have invNe : inverse ≠ 0 := inv_ne_zero good
  have monic : univariate.Monic := by
    change (Polynomial.C (C inverse) * raw).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, lead, ← map_mul, mul_inv_cancel₀ invNe, map_one]
  have polyIrr : Irreducible univariate := by
    change Irreducible (Polynomial.C (C inverse) * shearToPolynomial (0 : Fin (n + 1)) s rel)
    have unit : IsUnit (Polynomial.C (C inverse) : Polynomial (MvPolynomial (Fin n) K)) :=
      ((isUnit_iff_ne_zero.mpr invNe).map C).map Polynomial.C
    rw [irreducible_isUnit_mul unit, shearToPolynomial_eq_finSucc]
    exact (MulEquiv.irreducible_iff ((linearShear s).trans (MvPolynomial.finSuccEquiv K n))).mpr
      prime.irreducible
  let E := MvPolynomial.finSuccEquiv K n
  let p := E.symm univariate
  have pNe : p ≠ 0 := fun h => monic.ne_zero (by simpa [p] using congrArg E h)
  have degreeP : p.totalDegree = p.degreeOf 0 := by
    have pEq : p = C inverse * linearShear s rel := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply, map_mul]
      rw [show E (C inverse) = Polynomial.C (C inverse) from by simp [E, finSuccEquiv_apply]]
      rw [← show raw = E (linearShear s rel) from by simp [raw, E, shearToPolynomial_eq_finSucc]]
    rw [← natDegree_finSuccEquiv, show E p = univariate from E.apply_symm_apply univariate]
    have degreeUni : univariate.natDegree = raw.natDegree :=
      Polynomial.natDegree_C_mul (by simpa using invNe)
    apply le_antisymm
    · rw [degreeUni, rawDegree, pEq]
      exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using linearShear_totalDegree_le s rel)
    · rw [← show E p = univariate from E.apply_symm_apply univariate, natDegree_finSuccEquiv]
      exact degreeOf_le_totalDegree p 0
  have vanish (q : MvPolynomial (Fin (n + 1)) K) :
      (E q).eval₂ (aeval (R := K) y).toRingHom (x 0) =
        aeval (Fin.cases (x 0) (fun i => y i) : Fin (n + 1) → L) q := by
    have h := eval₂_aeval_shearToPolynomial q (0 : Fin (n + 1)) (0 : Fin n → K) y (x 0)
    have inputs : Fin.insertNth 0 (x 0) (fun j => y j + (0 : Fin n → K) j • x 0) =
        (Fin.cases (x 0) (fun i => y i) : Fin (n + 1) → L) := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    rw [shearToPolynomial_eq_finSucc, linearShear_zero, AlgHom.comp_id, inputs] at h
    exact h
  have root : univariate.eval₂ (aeval (R := K) y).toRingHom (x 0) = 0 := by
    have xy : Fin.insertNth 0 (x 0) (fun j => y j + s j • x 0) = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [y]
    have hr : raw.eval₂ (aeval (R := K) y).toRingHom (x 0) = 0 := by
      unfold raw
      rw [AlgHom.toRingHom_eq_coe, eval₂_aeval_shearToPolynomial, xy, relZero]
    unfold univariate
    rw [Polynomial.eval₂_mul, hr, mul_zero]
  refine ⟨s, p, pNe, degreeP, ?_⟩
  intro q
  constructor
  · intro zero
    let target := FractionRing L
    let embed := algebraMap L target
    let coeffs := (aeval (R := K) y).toRingHom
    have hmap (u : Polynomial (MvPolynomial (Fin n) K)) (hu : u.eval₂ coeffs (x 0) = 0) :
        u.eval₂ (embed.comp coeffs) (embed (x 0)) = 0 := by
      rw [← Polynomial.hom_eval₂, hu, map_zero]
    have div := dvd_of_monic_irreducible_relation (embed.comp coeffs)
      ((IsFractionRing.injective L target).comp faithful) (embed (x 0))
      monic polyIrr (hmap _ root) (hmap _ ((vanish q).trans zero))
    obtain ⟨t, fact⟩ := div
    exact ⟨E.symm t, by
      calc
        q = E.symm (E q) := (E.symm_apply_apply q).symm
        _ = p * E.symm t := by rw [fact, map_mul]⟩
  · rintro ⟨z, rfl⟩
    rw [map_mul, ← vanish p, show E p = univariate from E.apply_symm_apply univariate, root, zero_mul]

end Undec.SingleConstraint
