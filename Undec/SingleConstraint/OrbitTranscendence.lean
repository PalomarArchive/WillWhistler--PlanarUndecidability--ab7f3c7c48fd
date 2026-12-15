module

public import Undec.SingleConstraint.GenericOrbitCoefficients
public import Undec.SingleConstraint.DeterminantOneCoordinates
public import Undec.SingleConstraint.OrbitRatios

/-! Transcendence of the coefficients of a binary form with three fixed roots. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Cardinal IntermediateField.algebraAdjoinAdjoin

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private abbrev coefficientField (K : Type) [Field K] [Algebra K L]
    (p : Polynomial L) (n : ℕ) :=
  IntermediateField.adjoin K (Set.range (fun i : Fin (n + 1) => p.coeff i))

private theorem lift_coefficients (p : Polynomial L) (n : ℕ) (bound : p.natDegree ≤ n) :
    ∃ q : Polynomial (coefficientField K p n), q.map (algebraMap (coefficientField K p n) L) = p := by
  let value (i : Fin (n + 1)) : coefficientField K p n :=
    ⟨p.coeff i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine ⟨∑ i : Fin (n + 1), Polynomial.monomial (i : ℕ) (value i), ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  by_cases hi : i < n + 1
  · let j : Fin (n + 1) := ⟨i, hi⟩
    have same (k : Fin (n + 1)) : k.val = i ↔ k = j :=
      ⟨fun eq => Fin.ext eq, fun eq => congrArg Fin.val eq⟩
    simp [Polynomial.coeff_monomial, same, value, j]
  · have different (k : Fin (n + 1)) : k.val ≠ i := by
      have := k.isLt
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
    simp [Polynomial.coeff_monomial, different]

private theorem affine_degree_le {p : MvPolynomial (Fin 2) K} {n : ℕ} (hp : p.IsHomogeneous n)
    (a b c d : L) : (affineMatrixSubstitution a b c d p).natDegree ≤ n := by
  rw [affineMatrixSubstitution_eq_binaryAffine]
  let pL : BinaryForm L n := ⟨MvPolynomial.map (algebraMap K L) p, hp.map _⟩
  exact binaryAffine_degree_le (binarySubstitute n !![a, b; c, d] pL).property

private theorem algebraic_ratios {p : MvPolynomial (Fin 2) K} {n : ℕ} (hp : p.IsHomogeneous n)
    (nonzero : p ≠ 0) (factors : X 0 * X 1 * (X 0 + X 1) ∣ p)
    {a b c d : L} (ha : a ≠ 0) (hc : c ≠ 0) (hac : a + c ≠ 0) (det : a * d - b * c ≠ 0) :
    let E := coefficientField K (affineMatrixSubstitution a b c d p) n
    IsAlgebraic E (b / a) ∧ IsAlgebraic E (c / a) ∧ IsAlgebraic E (d / a) := by
  dsimp only
  let orbit := affineMatrixSubstitution a b c d p
  let E := coefficientField K orbit n
  obtain ⟨q, reads⟩ := lift_coefficients (K := K) orbit n (affine_degree_le hp a b c d)
  have qNe : q ≠ 0 := by
    intro zero
    rw [zero, Polynomial.map_zero] at reads
    exact affineMatrixSubstitution_ne_zero det hp nonzero reads.symm
  have split :
      (Polynomial.C a * Polynomial.X + Polynomial.C b) *
        (Polynomial.C c * Polynomial.X + Polynomial.C d) *
        (Polynomial.C (a + c) * Polynomial.X + Polynomial.C (b + d)) ∣ orbit := by
    obtain ⟨r, identity⟩ := factors
    refine ⟨affineMatrixSubstitution a b c d r, ?_⟩
    simp only [orbit, identity, map_mul, map_add,
      affineMatrixSubstitution_X_zero, affineMatrixSubstitution_X_one]
    ring
  have first : IsAlgebraic E (b / a) := by
    apply isAlgebraic_div_of_linear_dvd ha qNe
    rw [reads]
    exact (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans split)
  have second : IsAlgebraic E (d / c) := by
    apply isAlgebraic_div_of_linear_dvd hc qNe
    rw [reads]
    exact (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans split)
  have third : IsAlgebraic E ((b + d) / (a + c)) := by
    apply isAlgebraic_div_of_linear_dvd hac qNe
    rw [reads]
    exact (dvd_mul_left _ _).trans split
  exact ⟨first, isAlgebraic_offDiagonalRatios ha hc hac det first second third⟩

private theorem isAlgebraic_aeval_of_isAlgebraic {E : Type} [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] {σ : Type*} {x : σ → L} (hx : ∀ i, IsAlgebraic E (x i))
    (p : MvPolynomial σ K) : IsAlgebraic E (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      rw [aeval_C, IsScalarTower.algebraMap_apply K E L]
      exact isAlgebraic_algebraMap _
  | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
  | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact hp.mul (hx i)

private theorem fractionRing_isAlgebraic_of_free {n : ℕ}
    (E : IntermediateField K (FractionRing (MvPolynomial (Fin n) K)))
    (free : ∀ i : Fin n, IsAlgebraic E (genericFree K i)) :
    Algebra.IsAlgebraic E (FractionRing (MvPolynomial (Fin n) K)) := by
  let B := MvPolynomial (Fin n) K
  let F := FractionRing B
  have specialize : aeval (genericFree K (n := n)) = IsScalarTower.toAlgHom K B F := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  have alg (p : B) : IsAlgebraic E (algebraMap B F p) := by
    change IsAlgebraic E ((IsScalarTower.toAlgHom K B F) p)
    rw [← specialize]
    exact isAlgebraic_aeval_of_isAlgebraic free p
  constructor
  intro z
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors B) z
  rw [IsFractionRing.mk'_eq_div]
  rw [div_eq_mul_inv]
  exact (alg p).mul (alg q).inv

private theorem trdeg_adjoin_of_free {n : ℕ} {S : Set (FractionRing (MvPolynomial (Fin n) K))}
    (free : ∀ i : Fin n, IsAlgebraic (IntermediateField.adjoin K S) (genericFree K i)) :
    Algebra.trdeg K (Algebra.adjoin K S) = n := by
  let F := FractionRing (MvPolynomial (Fin n) K)
  let E := IntermediateField.adjoin K S
  let B := Algebra.adjoin K S
  let : Algebra.IsAlgebraic E F := fractionRing_isAlgebraic_of_free E free
  let : FaithfulSMul K B := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K B).injective
  let : FaithfulSMul K E := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K E).injective
  let : FaithfulSMul E F := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E F).injective
  calc
    Algebra.trdeg K B = Algebra.trdeg K B + Algebra.trdeg B E := by
      rw [trdeg_eq_zero (R := B) (A := E), add_zero]
    _ = Algebra.trdeg K E := trdeg_add_eq K B
    _ = Algebra.trdeg K E + Algebra.trdeg E F := by
      rw [trdeg_eq_zero (R := E) (A := F), add_zero]
    _ = Algebra.trdeg K F := trdeg_add_eq K E
    _ = n := trdeg_fractionRing_mvPolynomial K n

private theorem genericFree_add_ne_zero {n : ℕ} {i j : Fin n} (different : i ≠ j) :
    genericFree K i + genericFree K j ≠ 0 := by
  intro zero
  have eq : (X i + X j : MvPolynomial (Fin n) K) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
    rwa [map_add, map_zero]
  have h := congrArg (fun p : MvPolynomial (Fin n) K =>
    eval (fun k => if k = i then 1 else 0) p) eq
  simp [map_zero, map_add, eval_X, different.symm] at h

private theorem genericMatrix_det_ne_zero :
    genericFree K (0 : Fin 4) * genericFree K 3 - genericFree K 1 * genericFree K 2 ≠ 0 := by
  intro zero
  have eq : (X 0 * X 3 - X 1 * X 2 : MvPolynomial (Fin 4) K) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K))
    rwa [map_sub, map_mul, map_mul, map_zero]
  have h := congrArg (fun p : MvPolynomial (Fin 4) K => eval (![1, 0, 0, 1] : Fin 4 → K) p) eq
  simp only [map_sub, map_mul, map_zero, eval_X] at h
  change (1 : K) * 1 - 0 * 0 = 0 at h
  simp at h

/-- The coefficient functions on the space of all matrices. -/
noncomputable def genericOrbitCoefficient {n : ℕ} (p : BinaryForm K n) (i : Fin (n + 1)) :
    MvPolynomial (Fin 4) K := (genericAffineOrbit p.val).coeff i

/-- The restriction of the coefficient functions to determinant one. -/
noncomputable def detOneOrbitCoefficient {n : ℕ} (p : BinaryForm K n) (i : Fin (n + 1)) :
    GenericDetOne K := aeval (genericDetOneEntries K) (genericOrbitCoefficient p i)

/-- With three fixed distinct linear factors, the orbit coefficient
algebra on determinant-one matrices has transcendence degree three. -/
theorem trdeg_detOneOrbitCoefficients {n : ℕ} (p : BinaryForm K n) (nonzero : p.val ≠ 0)
    (factors : X 0 * X 1 * (X 0 + X 1) ∣ p.val) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range (detOneOrbitCoefficient p))) = 3 := by
  let a := genericDetOneEntries K 0
  let b := genericDetOneEntries K 1
  let c := genericDetOneEntries K 2
  let d := genericDetOneEntries K 3
  have ha : a ≠ 0 := genericFree_ne_zero K 0
  have hc : c ≠ 0 := genericFree_ne_zero K 2
  have hac : a + c ≠ 0 := genericFree_add_ne_zero (K := K) (i := (0 : Fin 3)) (j := 2) (by decide)
  have det : a * d - b * c = 1 := by
    change genericDetOneEntries K 0 * genericDetOneEntries K 3 -
      genericDetOneEntries K 1 * genericDetOneEntries K 2 = 1
    rw [genericDetOneEntries_det, add_sub_cancel_left]
  have detNe : a * d - b * c ≠ 0 := det.trans_ne one_ne_zero
  obtain ⟨rab, rac, rad⟩ := algebraic_ratios p.property nonzero factors ha hc hac detNe
  obtain ⟨aa, ab, ac, _⟩ := isAlgebraic_entries_of_unitDeterminant ha det rab rac rad
  have reads (i : Fin (n + 1)) :
      detOneOrbitCoefficient p i = (affineMatrixSubstitution a b c d p.val).coeff i :=
    aeval_genericAffineOrbit_coeff (genericDetOneEntries K) p.val i
  rw [show detOneOrbitCoefficient p = _ from funext reads]
  apply trdeg_adjoin_of_free
  intro i
  fin_cases i
  · exact aa
  · exact ab
  · exact ac

/-- With three fixed distinct linear factors, the orbit coefficient
algebra on all matrices has transcendence degree four. -/
theorem trdeg_genericOrbitCoefficients {n : ℕ} (positive : 0 < n) (p : BinaryForm K n)
    (nonzero : p.val ≠ 0) (factors : X 0 * X 1 * (X 0 + X 1) ∣ p.val) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range (genericOrbitCoefficient p))) = 4 := by
  let F := FractionRing (MvPolynomial (Fin 4) K)
  let x : Fin 4 → F := genericFree K
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let q := affineMatrixSubstitution a b c d p.val
  let f (i : Fin (n + 1)) := q.coeff i
  let E := coefficientField K q n
  have ha : a ≠ 0 := genericFree_ne_zero K 0
  have hc : c ≠ 0 := genericFree_ne_zero K 2
  have hac : a + c ≠ 0 := genericFree_add_ne_zero (K := K) (i := (0 : Fin 4)) (j := 2) (by decide)
  have det : a * d - b * c ≠ 0 := genericMatrix_det_ne_zero (K := K)
  obtain ⟨rab, rac, rad⟩ := algebraic_ratios p.property nonzero factors ha hc hac det
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), q.coeff i ≠ 0 := by
    by_contra! vanish
    apply affineMatrixSubstitution_ne_zero det p.property nonzero
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    by_cases h : i < n + 1
    · exact vanish ⟨i, h⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (affine_degree_le p.property a b c d) (by omega))
  let y : Fin 4 → F := ![1, b / a, c / a, d / a]
  have ratios (j : Fin 4) : IsAlgebraic E (y j) := by
    fin_cases j
    · change IsAlgebraic E (1 : F)
      exact isAlgebraic_one
    · exact rab
    · exact rac
    · exact rad
  have y_scale : (fun j => a * y j) = x := by
    funext j
    fin_cases j
    · exact mul_one _
    · exact mul_div_cancel₀ _ ha
    · exact mul_div_cancel₀ _ ha
    · exact mul_div_cancel₀ _ ha
  have reads (j : Fin (n + 1)) : aeval x (genericOrbitCoefficient p j) = f j :=
    aeval_genericAffineOrbit_coeff x p.val j
  have scale : q.coeff i = a^n * aeval y (genericOrbitCoefficient p i) := by
    change f i = _
    rw [← reads i, ← y_scale]
    exact aeval_scale_homogeneous (genericAffineOrbit_coeff_homogeneous p.property i) y a
  have normalized := isAlgebraic_aeval_of_isAlgebraic ratios (genericOrbitCoefficient p i)
  have normalizedNe : aeval y (genericOrbitCoefficient p i) ≠ 0 := by
    intro h
    exact hi (by rw [scale, h, mul_zero])
  have scaled : IsAlgebraic E (a^n * aeval y (genericOrbitCoefficient p i)) := by
    rw [← scale]
    exact isAlgebraic_algebraMap (⟨q.coeff i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E)
  obtain ⟨aa, ab, ac, ad⟩ :=
    isAlgebraic_entries_of_scaledCoefficient ha positive normalizedNe rab rac rad scaled normalized
  let B := Algebra.adjoin K (Set.range (genericOrbitCoefficient p))
  have coeffMap : B.map (aeval x) = Algebra.adjoin K (Set.range f) := by
    unfold B
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    congr 2
    exact funext reads
  have injective : Function.Injective (aeval (R := K) x) := by
    have specializes : aeval x = IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) F := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [aeval_X]
      rfl
    rw [specializes]
    exact IsFractionRing.injective (MvPolynomial (Fin 4) K) F
  change Algebra.trdeg K B = _
  rw [(B.equivMapOfInjective (aeval x) injective).trdeg_eq, coeffMap]
  apply trdeg_adjoin_of_free
  intro j
  fin_cases j
  · exact aa
  · exact ab
  · exact ac
  · exact ad

end Undec.SingleConstraint
