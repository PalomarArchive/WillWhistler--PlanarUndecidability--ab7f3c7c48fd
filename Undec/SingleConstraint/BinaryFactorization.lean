module

public import Undec.SingleConstraint.BinaryCoordinates

/-! Factoring binary forms into linear forms over an algebraically closed field. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Matrix

variable {K : Type} [Field K]

theorem binaryRootDet_vecMul (u v : Fin 2 → K) (g : Matrix (Fin 2) (Fin 2) K) :
    binaryRootDet (u ᵥ* g) (v ᵥ* g) = binaryRootDet u v * g.det := by
  simp only [binaryRootDet, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem binaryRootDet_swap (u v : Fin 2 → K) : binaryRootDet u v = -binaryRootDet v u := by
  unfold binaryRootDet
  ring

@[simp] theorem binaryRootDet_self (u : Fin 2 → K) : binaryRootDet u u = 0 := by
  unfold binaryRootDet
  ring

theorem binaryLinearForm_smul (t : K) (u : Fin 2 → K) :
    binaryLinearForm (t • u) = C t * binaryLinearForm u := by
  simp only [binaryLinearForm, Pi.smul_apply, smul_eq_mul, map_mul, mul_add, mul_assoc]

theorem binaryAffine_binaryLinearForm (u : Fin 2 → K) :
    binaryAffine K (binaryLinearForm u) = Polynomial.C (u 0) * Polynomial.X + Polynomial.C (u 1) := by
  simp [binaryLinearForm, algHom_C]

theorem binaryLinearForm_isHomogeneous (u : Fin 2 → K) : (binaryLinearForm u).IsHomogeneous 1 :=
  ((isHomogeneous_X K 0).C_mul _).add ((isHomogeneous_X K 1).C_mul _)

theorem binaryLinearForm_ne_zero {u : Fin 2 → K} (nonzero : u ≠ 0) : binaryLinearForm u ≠ 0 := by
  intro zero
  have h := congrArg (binaryAffine K) zero
  rw [binaryAffine_binaryLinearForm, map_zero] at h
  have h₀ := congrArg (fun p : Polynomial K => p.coeff 1) h
  have h₁ := congrArg (fun p : Polynomial K => p.coeff 0) h
  simp at h₀ h₁
  apply nonzero
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem exists_liftAffine (n : ℕ) (f : Polynomial K) (degree : f.natDegree ≤ n) :
    ∃ p : BinaryForm K n, binaryAffine K p.val = f := by
  let p := (binaryCoefficients (K := K) n).symm (fun i => f.coeff i)
  refine ⟨p, ?_⟩
  have agree := (binaryCoefficients (K := K) n).apply_symm_apply (fun i => f.coeff i)
  apply Polynomial.ext
  intro i
  by_cases hi : i < n + 1
  · exact congrFun agree ⟨i, hi⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          have := binaryAffine_degree_le p.property
          omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]

set_option maxHeartbeats 550000 in
private theorem exists_linear_factor [IsAlgClosed K] {n : ℕ} (p : BinaryForm K (n + 1))
    (nonzero : p.val ≠ 0) :
    ∃ (u : Fin 2 → K) (v : BinaryForm K n), u ≠ 0 ∧ v.val ≠ 0 ∧
      p.val = binaryLinearForm u * v.val := by
  let f := binaryAffine K p.val
  have fNe : f ≠ 0 := by
    intro zero
    have same : binaryAffine K p.val = binaryAffine K (0 : BinaryForm K (n + 1)).val :=
      zero.trans (map_zero (binaryAffine K)).symm
    have vanished : p = 0 := binaryAffine_injective (n + 1) same
    exact nonzero (congrArg Subtype.val vanished)
  have gFactor : ∃ (u : Fin 2 → K) (g : Polynomial K), u ≠ 0 ∧ g.natDegree ≤ n ∧
      f = binaryAffine K (binaryLinearForm u) * g := by
    by_cases d : f.natDegree = 0
    · refine ⟨![0, 1], f, ?_, by omega, ?_⟩
      · intro zero
        have h := congrFun zero (1 : Fin 2)
        exact one_ne_zero h
      · simp [binaryAffine_binaryLinearForm]
    · have degreeNe : f.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree fNe]
        exact_mod_cast d
      obtain ⟨x, root⟩ := IsAlgClosed.exists_root f degreeNe
      obtain ⟨g, writes⟩ := Polynomial.dvd_iff_isRoot.mpr root
      have gNe : g ≠ 0 := by
        intro zero
        exact fNe (by rw [writes, zero, mul_zero])
      have degree := binaryAffine_degree_le p.property
      change f.natDegree ≤ n + 1 at degree
      rw [writes, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) gNe,
        Polynomial.natDegree_X_sub_C] at degree
      refine ⟨![1, -x], g, ?_, by omega, ?_⟩
      · intro zero
        have h := congrFun zero (0 : Fin 2)
        exact one_ne_zero h
      · rw [binaryAffine_binaryLinearForm]
        simpa [sub_eq_add_neg] using writes
  obtain ⟨u, g, uNe, degree, reads⟩ := gFactor
  obtain ⟨v, hv⟩ := exists_liftAffine n g degree
  let prod : BinaryForm K (n + 1) := ⟨binaryLinearForm u * v.val, by
    change (binaryLinearForm u * v.val).IsHomogeneous (n + 1)
    simpa only [Nat.add_comm] using (binaryLinearForm_isHomogeneous u).mul v.property⟩
  have proof : p = prod := by
    apply binaryAffine_injective (n + 1)
    change f = binaryAffine K (binaryLinearForm u * v.val)
    rwa [map_mul, hv]
  have eq : p.val = binaryLinearForm u * v.val := congrArg Subtype.val proof
  refine ⟨u, v, uNe, ?_, eq⟩
  intro zero
  exact nonzero (by rw [eq, zero, mul_zero])

private theorem exists_factorization_with_scalar [IsAlgClosed K] (n : ℕ) (p : BinaryForm K n)
    (nonzero : p.val ≠ 0) :
    ∃ (c : K) (f : Fin n → Fin 2 → K), c ≠ 0 ∧ (∀ i, f i ≠ 0) ∧
      p.val = C c * ∏ i, binaryLinearForm (f i) := by
  induction n with
  | zero =>
      have h : p.val.IsHomogeneous 0 := p.property
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
      refine ⟨p.val.coeff 0, Fin.elim0, ?_, fun i => Fin.elim0 i, ?_⟩
      · intro zero
        exact nonzero (by rw [h, zero, map_zero])
      · simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h
  | succ n ih =>
      obtain ⟨u, v, uNe, vNe, step⟩ := exists_linear_factor p nonzero
      obtain ⟨c, f, cNe, fNe, reads⟩ := ih v vNe
      refine ⟨c, Fin.cons u f, cNe, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact uNe
        · exact fNe j
      · simp only [step, reads, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ring

/-- Every nonzero binary form of positive degree has a factorization into
exactly that many nonzero linear forms. -/
theorem exists_binaryFactorization [IsAlgClosed K] {n : ℕ} (positive : 0 < n) (p : BinaryForm K n)
    (nonzero : p.val ≠ 0) :
    ∃ f : Fin n → Fin 2 → K, (∀ i, f i ≠ 0) ∧ (∏ i, binaryLinearForm (f i)) = p.val := by
  cases n with
  | zero => omega
  | succ n =>
      obtain ⟨c, f, cNe, fNe, reads⟩ := exists_factorization_with_scalar (n + 1) p nonzero
      refine ⟨Fin.cons (c • f 0) (fun i => f i.succ), ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact smul_ne_zero cNe (fNe 0)
        · exact fNe j.succ
      · simp only [reads, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, binaryLinearForm_smul, mul_assoc]

end Undec.SingleConstraint
