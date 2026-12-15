module

public import Undec.SingleConstraint.BinaryFactorization

/-! Divisor multiplicities of binary forms and the Pauli root bound. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Matrix

variable {K : Type} [Field K]

@[simp] theorem eval_binaryLinearForm (u z : Fin 2 → K) :
    eval z (binaryLinearForm u) = u 0 * z 0 + u 1 * z 1 := by
  simp [binaryLinearForm]

theorem binaryLinearForm_irreducible {u : Fin 2 → K} (hu : u ≠ 0) :
    Irreducible (binaryLinearForm u) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · exact (binaryLinearForm_isHomogeneous u).totalDegree (binaryLinearForm_ne_zero hu)
  · intro a ha
    apply isUnit_iff_ne_zero.mpr
    intro hz
    subst a
    apply binaryLinearForm_ne_zero hu
    ext e
    simpa using ha e

/-- If the coefficient determinant vanishes, the second column is a scalar multiple of the first. -/
theorem binaryRootDet_smul_of_zero {u v : Fin 2 → K} (hu : u ≠ 0)
    (h : binaryRootDet u v = 0) : ∃ c : K, v = c • u := by
  have hm := sub_eq_zero.mp h
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro he
      apply hu
      funext i
      fin_cases i
      · exact h₀
      · exact he
    have hv₀ : v 0 = 0 := (mul_eq_zero.mp (by simpa only [h₀, zero_mul] using hm.symm)).resolve_left h₁
    refine ⟨v 1 / u 1, ?_⟩
    funext i
    fin_cases i
    · change v 0 = v 1 / u 1 * u 0
      rw [hv₀, h₀, mul_zero]
    · exact (div_mul_cancel₀ _ h₁).symm
  · refine ⟨v 0 / u 0, ?_⟩
    funext i
    fin_cases i
    · exact (div_mul_cancel₀ _ h₀).symm
    · change v 1 = v 0 / u 0 * u 1
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff h₀).2
      linear_combination hm

/-- A nonzero linear form divides another linear form exactly when their coefficient determinant vanishes. -/
theorem binaryLinearForm_dvd_iff {u v : Fin 2 → K} (hu : u ≠ 0) :
    binaryLinearForm u ∣ binaryLinearForm v ↔ binaryRootDet u v = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have h := congrArg (eval (![-u 1, u 0] : Fin 2 → K)) hp
    simp only [map_mul, eval_binaryLinearForm, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have e : u 0 * -u 1 + u 1 * u 0 = 0 := by ring
    rw [e, zero_mul] at h
    unfold binaryRootDet
    linear_combination h
  · intro h
    obtain ⟨c, rfl⟩ := binaryRootDet_smul_of_zero hu h
    exact ⟨C c, (binaryLinearForm_smul c u).trans (mul_comm _ _)⟩

open scoped Classical in
theorem emultiplicity_binaryLinearForm {u v : Fin 2 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    emultiplicity (binaryLinearForm u) (binaryLinearForm v) =
      if binaryRootDet u v = 0 then 1 else 0 := by
  classical
  by_cases h : binaryRootDet u v = 0
  · rw [ite_eq_left h]
    have hui := binaryLinearForm_irreducible hu
    have hvi := binaryLinearForm_irreducible hv
    have assoc := (hui.dvd_irreducible_iff_associated hvi).mp ((binaryLinearForm_dvd_iff hu).mpr h)
    rw [emultiplicity_eq_of_associated_right assoc.symm]
    exact (FiniteMultiplicity.of_prime_left hui.prime hui.ne_zero).emultiplicity_self
  · rw [ite_eq_right h, emultiplicity_eq_zero, binaryLinearForm_dvd_iff hu]
    exact h

/-- The multiplicity of a linear divisor is the number of listed factors of the same projective root. -/
theorem emultiplicity_binaryLinearForm_prod {ι : Type*} [Fintype ι] {u : Fin 2 → K} (hu : u ≠ 0)
    (factors : ι → Fin 2 → K) (hf : ∀ i, factors i ≠ 0) :
    emultiplicity (binaryLinearForm u) (∏ i, binaryLinearForm (factors i)) =
      (Nat.card {i : ι // binaryRootDet u (factors i) = 0} : ℕ∞) := by
  classical
  rw [Finset.emultiplicity_prod (binaryLinearForm_irreducible hu).prime]
  simp_rw [emultiplicity_binaryLinearForm hu (hf _)]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Substitution by an invertible two-by-two matrix as an algebra automorphism. -/
noncomputable def binarySubstitutionEquiv (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K := by
  have h₁ : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have h₂ : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  refine AlgEquiv.ofAlgHom (binarySubstitution K g.val) (binarySubstitution K g⁻¹.val) ?_ ?_
  · rw [binarySubstitution_comp, h₁, binarySubstitution_one]
  · rw [binarySubstitution_comp, h₂, binarySubstitution_one]

@[simp] theorem binarySubstitutionEquiv_apply (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) : binarySubstitutionEquiv g p = binarySubstitution K g.val p := rfl

/-- Substitution preserves the multiplicities of the transported projective roots. -/
theorem emultiplicity_binaryLinearForm_of_substitution (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) (stable : binarySubstitution K g.val p = p) (u : Fin 2 → K) :
    emultiplicity (binaryLinearForm (u ᵥ* g.val)) p = emultiplicity (binaryLinearForm u) p := by
  have h := emultiplicity_map_eq (a := binaryLinearForm u) (b := p) (binarySubstitutionEquiv g)
  simpa only [binarySubstitutionEquiv_apply, binarySubstitution_binaryLinearForm, stable] using h

/-- Moving a root by a symmetry of the form bounds its multiplicity by half the degree. -/
theorem binaryRoot_count_le_of_moved {j : ℕ} (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (factors : Fin (2 * j) → Fin 2 → K) (hf : ∀ i, factors i ≠ 0)
    {u : Fin 2 → K} (hu : u ≠ 0) (moved : binaryRootDet u (u ᵥ* g.val) ≠ 0)
    (stable : binarySubstitution K g.val (∏ i, binaryLinearForm (factors i)) =
      ∏ i, binaryLinearForm (factors i)) :
    Nat.card {i : Fin (2 * j) // binaryRootDet u (factors i) = 0} ≤ j := by
  classical
  let v := u ᵥ* g.val
  have hv : v ≠ 0 := by
    intro h
    apply moved
    change binaryRootDet u v = 0
    simp [h, binaryRootDet]
  have same := emultiplicity_binaryLinearForm_of_substitution g _ stable u
  change emultiplicity (binaryLinearForm v) _ = _ at same
  rw [emultiplicity_binaryLinearForm_prod hv factors hf, emultiplicity_binaryLinearForm_prod hu factors hf] at same
  have hcards : Nat.card {i : Fin (2 * j) // binaryRootDet v (factors i) = 0} =
      Nat.card {i : Fin (2 * j) // binaryRootDet u (factors i) = 0} := by exact_mod_cast same
  let A := Finset.univ.filter (fun i => binaryRootDet u (factors i) = 0)
  let B := Finset.univ.filter (fun i => binaryRootDet v (factors i) = 0)
  have disjoint : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hA hB
    have hiA := (binaryLinearForm_dvd_iff hu).mpr (Finset.mem_filter.mp hA).2
    have hiB := (binaryLinearForm_dvd_iff hv).mpr (Finset.mem_filter.mp hB).2
    have ha := ((binaryLinearForm_irreducible hu).dvd_irreducible_iff_associated
      (binaryLinearForm_irreducible (hf i))).mp hiA
    have hb := ((binaryLinearForm_irreducible hv).dvd_irreducible_iff_associated
      (binaryLinearForm_irreducible (hf i))).mp hiB
    exact moved ((binaryLinearForm_dvd_iff hu).mp (ha.trans hb.symm).dvd)
  have cap : (A ∪ B).card ≤ 2 * j := by simpa using Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint disjoint] at cap
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcards ⊢
  change B.card = A.card at hcards
  change A.card ≤ j
  omega

/-- A coordinate swap and a sign change have no shared projective fixed point. -/
theorem binaryRootDet_ne_zero_swap_or_sign [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {u : Fin 2 → K} (hu : u ≠ 0) :
    binaryRootDet u (u ᵥ* (a • !![0, 1; 1, 0])) ≠ 0 ∨
      binaryRootDet u (u ᵥ* (b • !![1, 0; 0, -1])) ≠ 0 := by
  have hswap : binaryRootDet u (u ᵥ* (a • !![0, 1; 1, 0])) = a * (u 0 ^ 2 - u 1 ^ 2) := by
    simp [binaryRootDet, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.smul_apply]
    ring
  have hsign : binaryRootDet u (u ᵥ* (b • !![1, 0; 0, -1])) = -(2 * b * (u 0 * u 1)) := by
    simp [binaryRootDet, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.smul_apply]
    ring
  rw [hswap, hsign]
  by_cases hprod : u 0 * u 1 = 0
  · left
    apply mul_ne_zero ha
    intro heq
    apply hu
    have hsq := sub_eq_zero.mp heq
    have hz : u 0 = 0 ∧ u 1 = 0 := by
      rcases mul_eq_zero.mp hprod with h₀ | h₁
      · exact ⟨h₀, eq_zero_of_pow_eq_zero (show u 1 ^ 2 = 0 by simpa [h₀] using hsq.symm)⟩
      · exact ⟨eq_zero_of_pow_eq_zero (show u 0 ^ 2 = 0 by simpa [h₁] using hsq), h₁⟩
    funext i
    fin_cases i
    · exact hz.1
    · exact hz.2
  · exact Or.inr (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hb) hprod))

/-- A binary form fixed by scalar multiples of the two Pauli generators has balanced root counts. -/
theorem binaryRoot_count_le_of_swap_sign [CharZero K] {j : ℕ} (p : BinaryForm K (2 * j))
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hg₁ : g₁.val = a • !![0, 1; 1, 0]) (hg₂ : g₂.val = b • !![1, 0; 0, -1])
    (stable₁ : binarySubstitute (2 * j) g₁.val p = p)
    (stable₂ : binarySubstitute (2 * j) g₂.val p = p)
    (factors : Fin (2 * j) → Fin 2 → K) (hf : ∀ i, factors i ≠ 0)
    (hp : (∏ i, binaryLinearForm (factors i)) = p.val) (u : Fin 2 → K) (hu : u ≠ 0) :
    Nat.card {i : Fin (2 * j) // binaryRootDet u (factors i) = 0} ≤ j := by
  have stable (g : Matrix.SpecialLinearGroup (Fin 2) K)
      (h : binarySubstitute (2 * j) g.val p = p) :
      binarySubstitution K g.val (∏ i, binaryLinearForm (factors i)) =
        ∏ i, binaryLinearForm (factors i) := by
    rw [hp]
    exact congrArg Subtype.val h
  have h := binaryRootDet_ne_zero_swap_or_sign ha hb hu
  rw [← hg₁, ← hg₂] at h
  exact h.elim (fun h₁ => binaryRoot_count_le_of_moved g₁ factors hf hu h₁ (stable g₁ stable₁))
    (fun h₂ => binaryRoot_count_le_of_moved g₂ factors hf hu h₂ (stable g₂ stable₂))

end Undec.SingleConstraint
