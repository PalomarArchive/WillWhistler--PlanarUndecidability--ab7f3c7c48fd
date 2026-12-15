module

public import Undec.SingleConstraint.RootInvariantDescent
public import Undec.SingleConstraint.BinaryPairings

/-! Determinant products over pairings of the linear factors. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Matrix

variable {K : Type} [Field K] {j : ℕ}

private noncomputable def rootDetPolynomial (a b : Fin (2 * j)) :
    MvPolynomial (Fin (2 * j) × Fin 2) K :=
  X (a, 0) * X (b, 1) - X (a, 1) * X (b, 0)

private noncomputable def rootMatchingPolynomial (j k : ℕ) : MvPolynomial (Fin (2 * j) × Fin 2) K :=
  ∑ e : BinaryPairing j, (∏ i : Fin j, (rootDetPolynomial (e (i, 0)) (e (i, 1))) ^ 2)^k

private noncomputable def slopeMatchingTerm (e : BinaryPairing j) : MvPolynomial (Fin (2 * j)) K :=
  ∏ i : Fin j, (X (e (i, 1)) - X (e (i, 0)))^2

private noncomputable def slopeMatchingPolynomial (j k : ℕ) : MvPolynomial (Fin (2 * j)) K :=
  ∑ e : BinaryPairing j, slopeMatchingTerm e ^ k

private theorem slopeMatchingPolynomial_symmetric (j k : ℕ) :
    (slopeMatchingPolynomial (K := K) j k).IsSymmetric := by
  intro σ
  let reorder : BinaryPairing j ≃ BinaryPairing j := Equiv.equivCongr (Equiv.refl _) σ
  have term (e : BinaryPairing j) :
      rename σ (slopeMatchingTerm (K := K) e) = slopeMatchingTerm (reorder e) := by
    simp only [slopeMatchingTerm, map_prod, map_pow, map_sub, rename_X]
    rfl
  simp only [slopeMatchingPolynomial, map_sum, map_pow, term]
  exact Equiv.sum_comp reorder (fun e => slopeMatchingTerm e ^ k)

private theorem degreeOf_slopeMatchingTerm (e : BinaryPairing j) (r : Fin (2 * j)) :
    (slopeMatchingTerm (K := K) e).degreeOf r ≤ 2 := by
  have edge (a b : Fin (2 * j)) : (X b - X a : MvPolynomial (Fin (2 * j)) K).degreeOf r ≤ 1 :=
    (degreeOf_sub_le r _ _).trans (max_le (by rw [degreeOf_X]; split_ifs <;> omega)
      (by rw [degreeOf_X]; split_ifs <;> omega))
  let s := (e.symm r).1
  have absent (i : Fin j) (different : i ≠ s) (b : Fin 2) : r ≠ e (i, b) := by
    intro eq
    have h := congrArg (fun t => (e.symm t).1) eq
    exact different (by simpa [s] using h.symm)
  refine (degreeOf_prod_le r _ _).trans ?_
  rw [Finset.sum_eq_single s]
  · exact (degreeOf_pow_le r _ _).trans (Nat.mul_le_mul_left _ (edge _ _))
  · intro i _ different
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_pow_le r _ _).trans ?_
    have zero := degreeOf_sub_le r (X (e (i, 1)) : MvPolynomial (Fin (2 * j)) K) (X (e (i, 0)))
    rw [degreeOf_X_of_ne (absent i different 1), degreeOf_X_of_ne (absent i different 0), max_self] at zero
    exact (Nat.mul_le_mul_left _ zero).trans_eq (Nat.mul_zero _)
  · exact fun h => False.elim (h (Finset.mem_univ s))

private theorem degreeOf_slopeMatchingPolynomial (j k : ℕ) (r : Fin (2 * j)) :
    (slopeMatchingPolynomial (K := K) j k).degreeOf r ≤ 2 * k := by
  apply (degreeOf_sum_le r _ _).trans
  apply Finset.sup_le
  intro e _
  calc
    _ ≤ k * 2 := (degreeOf_pow_le r _ _).trans (Nat.mul_le_mul_left _ (degreeOf_slopeMatchingTerm e r))
    _ = _ := Nat.mul_comm _ _

private theorem aeval_rootMatchingPolynomial (k : ℕ) (rows : Fin (2 * j) → Fin 2 → K) :
    aeval (R := K) (fun x : Fin (2 * j) × Fin 2 => rows x.1 x.2) (rootMatchingPolynomial j k) =
      ∑ e : BinaryPairing j, binaryMatchingValue rows e ^ k := by
  simp only [rootMatchingPolynomial, rootDetPolynomial, binaryMatchingValue, binaryRootDet,
    map_sum, map_prod, map_pow, map_sub, map_mul, aeval_X]

private theorem binaryMatchingValue_scaled (e : BinaryPairing j) (a z : Fin (2 * j) → K) :
    binaryMatchingValue (fun i => ![a i, a i * z i]) e =
      (∏ i, a i)^2 * aeval (R := K) z (slopeMatchingTerm e) := by
  have reads (i : Fin j) :
      binaryRootDet (![a (e (i, 0)), a (e (i, 0)) * z (e (i, 0))] : Fin 2 → K)
        ![a (e (i, 1)), a (e (i, 1)) * z (e (i, 1))] =
        (a (e (i, 0)) * a (e (i, 1))) * (z (e (i, 1)) - z (e (i, 0))) := by
    unfold binaryRootDet
    change a (e (i, 0)) * (a (e (i, 1)) * z (e (i, 1))) -
      (a (e (i, 0)) * z (e (i, 0))) * a (e (i, 1)) = _
    ring
  unfold binaryMatchingValue slopeMatchingTerm
  simp only [reads, map_prod, map_pow, map_sub, aeval_X]
  have edge (i : Fin j) :
      (a (e (i, 0)) * a (e (i, 1)) * (z (e (i, 1)) - z (e (i, 0)))) ^ 2 =
        (a (e (i, 0)) * a (e (i, 1))) ^ 2 * (z (e (i, 1)) - z (e (i, 0))) ^ 2 :=
    mul_pow _ _ _
  simp_rw [edge]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, prod_pairingFactors]

private theorem aeval_rootMatchingPolynomial_scaled (j k : ℕ) (a z : Fin (2 * j) → K) :
    aeval (R := K) (fun x : Fin (2 * j) × Fin 2 => (![a x.1, a x.1 * z x.1] : Fin 2 → K) x.2)
      (rootMatchingPolynomial j k) =
        (∏ r, a r)^(2 * k) * aeval (R := K) z (slopeMatchingPolynomial j k) := by
  rw [aeval_rootMatchingPolynomial k (fun i => ![a i, a i * z i])]
  simp_rw [binaryMatchingValue_scaled, mul_pow, ← pow_mul, ← Finset.mul_sum]
  simp only [slopeMatchingPolynomial, map_sum, map_pow]

private theorem binaryMatchingValue_vecMul (rows : Fin (2 * j) → Fin 2 → K) (e : BinaryPairing j)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    binaryMatchingValue (fun i => rows i ᵥ* g.val) e = binaryMatchingValue rows e := by
  simp only [binaryMatchingValue, binaryRootDet_vecMul, g.property, mul_one]

/-- For each power sum of the squared determinant products, there is
a homogeneous invariant with that value on the product of linear factors. -/
theorem exists_binaryMatchingInvariant [CharZero K] [IsAlgClosed K] {j : ℕ} (positive : 0 < j) (k : ℕ) :
    ∃ q : MvPolynomial (Fin (2 * j + 1)) K, q.IsHomogeneous (2 * k) ∧ IsBinaryInvariant q ∧
      ∀ rows : Fin (2 * j) → Fin 2 → K, aeval (productBinaryCoefficients rows) q =
        ∑ e : BinaryPairing j, binaryMatchingValue rows e ^ k := by
  obtain ⟨q, hom, reads⟩ := exists_rootInvariantDescent (by omega : 0 < 2 * j)
    (rootMatchingPolynomial (K := K) j k) (slopeMatchingPolynomial j k)
    (slopeMatchingPolynomial_symmetric j k) (degreeOf_slopeMatchingPolynomial j k)
    (aeval_rootMatchingPolynomial_scaled j k)
  have evalQ (rows : Fin (2 * j) → Fin 2 → K) := (reads rows).trans (aeval_rootMatchingPolynomial k rows)
  refine ⟨q, hom, ?_, evalQ⟩
  intro g p
  by_cases h : p.val = 0
  · have eq : p = 0 := Subtype.ext h
    rw [eq, map_zero]
  · obtain ⟨rows, _, factored⟩ := exists_binaryFactorization (by omega : 0 < 2 * j) p h
    have before : binaryCoefficients (2 * j) p = productBinaryCoefficients rows := by
      funext i
      change (binaryAffine K p.val).coeff i = _
      rw [← factored]
      rfl
    have afterFactored : (binaryRepresentation (2 * j) g p).val =
        ∏ r, binaryLinearForm (rows r ᵥ* g⁻¹.val) := by
      change binarySubstitution K g⁻¹.val p.val = _
      rw [← factored, map_prod]
      simp only [binarySubstitution_binaryLinearForm]
    have after : binaryCoefficients (2 * j) (binaryRepresentation (2 * j) g p) =
        productBinaryCoefficients (fun r => rows r ᵥ* g⁻¹.val) := by
      funext i
      change (binaryAffine K (binaryRepresentation (2 * j) g p).val).coeff i = _
      rw [afterFactored]
      rfl
    rw [after, before, evalQ, evalQ]
    simp only [binaryMatchingValue_vecMul]

end Undec.SingleConstraint
