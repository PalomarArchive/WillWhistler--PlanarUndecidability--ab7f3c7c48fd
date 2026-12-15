module

public import Undec.SingleConstraint.BinaryPairings
public import Undec.SingleConstraint.BinaryRootMultiplicity

/-! The first matching sum detects a form with exactly two distinct roots. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

variable {K : Type} [Field K] {j : ℕ}

private theorem binaryRootDet_smul_smul (a b : K) (u v : Fin 2 → K) :
    binaryRootDet (a • u) (b • v) = (a * b) * binaryRootDet u v := by
  simp only [binaryRootDet, Pi.smul_apply, smul_eq_mul]
  ring

/-- With two covering root classes all nonzero squared determinant products agree, so the matching sum is nonzero. -/
theorem sum_binaryMatchingValue_ne_zero_of_two_roots [CharZero K]
    (rows : Fin (2 * j) → Fin 2 → K) (hf : ∀ i, rows i ≠ 0)
    (i₀ i₁ : Fin (2 * j))
    (covers : ∀ i, binaryRootDet (rows i₀) (rows i) = 0 ∨ binaryRootDet (rows i₁) (rows i) = 0)
    (witness : ∃ e : BinaryPairing j, binaryMatchingValue rows e ≠ 0) :
    ∑ e : BinaryPairing j, binaryMatchingValue rows e ≠ 0 := by
  classical
  let first (i : Fin (2 * j)) : Prop := binaryRootDet (rows i₀) (rows i) = 0
  let rep (i : Fin (2 * j)) := if first i then rows i₀ else rows i₁
  have proportional (i : Fin (2 * j)) : ∃ a : K, rows i = a • rep i := by
    by_cases h : first i
    · simpa only [rep, ite_eq_left h] using binaryRootDet_smul_of_zero (hf i₀) h
    · have h' : binaryRootDet (rows i₁) (rows i) = 0 := (covers i).resolve_left h
      simpa only [rep, ite_eq_right h] using binaryRootDet_smul_of_zero (hf i₁) h'
  choose scalar eq using proportional
  let value := (∏ i, scalar i)^2 * (binaryRootDet (rows i₀) (rows i₁)) ^ (2 * j)
  have same (e : BinaryPairing j) (hne : binaryMatchingValue rows e ≠ 0) :
      binaryMatchingValue rows e = value := by
    have hpair (i : Fin j) : binaryRootDet (rows (e (i, 0))) (rows (e (i, 1))) ≠ 0 := by
      intro h
      apply hne
      unfold binaryMatchingValue
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, zero_pow two_ne_zero])
    have term (i : Fin j) :
        binaryRootDet (rows (e (i, 0))) (rows (e (i, 1))) ^ 2 =
          ((scalar (e (i, 0)) * scalar (e (i, 1))) * binaryRootDet (rows i₀) (rows i₁)) ^ 2 := by
      let l := e (i, 0)
      let r := e (i, 1)
      have h := hpair i
      change binaryRootDet (rows l) (rows r) ≠ 0 at h
      change binaryRootDet (rows l) (rows r) ^ 2 =
        ((scalar l * scalar r) * binaryRootDet (rows i₀) (rows i₁)) ^ 2
      calc
        _ = ((scalar l * scalar r) * binaryRootDet (rep l) (rep r)) ^ 2 := by
          exact congrArg (fun x : K => x ^ 2)
            ((congrArg₂ binaryRootDet (eq l) (eq r)).trans (binaryRootDet_smul_smul _ _ _ _))
        _ = _ := by
          have h' : (scalar l * scalar r) * binaryRootDet (rep l) (rep r) ≠ 0 :=
            fun he => h ((congrArg₂ binaryRootDet (eq l) (eq r)).trans
              ((binaryRootDet_smul_smul _ _ _ _).trans he))
          by_cases hl : first l <;> by_cases hr : first r
          · simp [rep, hl, hr] at h'
          · simp only [rep, ite_eq_left hl, ite_eq_right hr]
          · rw [show rep l = rows i₁ by simp only [rep, ite_eq_right hl],
              show rep r = rows i₀ by simp only [rep, ite_eq_left hr],
              binaryRootDet_swap (rows i₁) (rows i₀), mul_neg, neg_sq]
          · simp [rep, hl, hr] at h'
    unfold binaryMatchingValue
    simp_rw [term]
    rw [Finset.prod_pow, Finset.prod_mul_distrib, prod_pairingFactors]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, Nat.mul_comm j 2, value]
  obtain ⟨e₀, he₀⟩ := witness
  let nonzero := Finset.univ.filter (fun e : BinaryPairing j => binaryMatchingValue rows e ≠ 0)
  have filled : nonzero.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  have sumEq : (∑ e : BinaryPairing j, binaryMatchingValue rows e) =
      ∑ _e ∈ nonzero, binaryMatchingValue rows e₀ := by
    simp only [nonzero, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : binaryMatchingValue rows e ≠ 0
    · rw [ite_eq_left h, same e h, same e₀ he₀]
    · rw [ite_eq_right h]
      exact Classical.byContradiction h
  rw [sumEq, Finset.sum_const, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr filled)) he₀

end Undec.SingleConstraint
