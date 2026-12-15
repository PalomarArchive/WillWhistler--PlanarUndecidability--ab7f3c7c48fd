module

public import Undec.Statement.Defs

/-! Polynomial specialization to the generic determinant-one matrix. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Cardinal

variable (K : Type) [Field K]

/-- The rational function field of the three free determinant-one coordinates. -/
abbrev GenericDetOne := FractionRing (MvPolynomial (Fin 3) K)

/-- A freely varying coordinate in the rational function field. -/
noncomputable def genericFree {n : ℕ} (i : Fin n) : FractionRing (MvPolynomial (Fin n) K) :=
  algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (X i)

theorem genericFree_ne_zero {n : ℕ} (i : Fin n) : genericFree K i ≠ 0 := by
  intro zero
  exact X_ne_zero i ((IsFractionRing.injective
    (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))
    (zero.trans (map_zero _).symm))

theorem trdeg_fractionRing_mvPolynomial (n : ℕ) :
    Algebra.trdeg K (FractionRing (MvPolynomial (Fin n) K)) = n := by
  let B := MvPolynomial (Fin n) K
  let L := FractionRing B
  let : Algebra.IsAlgebraic B L := IsLocalization.isAlgebraic L (nonZeroDivisors B)
  rw [← trdeg_add_eq K B, trdeg_eq_zero (R := B) (A := L), add_zero]
  simp [B, MvPolynomial.trdeg_of_isDomain]

/-- The entries of the generic determinant-one matrix in row-major order. -/
noncomputable def genericDetOneEntries : Fin 4 → GenericDetOne K :=
  ![genericFree K (0 : Fin 3), genericFree K 1, genericFree K 2,
    (genericFree K 1 * genericFree K 2 + 1) / genericFree K 0]

theorem genericDetOneEntries_det :
    genericDetOneEntries K 0 * genericDetOneEntries K 3 =
      genericDetOneEntries K 1 * genericDetOneEntries K 2 + 1 := by
  change genericFree K 0 * ((genericFree K 1 * genericFree K 2 + 1) / genericFree K 0) = _
  exact mul_div_cancel₀ _ (genericFree_ne_zero K 0)

private noncomputable def clearDetOne (p : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 3) K :=
  ∑ e ∈ p.support, C (p.coeff e) * X 0^(e 0 + (p.degreeOf 3 - e 3)) *
    X 1^(e 1) * X 2^(e 2) * (X 1 * X 2 + 1)^(e 3)

variable {K}

private theorem aeval_clearDetOne {S : Type*} [CommRing S] [Algebra K S]
    (p : MvPolynomial (Fin 4) K) (a b c d : S) (h : a * d = b * c + 1) :
    aeval ![a, b, c] (clearDetOne K p) = a^(p.degreeOf 3) * aeval ![a, b, c, d] p := by
  unfold clearDetOne
  rw [map_sum]
  have expanded := congrArg (fun q => a^(p.degreeOf 3) * aeval ![a, b, c, d] q) p.as_sum
  rw [map_sum, Finset.mul_sum] at expanded
  rw [expanded]
  apply Finset.sum_congr rfl
  intro e he
  have bound := monomial_le_degreeOf 3 he
  have powEq : a^(p.degreeOf 3 - e 3) * (b * c + 1)^(e 3) = a^(p.degreeOf 3) * d^(e 3) := by
    rw [← h, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel bound]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  simp only [map_mul, map_add, map_one, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  change ((algebraMap K S) (p.coeff e)) * a^(e 0 + (p.degreeOf 3 - e 3)) * b^(e 1) * c^(e 2) *
    (b * c + 1)^(e 3) = a^(p.degreeOf 3) * (((algebraMap K S) (p.coeff e)) *
      (a^(e 0) * b^(e 1) * c^(e 2) * d^(e 3)))
  calc
    _ = ((algebraMap K S) (p.coeff e)) * a^(e 0) * b^(e 1) * c^(e 2) *
        (a^(p.degreeOf 3 - e 3) * (b * c + 1)^(e 3)) := by rw [pow_add]; ring
    _ = _ := by rw [powEq]; ring

private theorem clearDetOne_eq_zero_iff (p : MvPolynomial (Fin 4) K) :
    clearDetOne K p = 0 ↔ aeval (genericDetOneEntries K) p = 0 := by
  have specializes : aeval ![genericFree K 0, genericFree K 1, genericFree K 2] =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (GenericDetOne K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    fin_cases i <;> rfl
  have eq := aeval_clearDetOne p (genericDetOneEntries K 0) (genericDetOneEntries K 1)
    (genericDetOneEntries K 2) (genericDetOneEntries K 3) (genericDetOneEntries_det K)
  change aeval ![genericFree K 0, genericFree K 1, genericFree K 2] (clearDetOne K p) =
    (genericFree K 0)^(p.degreeOf 3) * aeval (genericDetOneEntries K) p at eq
  rw [specializes] at eq
  constructor
  · intro zero
    rw [zero, map_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ (genericFree_ne_zero K 0))
  · intro zero
    apply IsFractionRing.injective (MvPolynomial (Fin 3) K) (GenericDetOne K)
    rw [map_zero]
    exact eq.trans (by rw [zero, mul_zero])

/-- A polynomial in finitely many variables over an infinite field is
determined by its evaluations. -/
theorem eq_zero_of_eval_fin [Infinite K] (n : ℕ) (p : MvPolynomial (Fin n) K)
    (vanishes : ∀ r : Fin n → K, eval r p = 0) : p = 0 :=
  MvPolynomial.funext fun x => (vanishes x).trans (map_zero (eval x)).symm

theorem eq_zero_of_eval_finite [Infinite K] {σ : Type*} [Fintype σ] (p : MvPolynomial σ K)
    (vanishes : ∀ x : σ → K, eval x p = 0) : p = 0 :=
  MvPolynomial.funext fun x => (vanishes x).trans (map_zero (eval x)).symm

/-- A polynomial vanishes at the generic determinant-one matrix precisely
when it vanishes at every determinant-one matrix over the infinite base field. -/
theorem aeval_genericDetOne_eq_zero_iff [Infinite K] (p : MvPolynomial (Fin 4) K) :
    aeval (genericDetOneEntries K) p = 0 ↔
      ∀ a b c d : K, a * d = b * c + 1 → aeval ![a, b, c, d] p = 0 := by
  rw [← clearDetOne_eq_zero_iff]
  constructor
  · intro generic
    have openChart (a b c d : K) (ha : a ≠ 0) (h : a * d = b * c + 1) :
        aeval ![a, b, c, d] p = 0 := by
      have h := aeval_clearDetOne p a b c d h
      rw [generic, map_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ ha)
    intro a b c d h
    by_cases ha : a = 0
    · subst a
      have hc : c ≠ 0 := by
        intro hc
        simp [hc] at h
      let family : Polynomial K := aeval ![Polynomial.X * Polynomial.C c,
        Polynomial.C b + Polynomial.X * Polynomial.C d, Polynomial.C c, Polynomial.C d] p
      have reads (s : K) : family.eval s = aeval ![s * c, b + s * d, c, d] p := by
        change Polynomial.aeval s family = _
        unfold family
        rw [comp_aeval_apply]
        congr 1
        apply MvPolynomial.algHom_ext
        intro i
        simp only [aeval_X]
        fin_cases i <;> simp [Polynomial.aeval_def] <;> exact mul_comm _ _
      have zero : Polynomial.X * family = 0 := by
        apply Polynomial.zero_of_eval_zero
        intro t
        rw [Polynomial.eval_mul, Polynomial.eval_X, reads]
        by_cases ht : t = 0
        · rw [ht, zero_mul]
        · rw [openChart _ _ _ _ (mul_ne_zero ht hc), mul_zero]
          linear_combination h
      have hzero := (mul_eq_zero.mp zero).resolve_left Polynomial.X_ne_zero
      have value : family.eval 0 = 0 := by simp [hzero]
      simpa only [zero_mul, add_zero] using (reads 0).symm.trans value
    · exact openChart a b c d ha h
  · intro all
    have zero : (X 0 * clearDetOne K p : MvPolynomial (Fin 3) K) = 0 := by
      apply eq_zero_of_eval_fin
      intro s
      rw [map_mul, eval_X]
      by_cases ha : s 0 = 0
      · rw [ha, zero_mul]
      · let d := (s 1 * s 2 + 1) / s 0
        have det : s 0 * d = s 1 * s 2 + 1 := mul_div_cancel₀ _ ha
        have h := aeval_clearDetOne p (s 0) (s 1) (s 2) d det
        have eq : (![s 0, s 1, s 2] : Fin 3 → K) = s := by
          funext i
          fin_cases i <;> rfl
        rw [all _ _ _ _ det, mul_zero, eq, aeval_eq_eval] at h
        rw [h, mul_zero]
    exact (mul_eq_zero.mp zero).resolve_left (X_ne_zero 0)

end Undec.SingleConstraint
