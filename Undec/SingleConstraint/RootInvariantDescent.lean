module

public import Undec.SingleConstraint.BinaryFactorization
public import Undec.SingleConstraint.BoundedSymmetricPolynomials
public import Undec.SingleConstraint.GenericOrbitCoefficients

/-! Descent from a symmetric multihomogeneous function of the linear factors. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators

variable {K : Type} [Field K] {n : ℕ}

/-- The coefficients of a product of binary linear forms, in the same
order as `binaryCoefficients`. -/
noncomputable def productBinaryCoefficients (rows : Fin n → Fin 2 → K) :
    Fin (n + 1) → K :=
  fun i => (binaryAffine K (∏ r, binaryLinearForm (rows r))).coeff i

private theorem productBinaryCoefficients_scaled (a z : Fin n → K) (i : Fin (n + 1)) :
    productBinaryCoefficients (fun r => ![a r, a r * z r]) i =
      (∏ r, a r) * aeval z (esymm (Fin n) K (n - i.val)) := by
  have split (r : Fin n) :
      binaryAffine K (binaryLinearForm (![a r, a r * z r] : Fin 2 → K)) =
        Polynomial.C (a r) * (Polynomial.X + Polynomial.C (z r)) := by
    rw [binaryAffine_binaryLinearForm, mul_add]
    change Polynomial.C (a r) * Polynomial.X + Polynomial.C (a r * z r) = _
    rw [map_mul]
  have vieta : (∏ r, (Polynomial.X + Polynomial.C (z r))).coeff i.val =
      aeval z (esymm (Fin n) K (n - i.val)) := by
    rw [Finset.prod_X_add_C_coeff]
    · simp only [Finset.card_univ, Fintype.card_fin, esymm, map_sum, map_prod, aeval_X]
    · simpa using Nat.le_of_lt_succ i.isLt
  unfold productBinaryCoefficients
  rw [map_prod]
  simp_rw [split]
  rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Polynomial.coeff_C_mul, vieta]

private noncomputable def reverseHomogenize (d : ℕ) (q : MvPolynomial (Fin n) K) :
    MvPolynomial (Fin (n + 1)) K :=
  ∑ e ∈ q.support, (X (Fin.last n))^(d - e.degree) *
    rename (fun i : Fin n => i.succ.rev) (monomial e (q.coeff e))

private theorem reverseHomogenize_homogeneous {d : ℕ} {q : MvPolynomial (Fin n) K}
    (degree : q.totalDegree ≤ d) : (reverseHomogenize d q).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro e he
  have le : e.degree ≤ d := by
    rw [Finsupp.degree_apply]
    exact (le_totalDegree he).trans degree
  have hom : (monomial e (q.coeff e)).IsHomogeneous e.degree := isHomogeneous_monomial _ rfl
  have hd := ((isHomogeneous_X K (Fin.last n)).pow (d - e.degree)).mul
    (hom.rename_isHomogeneous (f := fun i : Fin n => i.succ.rev))
  simpa only [one_mul, Nat.sub_add_cancel le] using hd

private theorem aeval_reverseHomogenize {d : ℕ} {q : MvPolynomial (Fin n) K}
    (degree : q.totalDegree ≤ d) (values : Fin (n + 1) → K) (leading : K)
    (base : values (Fin.last n) = leading) (y : Fin n → K)
    (scaled : ∀ i, values i.succ.rev = leading * y i) :
    aeval values (reverseHomogenize d q) = leading^d * aeval y q := by
  have expansion := congrArg (fun f => leading^d * aeval y f) q.as_sum
  rw [map_sum, Finset.mul_sum] at expansion
  rw [reverseHomogenize, map_sum, expansion]
  apply Finset.sum_congr rfl
  intro e he
  have le : e.degree ≤ d := by
    rw [Finsupp.degree_apply]
    exact (le_totalDegree he).trans degree
  have hom : (monomial e (q.coeff e)).IsHomogeneous e.degree := isHomogeneous_monomial _ rfl
  rw [map_mul, map_pow, aeval_X, base, aeval_rename]
  change leading^(d - e.degree) * aeval (fun i => values i.succ.rev) (monomial e (q.coeff e)) = _
  rw [funext scaled, aeval_scale_homogeneous hom, ← mul_assoc, ← pow_add, Nat.sub_add_cancel le]

private noncomputable def genericProductCoefficients :
    Fin (n + 1) → MvPolynomial (Fin n × Fin 2) K :=
  fun i => (∏ r : Fin n, (Polynomial.C (X (r, (0 : Fin 2))) * Polynomial.X +
    Polynomial.C (X (r, (1 : Fin 2))))).coeff i

private theorem aeval_genericProductCoefficients (rows : Fin n → Fin 2 → K) (i : Fin (n + 1)) :
    aeval (R := K) (fun x : Fin n × Fin 2 => rows x.1 x.2) (genericProductCoefficients i) =
      productBinaryCoefficients rows i := by
  let e := aeval (R := K) (fun x : Fin n × Fin 2 => rows x.1 x.2)
  change e.toRingHom ((∏ r : Fin n, (Polynomial.C (X (r, (0 : Fin 2))) * Polynomial.X +
    Polynomial.C (X (r, (1 : Fin 2))))).coeff i) = _
  rw [← Polynomial.coeff_map, productBinaryCoefficients, map_prod, Polynomial.map_prod]
  have onX (x : Fin n × Fin 2) : e.toRingHom (X x) = rows x.1 x.2 := aeval_X _ _
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    onX, binaryAffine_binaryLinearForm]

private theorem eq_of_nonzeroFirst [Infinite K]
    (p q : MvPolynomial (Fin n × Fin 2) K)
    (reads : ∀ rows : Fin n → Fin 2 → K, (∀ i, rows i 0 ≠ 0) →
      aeval (fun x : Fin n × Fin 2 => rows x.1 x.2) p = aeval (fun x : Fin n × Fin 2 => rows x.1 x.2) q) :
    p = q := by
  have vanish : ((∏ i : Fin n, X (i, 0)) * (p - q) : MvPolynomial (Fin n × Fin 2) K) = 0 := by
    apply MvPolynomial.funext
    intro values
    rw [map_zero, map_mul, map_prod, map_sub]
    simp only [eval_X]
    by_cases nonzero : ∀ i : Fin n, values (i, 0) ≠ 0
    · have h := reads (fun i j => values (i, j)) nonzero
      rw [show (fun x : Fin n × Fin 2 => values (x.1, x.2)) = values from funext fun ⟨_, _⟩ => rfl,
        aeval_eq_eval] at h
      rw [h, sub_self, mul_zero]
    · push Not at nonzero
      obtain ⟨i, zero⟩ := nonzero
      rw [Finset.prod_eq_zero (Finset.mem_univ i) zero, zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left
    (Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero (i, 0))))

/-- A multihomogeneous root polynomial with symmetric affine specialization
descends to a homogeneous polynomial of the same degree on binary forms. -/
theorem exists_rootInvariantDescent [Infinite K] {d : ℕ} (hn : 0 < n)
    (rootPolynomial : MvPolynomial (Fin n × Fin 2) K) (affine : MvPolynomial (Fin n) K)
    (symmetric : affine.IsSymmetric) (degree : ∀ i, affine.degreeOf i ≤ d)
    (scaled : ∀ a z : Fin n → K, aeval (fun x : Fin n × Fin 2 =>
      (![a x.1, a x.1 * z x.1] : Fin 2 → K) x.2) rootPolynomial =
        (∏ r, a r)^d * aeval z affine) :
    ∃ r : MvPolynomial (Fin (n + 1)) K, r.IsHomogeneous d ∧
      ∀ rows : Fin n → Fin 2 → K, aeval (productBinaryCoefficients rows) r =
        aeval (fun x : Fin n × Fin 2 => rows x.1 x.2) rootPolynomial := by
  obtain ⟨q, bound, reads⟩ := exists_boundedElementaryRepresentation hn affine symmetric degree
  let r := reverseHomogenize d q
  have chart (rows : Fin n → Fin 2 → K) (nonzero : ∀ i, rows i 0 ≠ 0) :
      aeval (productBinaryCoefficients rows) r =
        aeval (fun x : Fin n × Fin 2 => rows x.1 x.2) rootPolynomial := by
    let a (i : Fin n) := rows i 0
    let z (i : Fin n) := rows i 1 / a i
    have reassembled : rows = fun i => ![a i, a i * z i] := by
      funext i j
      fin_cases j
      · rfl
      · exact (mul_div_cancel₀ _ (nonzero i)).symm
    let leading := ∏ i, a i
    let symm (i : Fin n) := aeval z (esymm (Fin n) K (i + 1))
    have product : productBinaryCoefficients rows (Fin.last n) = leading := by
      rw [reassembled, productBinaryCoefficients_scaled, Fin.val_last, Nat.sub_self, esymm_zero, map_one, mul_one]
    have other (i : Fin n) : productBinaryCoefficients rows i.succ.rev = leading * symm i := by
      rw [reassembled, productBinaryCoefficients_scaled]
      have eq : n - i.succ.rev.val = i.val + 1 := by
        have := i.isLt
        simp only [Fin.val_rev, Fin.val_succ]
        omega
      rw [eq]
    rw [show r = reverseHomogenize d q from rfl, aeval_reverseHomogenize bound _ leading product symm other]
    have y_eq : aeval symm q = aeval z affine :=
      (comp_aeval_apply (fun i : Fin n => esymm (Fin n) K (i + 1)) (aeval z) q).symm.trans
        (congrArg (aeval z) reads)
    rw [y_eq, reassembled]
    exact (scaled a z).symm
  have global : aeval (genericProductCoefficients (n := n)) r = rootPolynomial := by
    apply eq_of_nonzeroFirst
    intro rows nonzero
    rw [comp_aeval_apply]
    simp_rw [aeval_genericProductCoefficients]
    exact chart rows nonzero
  refine ⟨r, reverseHomogenize_homogeneous bound, ?_⟩
  intro rows
  have everywhere := congrArg (aeval (fun x : Fin n × Fin 2 => rows x.1 x.2)) global
  rw [comp_aeval_apply] at everywhere
  simpa only [aeval_genericProductCoefficients] using everywhere

end Undec.SingleConstraint
