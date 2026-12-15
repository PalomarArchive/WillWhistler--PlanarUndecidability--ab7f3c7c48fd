module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite power sums separate nonzero bases

A finite weighted sum of powers of distinct nonzero field elements cannot
vanish at every positive exponent unless every weight vanishes. This is
the Vandermonde step used when traces of matrix powers are expressed as
power sums of their eigenvalues. The result works over any field.
-/

@[expose] public section

namespace Undec.Core.Holant

open scoped Matrix

universe u

/-- If all positive weighted power sums on a finite set of nonzero field
elements vanish, each weight is zero. -/
theorem coeff_eq_zero_of_powerSums_eq_zero
    {K : Type u} [Field K] (S : Finset K) (coeff : K → K)
    (hnonzero : ∀ x ∈ S, x ≠ 0)
    (hsum : ∀ m : ℕ, 0 < m → ∑ x ∈ S, coeff x * x ^ m = 0) :
    ∀ x ∈ S, coeff x = 0 := by
  classical
  let n := S.card
  let e := S.equivFin
  let value : Fin n → K := fun i => (e.symm i).1
  have value_injective : Function.Injective value := by
    intro i j hij
    exact e.symm.injective (Subtype.val_injective hij)
  have value_ne_zero (i : Fin n) : value i ≠ 0 :=
    hnonzero _ (e.symm i).2
  have sum_equiv (f : K → K) :
      ∑ x ∈ S, f x = ∑ i : Fin n, f (value i) := by
    conv_lhs => rw [← S.sum_coe_sort f]
    exact Fintype.sum_equiv e (fun x => f x.1)
      (fun i => f (value i)) (fun x => by simp [value])
  have hvan : ∀ i : Fin n,
      ∑ j : Fin n, (coeff (value j) * value j) *
        value j ^ (i : ℕ) = 0 := by
    intro i
    have h := hsum (i.val + 1) (by omega)
    rw [sum_equiv] at h
    simpa only [pow_succ', mul_assoc] using h
  have hcoeff := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    value_injective hvan
  intro x hx
  let i : Fin n := e ⟨x, hx⟩
  have hvalue : value i = x := by simp [value, i]
  have hzero := congrFun hcoeff i
  simp only [Pi.zero_apply] at hzero
  rw [hvalue] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (hnonzero x hx)

/-- Explicit inversion of the finite moment system. The transpose of
the Vandermonde matrix has rows indexed by powers and columns indexed
by distinct values. Unlike the uniqueness lemma above, this theorem
gives the exact arithmetic expression for every class count. -/
theorem recover_coefficients_of_finitePowerMoments
    {K : Type u} [Field K]
    (S : Finset K) (coeff : K → K) :
    let node : Fin S.card → K := fun i => (S.equivFin.symm i).1;
    ((Matrix.vandermonde node)ᵀ)⁻¹ *ᵥ
      (fun k : Fin S.card =>
        ∑ value ∈ S, coeff value * value ^ k.val) =
      fun i => coeff (node i) := by
  classical
  let n := S.card
  let e := S.equivFin
  let node : Fin n → K := fun i => (e.symm i).1
  let V := (Matrix.vandermonde node)ᵀ
  have hnode : Function.Injective node := by
    intro i j hij
    exact e.symm.injective (Subtype.val_injective hij)
  have hdet : V.det ≠ 0 := by
    simpa only [V, Matrix.det_transpose] using
      (Matrix.det_vandermonde_ne_zero_iff.mpr hnode)
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  have hsumEquiv (f : K → K) :
      ∑ value ∈ S, f value = ∑ i : Fin n, f (node i) := by
    conv_lhs => rw [← S.sum_coe_sort f]
    exact Fintype.sum_equiv e (fun x => f x.1)
      (fun i => f (node i)) (fun x => by simp [node])
  have hmoments :
      (fun k : Fin n =>
        ∑ value ∈ S, coeff value * value ^ k.val) =
      V *ᵥ (fun i => coeff (node i)) := by
    funext k
    rw [hsumEquiv]
    simp [Matrix.mulVec, dotProduct, V,
      Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]
  rw [hmoments]
  change V⁻¹ *ᵥ (V *ᵥ fun i => coeff (node i)) =
    (fun i => coeff (node i))
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hunit,
    Matrix.one_mulVec]

/-- Positive powers recover weighted coefficients at distinct nonzero
nodes. The zero-th query is unnecessary when the target gives zero
weight to the zero class. -/
theorem recover_coefficients_of_positivePowerMoments
    {K : Type u} [Field K]
    (S : Finset K) (coeff : K → K)
    (hnonzero : ∀ x ∈ S, x ≠ 0) :
    let node : Fin S.card → K := fun i => (S.equivFin.symm i).1;
    (fun i =>
      (((Matrix.vandermonde node)ᵀ)⁻¹ *ᵥ
        (fun k : Fin S.card =>
          ∑ value ∈ S, coeff value * value ^ (k.val + 1))) i /
        node i) =
      fun i => coeff (node i) := by
  classical
  let node : Fin S.card → K := fun i => (S.equivFin.symm i).1
  have hmoment (k : Fin S.card) :
      (∑ value ∈ S, coeff value * value ^ (k.val + 1)) =
        ∑ value ∈ S, (coeff value * value) * value ^ k.val := by
    apply Finset.sum_congr rfl
    intro value _
    rw [pow_succ', mul_assoc]
  simp_rw [hmoment]
  rw [recover_coefficients_of_finitePowerMoments S
    (fun value => coeff value * value)]
  funext i
  exact mul_div_cancel_right₀ (coeff (node i))
    (hnonzero _ (S.equivFin.symm i).2)

/-- The same inversion formula for any injective indexed node list.
This is the form needed when a machine enumerates distinct candidates
in its own order. -/
theorem recover_coefficients_of_injectivePowerMoments
    {K : Type u} [Field K]
    {n : ℕ} (node : Fin n → K)
    (hinjective : Function.Injective node)
    (coeff : Fin n → K) :
    ((Matrix.vandermonde node)ᵀ)⁻¹ *ᵥ
      (fun k : Fin n =>
        ∑ i : Fin n, coeff i * node i ^ k.val) = coeff := by
  classical
  let V := (Matrix.vandermonde node)ᵀ
  have hdet : V.det ≠ 0 := by
    simpa only [V, Matrix.det_transpose] using
      (Matrix.det_vandermonde_ne_zero_iff.mpr hinjective)
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  have hmoments :
      (fun k : Fin n =>
        ∑ i : Fin n, coeff i * node i ^ k.val) =
      V *ᵥ coeff := by
    funext k
    simp [Matrix.mulVec, dotProduct, V,
      Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]
  rw [hmoments]
  change V⁻¹ *ᵥ (V *ᵥ coeff) = coeff
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hunit,
    Matrix.one_mulVec]

/-- A duplicate-free list may supply the Vandermonde node order
directly. Its list length is the matrix dimension. -/
theorem recover_coefficients_of_nodupListPowerMoments
    {K : Type u} [Field K]
    (nodes : List K) (hnodup : nodes.Nodup)
    (coeff : K → K) :
    let node : Fin nodes.length → K := nodes.get
    ((Matrix.vandermonde node)ᵀ)⁻¹ *ᵥ
      (fun k : Fin nodes.length =>
        ∑ i : Fin nodes.length,
          coeff (node i) * node i ^ k.val) =
      fun i => coeff (node i) := by
  let node : Fin nodes.length → K := nodes.get
  exact recover_coefficients_of_injectivePowerMoments node
    (List.nodup_iff_injective_get.mp hnodup)
    (fun i => coeff (node i))

/-- A duplicate-free list's finite-set sum can be indexed by its
physical positions. -/
theorem nodupList_sum_toFinset_eq_sum_get
    {A M : Type*} [DecidableEq A] [AddCommMonoid M]
    (nodes : List A) (hnodup : nodes.Nodup)
    (f : A → M) :
    ∑ value ∈ nodes.toFinset, f value =
      ∑ i : Fin nodes.length, f (nodes.get i) := by
  calc
    ∑ value ∈ nodes.toFinset, f value =
        (nodes.map f).sum := List.sum_toFinset f hnodup
    _ = ((List.ofFn nodes.get).map f).sum := by
      rw [List.ofFn_get]
    _ = ∑ i : Fin nodes.length, f (nodes.get i) := by
      rw [List.map_ofFn, List.sum_ofFn]
      rfl

/-- Over characteristic zero, a finite multiset whose positive power
sums all vanish consists entirely of zeros. Multiplicities cannot cancel
because they become nonzero natural-number coefficients. -/
theorem all_zero_of_multiset_powerSums_eq_zero
    {K : Type u} [Field K] [CharZero K]
    (roots : Multiset K)
    (h : ∀ m : ℕ, 0 < m → (roots.map (· ^ m)).sum = 0) :
    ∀ x ∈ roots, x = 0 := by
  classical
  let S := roots.toFinset.erase 0
  have hsum : ∀ m : ℕ, 0 < m →
      ∑ x ∈ S, (roots.count x : K) * x ^ m = 0 := by
    intro m hm
    have ht := h m hm
    rw [Finset.sum_multiset_map_count] at ht
    simp only [nsmul_eq_mul] at ht
    have he : (∑ x ∈ S, (roots.count x : K) * x ^ m) =
        ∑ x ∈ roots.toFinset, (roots.count x : K) * x ^ m :=
      Finset.sum_erase _ (by simp [hm.ne'])
    rw [he]
    exact ht
  have hc := coeff_eq_zero_of_powerSums_eq_zero S
    (fun x => (roots.count x : K))
    (by intro x hx; exact (Finset.mem_erase.mp hx).1)
    hsum
  intro x hx
  by_contra hne
  have hmem : x ∈ S := Finset.mem_erase.mpr
    ⟨hne, Multiset.mem_toFinset.mpr hx⟩
  exact (Nat.cast_ne_zero.mpr (Multiset.count_ne_zero.mpr hx))
    (hc x hmem)

end Undec.Core.Holant
