module

public import Undec.Medial.WireContraction
public import Undec.Medial.PairedBoundary
public import Undec.Medial.LoopPowers
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Regard four-port blocks as matrices with two incoming and two outgoing
ports. Applying the wire to each odd boundary leg converts stacking to
ordinary matrix multiplication. -/

@[expose] public section

namespace Undec.Medial

open Core.Holant.TwoUnitPlane
open scoped BigOperators Matrix Kronecker

/-- The output block is indexed in the reverse of its cyclic port order. -/
def boundaryMatrix {K : Type} {q : ℕ} (F : (Fin 4 → Fin q) → K) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) K :=
  fun row col => F ![row.1, row.2, col.2, col.1]

/-- Values of the four-port composite when the two middle pairs are
contracted against the supplied wire matrix. -/
def wiredComposite {K : Type} [CommSemiring K] {q : ℕ} (B : Matrix (Fin q) (Fin q) K)
    (F G : (Fin 4 → Fin q) → K) (a : Fin 4 → Fin q) : K :=
  (boundaryMatrix F * (B ⊗ₖ B) * boundaryMatrix G) (a 0, a 1) (a 3, a 2)

/-- Apply the wire matrix separately to the two odd boundary ports. -/
def normalizeBoundary {K : Type} [CommSemiring K] {q : ℕ} (B : Matrix (Fin q) (Fin q) K)
    (F : (Fin 4 → Fin q) → K) : Matrix (Fin q × Fin q) (Fin q × Fin q) K :=
  ((1 : Matrix (Fin q) (Fin q) K) ⊗ₖ B) * boundaryMatrix F * (B ⊗ₖ 1)

theorem normalizeBoundary_composite {K : Type} [CommSemiring K] {q : ℕ}
    (B : Matrix (Fin q) (Fin q) K) (F G : (Fin 4 → Fin q) → K) :
    normalizeBoundary B (wiredComposite B F G) = normalizeBoundary B F * normalizeBoundary B G := by
  have middle : (B ⊗ₖ (1 : Matrix (Fin q) (Fin q) K)) * ((1 : Matrix (Fin q) (Fin q) K) ⊗ₖ B) =
      B ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have read : boundaryMatrix (wiredComposite B F G) = boundaryMatrix F * (B ⊗ₖ B) * boundaryMatrix G := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rfl
  rw [normalizeBoundary, read, ← middle]
  simp only [normalizeBoundary, Matrix.mul_assoc]

theorem normalizeBoundary_scale {K : Type} [CommSemiring K] {q : ℕ} (B : Matrix (Fin q) (Fin q) K)
    (s : K) (F : (Fin 4 → Fin q) → K) :
    normalizeBoundary B (fun a => s * F a) = s • normalizeBoundary B F := by
  have eq : boundaryMatrix (fun a => s * F a) = s • boundaryMatrix F := rfl
  rw [normalizeBoundary, eq, Matrix.mul_smul, Matrix.smul_mul]
  rfl

private theorem leftWire_apply {K : Type} [CommSemiring K] {q : ℕ} (B : Matrix (Fin q) (Fin q) K)
    (F : Matrix (Fin q × Fin q) (Fin q × Fin q) K) (a b : Fin q) (v : Fin q × Fin q) :
    (((1 : Matrix (Fin q) (Fin q) K) ⊗ₖ B) * F) (a,b) v =
      ∑ x : Fin q, B b x * F (a,x) v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

private theorem rightWire_apply {K : Type} [CommSemiring K] {q : ℕ} (B : Matrix (Fin q) (Fin q) K)
    (F : Matrix (Fin q × Fin q) (Fin q × Fin q) K) (u : Fin q × Fin q) (a b : Fin q) :
    (F * (B ⊗ₖ (1 : Matrix (Fin q) (Fin q) K))) u (a,b) =
      ∑ y : Fin q, F u (y,b) * B y a := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_zero, mul_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

private theorem normalizeBoundary_entry {K : Type} [CommSemiring K] {q : ℕ}
    (B : Matrix (Fin q) (Fin q) K) (symmetric : B.transpose = B)
    (F : (Fin 4 → Fin q) → K) (a b c d : Fin q) :
    normalizeBoundary B F (a,b) (c,d) =
      ∑ z : Fin 2 → Fin q, F (interleave ![a,d] z) * ∏ i : Fin 2, B (![b,c] i) (z i) := by
  unfold normalizeBoundary
  rw [rightWire_apply]
  simp only [leftWire_apply, Finset.sum_mul]
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin q)).symm, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [Fin.prod_univ_two]
  have swap : B y c = B c y := congrFun (congrFun symmetric c) y
  change B b x * F ![a,x,d,y] * B y c = F ![a,x,d,y] * (B b x * B c y)
  rw [swap]
  ring

private theorem ordinaryBoundaryMatrix {K : Type} [Field K] {q : ℕ} :
    boundaryMatrix (loopTensor (K := K) (fun i j => if i = j then 1 else 0)).table =
      matrixValue (X := Fin q) ((1 : K), 1) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change (loopTensor (K := K) (fun i j => if i = j then 1 else 0)).table ![a,b,d,c] = _
  rw [Paired.equalityPayload_eq, Network.EqualitySelectorClosure.table_payload]
  change (if a = c ∧ b = d then (1 : K) else 0) + (if a = b ∧ d = c then 1 else 0) = _
  simp only [matrixValue, Matrix.add_apply, one_smul, Matrix.one_apply, Prod.mk.injEq, cupCapMatrix,
    equalityCupVector]
  by_cases h₀ : a = b <;> by_cases h₁ : d = c <;> simp [h₀, h₁, Ne.symm, Eq.symm]

/-- The normalized inverse-wire loop has the usual two-smoothing transfer
matrix. The proof is the same local cancellation as for the closed query. -/
theorem normalizeBoundary_inverseLoop {K : Type} [Field K] {q : ℕ} (B : Matrix (Fin q) (Fin q) K)
    (symmetric : B.transpose = B) (invertible : IsUnit B.det) :
    normalizeBoundary B (inverseLoopTensor B).table = matrixValue (X := Fin q) ((1 : K), 1) := by
  rw [← ordinaryBoundaryMatrix]
  ext ⟨a,b⟩ ⟨c,d⟩
  let F : (Fin 4 → Fin q) → K := (inverseLoopTensor B).table
  exact (normalizeBoundary_entry B symmetric F a b c d).trans
    (loopTensor_contract_inverse B symmetric invertible ![a,d] ![b,c])

/-- Expand a weighted pair of links in the same order as the two matrix products. -/
theorem wiredComposite_sum {K : Type} [CommSemiring K] {q : ℕ} (B : Matrix (Fin q) (Fin q) K)
    (F G : (Fin 4 → Fin q) → K) (a : Fin 4 → Fin q) :
    wiredComposite B F G a = ∑ u : Fin q × Fin q, ∑ v : Fin q × Fin q,
      F ![a 0,a 1,v.2,v.1] * (B v.1 u.1 * B v.2 u.2) * G ![u.1,u.2,a 2,a 3] := by
  unfold wiredComposite
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rfl

end Undec.Medial
