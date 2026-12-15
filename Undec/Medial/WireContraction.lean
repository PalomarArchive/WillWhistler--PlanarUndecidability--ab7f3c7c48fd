module

public import Undec.Medial.LoopReading
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Summing alternate ports of the loop tensor cancels a symmetric wire
against its inverse. -/

@[expose] public section

namespace Undec.Medial

open scoped BigOperators Matrix

/-- The binary tensor whose entries are the wire matrix. -/
def matrixWire {K : Type} {q : ℕ} (B : Matrix (Fin q) (Fin q) K) : Signature K q :=
  ⟨2, fun a => B (a 0) (a 1)⟩

/-- The four-port loop tensor of the matrix inverse of a wire. -/
noncomputable def inverseLoopTensor {K : Type} [Field K] {q : ℕ}
    (B : Matrix (Fin q) (Fin q) K) : Signature K q :=
  loopTensor (B⁻¹ : Matrix (Fin q) (Fin q) K)

/-- The even and odd port values in their alternating cyclic order. -/
def interleave {α : Type} (even odd : Fin 2 → α) : Fin 4 → α :=
  ![even 0, odd 0, even 1, odd 1]

private theorem matrixEntry_symm {K : Type} {q : ℕ} {B : Matrix (Fin q) (Fin q) K}
    (symmetric : B.transpose = B) (i j : Fin q) : B i j = B j i :=
  (congrFun (congrFun symmetric j) i)

private theorem sum_mul_sum {K : Type} [CommSemiring K] {q : ℕ} (f g : Fin q → K) :
    (∑ x : Fin q, ∑ y : Fin q, f x * g y) = (∑ x : Fin q, f x) * (∑ y : Fin q, g y) := by
  simp only [← Finset.mul_sum, Finset.sum_mul]

/-- Contract the two odd ports of a loop site against separate copies of
the wire. The surviving tensor is the ordinary equality loop tensor at
the original two even pins and the two other wire endpoints. -/
theorem loopTensor_contract_odd {K : Type} [CommRing K] {q : ℕ}
    (B C : Matrix (Fin q) (Fin q) K) (hB : B.transpose = B) (hC : C.transpose = C)
    (inverse : C * B = 1) (a b : Fin 2 → Fin q) :
    (∑ z : Fin 2 → Fin q, (loopTensor C).table (interleave a z) * ∏ i : Fin 2, B (b i) (z i)) =
      (loopTensor (K := K) (fun i j => if i = j then 1 else 0)).table (interleave a b) := by
  classical
  have one (x y : Fin q) : (∑ j : Fin q, C x j * B y j) = if x = y then 1 else 0 := by
    have h := congrFun (congrFun inverse x) y
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [← matrixEntry_symm hB y] using h
  let weight (z : Fin 2 → Fin q) := (loopTensor C).table (interleave a z) * ∏ i : Fin 2, B (b i) (z i)
  let f (i j : Fin 2) (z : Fin q) := C (a i) z * B (b j) z
  change (∑ z, weight z) = _
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin q)).symm, Fintype.sum_prod_type]
  have split (x y : Fin q) : weight ![x, y] = f 0 0 x * f 1 1 y + f 1 0 x * f 0 1 y := by
    simp only [weight, Fin.prod_univ_two]
    change (C (a 0) x * C (a 1) y + C (a 0) y * C x (a 1)) *
      (B (b 0) x * B (b 1) y) = _
    rw [matrixEntry_symm hC x (a 1)]
    unfold f
    ring
  change (∑ x : Fin q, ∑ y : Fin q, weight ![x, y]) = _
  simp only [split, Finset.sum_add_distrib, sum_mul_sum]
  simp only [f, one]
  change _ = (if a 0 = b 0 then (1 : K) else 0) * (if a 1 = b 1 then 1 else 0) +
    (if a 0 = b 1 then 1 else 0) * (if b 0 = a 1 then 1 else 0)
  have swap : b 0 = a 1 ↔ a 1 = b 0 := eq_comm
  simp only [swap]
  ring

/-- A symmetric nonsingular matrix satisfies the local cancellation identity
for its usual matrix inverse. -/
theorem loopTensor_contract_inverse {K : Type} [Field K] {q : ℕ}
    (B : Matrix (Fin q) (Fin q) K) (symmetric : B.transpose = B) (invertible : IsUnit B.det)
    (a b : Fin 2 → Fin q) :
    (∑ z : Fin 2 → Fin q, (inverseLoopTensor B).table (interleave a z) * ∏ i : Fin 2, B (b i) (z i)) =
      (loopTensor (K := K) (fun i j => if i = j then 1 else 0)).table (interleave a b) :=
  loopTensor_contract_odd B B⁻¹ symmetric (by rw [Matrix.transpose_nonsing_inv, symmetric])
    (Matrix.nonsing_inv_mul B invertible) a b

end Undec.Medial
