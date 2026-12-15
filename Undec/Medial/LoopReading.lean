module

public import Undec.Medial.Physical
public import Undec.Network.Lettering

/-! The cyclic reading of the loop tensor in a lettering. -/

@[expose] public section

namespace Undec.Medial

open scoped BigOperators

/-- The two noncrossing pairings built from the entries of the inverse wire. -/
def loopTensor {K : Type} [Semiring K] {q : ℕ} (inverseWire : Fin q → Fin q → K) :
    Signature K q :=
  ⟨4, fun a => inverseWire (a 0) (a 1) * inverseWire (a 2) (a 3) +
    inverseWire (a 0) (a 3) * inverseWire (a 1) (a 2)⟩

/-- The width-one site uses the actual loop tensor of binary equality. -/
theorem equalityLoopTensor_table {K : Type} [Field K] {q : ℕ} (a : Fin 4 → Fin q) :
    (loopTensor (K := K) (fun i j => if i = j then 1 else 0)).table a =
      weightedReversedSiteTensor (u := 1) 1 1 a := by
  rw [weightedReversedSiteTensor_widthOne]
  simp only [loopTensor, one_mul]
  by_cases h₁ : a 0 = a 3 <;> by_cases h₂ : a 1 = a 2 <;> simp [h₁, h₂, add_comm]

variable {q : ℕ} {Γ : Type} (L : Lettering q Γ)

/-- The coefficient of the inverse wire on a pair of letters under the dual basis. -/
noncomputable def inverseWireCoefficient (inverseWire : Fin q → Fin q → Qbar) (i j : Fin q) : Qbar :=
  ∑ state : Fin q × Fin q,
    inverseWire state.1 state.2 * L.dualLetter i state.1 * L.dualLetter j state.2

private def colourPairs (q : ℕ) : (Fin 4 → Fin q) ≃ (Fin q × Fin q) × (Fin q × Fin q) where
  toFun state := ((state 0, state 1), (state 2, state 3))
  invFun pair := ![pair.1.1, pair.1.2, pair.2.1, pair.2.2]
  left_inv state := by funext i; fin_cases i <;> rfl
  right_inv pair := rfl

private theorem sum_pairProduct (order : Equiv.Perm (Fin 4))
    (f g : Fin q × Fin q → Qbar) :
    (∑ state : Fin 4 → Fin q,
      f (state (order 0), state (order 1)) * g (state (order 2), state (order 3))) =
      (∑ pair, f pair) * (∑ pair, g pair) := by
  calc
    _ = ∑ pair : (Fin q × Fin q) × (Fin q × Fin q), f pair.1 * g pair.2 :=
      Equiv.sum_comp ((Equiv.arrowCongr order.symm (Equiv.refl (Fin q))).trans (colourPairs q)) _
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro pair _
      rw [Finset.mul_sum]

/-- Each smoothing contributes the product of its two inverse-wire coefficients. -/
theorem loopTensor_coefficient (inverseWire : Fin q → Fin q → Qbar) (a : Fin 4 → Fin q) :
    L.coefficient (loopTensor inverseWire) a =
      inverseWireCoefficient L inverseWire (a 0) (a 1) *
        inverseWireCoefficient L inverseWire (a 2) (a 3) +
      inverseWireCoefficient L inverseWire (a 0) (a 3) *
        inverseWireCoefficient L inverseWire (a 1) (a 2) := by
  classical
  let portion (i j : Fin 4) (pair : Fin q × Fin q) : Qbar :=
    inverseWire pair.1 pair.2 * L.dualLetter (a i) pair.1 * L.dualLetter (a j) pair.2
  let across : Equiv.Perm (Fin 4) := Equiv.ofBijective ![0, 3, 1, 2] (by decide)
  have across_sum := sum_pairProduct across (portion 0 3) (portion 1 2)
  change (∑ x : Fin 4 → Fin q, portion 0 3 (x 0, x 3) * portion 1 2 (x 1, x 2)) = _ at across_sum
  have along_sum := sum_pairProduct (Equiv.refl (Fin 4)) (portion 0 1) (portion 2 3)
  change (∑ x : Fin 4 → Fin q, portion 0 1 (x 0, x 1) * portion 2 3 (x 2, x 3)) = _ at along_sum
  calc
    _ = ∑ x : Fin 4 → Fin q,
        (portion 0 1 (x 0, x 1) * portion 2 3 (x 2, x 3) +
          portion 0 3 (x 0, x 3) * portion 1 2 (x 1, x 2)) := by
      unfold Lettering.coefficient Signature.onLetters
      change (∑ x : Fin 4 → Fin q, (loopTensor inverseWire).table x *
        ∏ j : Fin 4, L.dualLetter (a j) (x j)) = _
      apply Finset.sum_congr rfl
      intro x _
      simp only [loopTensor, portion, Fin.prod_univ_four]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, along_sum, across_sum]; rfl

/-- If the inverse wire pairs only letters of mutually inverse degrees, every nonzero
coefficient of its loop tensor has trivial cyclic reading. -/
theorem loopTensor_readsTrivially [Group Γ] (inverseWire : Fin q → Fin q → Qbar)
    (support : ∀ i j, inverseWireCoefficient L inverseWire i j ≠ 0 → L.deg i * L.deg j = 1)
    (a : Fin 4 → Fin q) (nonnull : L.coefficient (loopTensor inverseWire) a ≠ 0) :
    (List.ofFn fun i => L.deg (a i)).prod = 1 := by
  rw [loopTensor_coefficient L] at nonnull
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  change L.deg (a 0) * (L.deg (a 1) * (L.deg (a 2) * L.deg (a 3))) = 1
  by_cases first : inverseWireCoefficient L inverseWire (a 0) (a 1) *
      inverseWireCoefficient L inverseWire (a 2) (a 3) = 0
  · rw [first, zero_add] at nonnull
    obtain ⟨h03, h12⟩ := mul_ne_zero_iff.mp nonnull
    rw [← mul_assoc (L.deg (a 1)), support _ _ h12, one_mul, support _ _ h03]
  · obtain ⟨h01, h23⟩ := mul_ne_zero_iff.mp first
    rw [← mul_assoc, support _ _ h01, one_mul, support _ _ h23]

end Undec.Medial
