module

public import Undec.Network.FourierSelectorReadings
public import Undec.Medial.LoopReading

/-! The binary equality wire and loop tensor in a Fourier lettering. -/

@[expose] public section

namespace Undec.Fourier

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {Γ : Type} [Group Γ]
variable (r s : Qbar) (hr : IsPrimitiveRoot r m) (hs : IsPrimitiveRoot s n)
variable (first : Multiplicative (ZMod m) →* Γ) (second : Multiplicative (ZMod n) →* Γ)

private theorem dualLetter_eq_block_pointwise (i x : Fin (m + n)) :
    (lettering r s hr hs first second).dualLetter i x =
      blockLetter r s (dual ((blockNumber m n).symm i)) ((blockNumber m n).symm x) /
        blockSize ((blockNumber m n).symm i) := by
  simpa only [Equiv.apply_symm_apply, div_eq_mul_inv, mul_comm] using
    congrFun (dualLetter_eq_block r s hr hs first second ((blockNumber m n).symm i)) x

theorem binaryEquality_dual_value (i : Fin (m + n)) :
    let dualIndex := blockNumber m n (dual ((blockNumber m n).symm i))
    (equality Qbar (m + n) 2).onLetters
      (fun j => (lettering r s hr hs first second).letter (![i, dualIndex] j)) =
      blockSize ((blockNumber m n).symm i) := by
  intro j
  calc
    _ = ∑ x : Fin (m + n), ∏ k : Fin 2,
        (lettering r s hr hs first second).letter (![i, j] k) x :=
      Lettering.equality_onLetters (by decide) _
    _ = ∑ x : Blocks m n, blockLetter r s ((blockNumber m n).symm i) x *
        blockLetter r s (dual ((blockNumber m n).symm i)) x := by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      change (∑ x : Fin (m + n), blockLetter r s ((blockNumber m n).symm i) ((blockNumber m n).symm x) *
        blockLetter r s ((blockNumber m n).symm j) ((blockNumber m n).symm x)) = _
      rw [show j = _ from rfl, Equiv.symm_apply_apply]
      exact Equiv.sum_comp (blockNumber m n).symm (fun x : Blocks m n =>
        blockLetter r s ((blockNumber m n).symm i) x *
          blockLetter r s (dual ((blockNumber m n).symm i)) x)
    _ = _ := by simp only [blockLetter_pairing r s hr hs, ite_true, eq_self]

private theorem degree_dual (i : Fin (m + n)) :
    (lettering r s hr hs first second).deg (blockNumber m n (dual ((blockNumber m n).symm i))) =
      ((lettering r s hr hs first second).deg i)⁻¹ := by
  simp only [lettering, Equiv.symm_apply_apply]
  cases h : (blockNumber m n).symm i with
  | inl a =>
    change first (Multiplicative.ofAdd (-a)) = (first (Multiplicative.ofAdd a))⁻¹
    exact map_inv _ _
  | inr b =>
    change second (Multiplicative.ofAdd (-b)) = (second (Multiplicative.ofAdd b))⁻¹
    exact map_inv _ _

theorem equalityInverseWire_support (i j : Fin (m + n))
    (h : Medial.inverseWireCoefficient (lettering r s hr hs first second)
      (fun x y => if x = y then 1 else 0) i j ≠ 0) :
    (lettering r s hr hs first second).deg i * (lettering r s hr hs first second).deg j = 1 := by
  classical
  let e := blockNumber m n
  let L := lettering r s hr hs first second
  have evaluation : Medial.inverseWireCoefficient L (fun x y => if x = y then 1 else 0) i j =
      ∑ x : Fin (m + n), L.dualLetter i x * L.dualLetter j x := by
    simp only [Medial.inverseWireCoefficient, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
    simp
  have test (different : e.symm j ≠ dual (e.symm i)) :
      (∑ x : Fin (m + n), L.dualLetter i x * L.dualLetter j x) = 0 := by
    simp_rw [L, dualLetter_eq_block_pointwise r s hr hs first second, div_mul_div_comm]
    rw [← Finset.sum_div, Equiv.sum_comp e.symm (fun x : Blocks m n =>
      blockLetter r s (dual (e.symm i)) x * blockLetter r s (dual (e.symm j)) x),
      blockLetter_pairing r s hr hs]
    have hd : dual (e.symm j) ≠ dual (dual (e.symm i)) :=
      fun heq => different (dual_involutive.injective heq)
    simp [e, hd]
  have index : j = e (dual (e.symm i)) := by
    by_contra different
    have hh : e.symm j ≠ dual (e.symm i) := fun heq => different ((e.apply_symm_apply j).symm.trans
      (congrArg e heq))
    exact h (evaluation.trans (test hh))
  rw [index, degree_dual r s hr hs first second, mul_inv_cancel]

/-- The equality-wire loop tensor has trivial readings in the two-block Fourier basis. -/
theorem equalityLoop_readsTrivially :
    (lettering r s hr hs first second).ConstraintReadsTrivially
      (Medial.loopTensor (fun x y : Fin (m + n) => if x = y then 1 else 0)) :=
  Medial.loopTensor_readsTrivially _ _ (equalityInverseWire_support r s hr hs first second)

end Undec.Fourier
