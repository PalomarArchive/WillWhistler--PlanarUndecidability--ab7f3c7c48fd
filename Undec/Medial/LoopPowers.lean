module

public import Undec.Medial.Physical

/-! Loop tensor chains in the physical two-unit matrix algebra. -/

@[expose] public section

namespace Undec.Medial

open Undec.Core.Holant.TwoUnitPlane

/-- The loop-tensor chain has the two cyclic pairings with coefficients
`1` and `((q+1)^k-1)/q`. -/
theorem loopPower_eq {K : Type} [Field K] [CharZero K] {q : ℕ} (hq : 0 < q) (k : ℕ) :
    (matrixValue (X := Fin q) ((1 : K), 1)) ^ k =
      matrixValue (1, (((q : K) + 1) ^ k - 1) / q) := by
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  induction k with
  | zero => simp [matrixValue]
  | succ k ih =>
      rw [pow_succ, ih, ← matrixValue_vertical, Fintype.card_fin]
      apply congrArg (matrixValue (X := Fin q))
      apply Prod.ext
      · simp [vertical]
      · simp only [vertical, mul_one, pow_succ]
        field_simp
        ring

/-- Powers of the physical loop matrix are pairwise nonproportional on at least two colours. -/
theorem loopPower_nonproportional {K : Type} [Field K] [CharZero K] {q : ℕ}
    (hq : 2 ≤ q) {m n : ℕ} (hne : m ≠ n) (scalar : K) :
    (matrixValue (X := Fin q) ((1 : K), 1)) ^ m ≠
      scalar • (matrixValue (X := Fin q) ((1 : K), 1)) ^ n := by
  intro h
  let _ : Nontrivial (Fin q) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by
    have hval := congrArg Fin.val h
    change 0 = 1 at hval
    omega⟩⟩
  have hqPos : 0 < q := by omega
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hqPos.ne'
  rw [loopPower_eq hqPos, loopPower_eq hqPos] at h
  have coords := matrixValue_injective (X := Fin q) (F := K)
    (h.trans ((matrixLinear (X := Fin q) (F := K)).map_smul scalar
      (1, (((q : K) + 1) ^ n - 1) / q)).symm)
  have hscalar : scalar = 1 := by
    simpa using (congrArg Prod.fst coords).symm
  subst scalar
  have hcoeff := congrArg Prod.snd coords
  simp only [one_smul] at hcoeff
  have hpow := congrArg (fun c : K => c * q) hcoeff
  simp only [div_mul_cancel₀ _ hqK] at hpow
  have hn : (q + 1 : ℕ) ^ m = (q + 1 : ℕ) ^ n := by
    exact_mod_cast (sub_left_inj.mp hpow)
  exact hne (Nat.pow_right_injective (by omega : 2 ≤ q + 1) hn)

end Undec.Medial
