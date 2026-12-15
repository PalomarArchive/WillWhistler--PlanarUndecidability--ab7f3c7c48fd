module

public import Undec.Core.Holant.Problem.PlanarPottsFlowTransform
public import Mathlib.Tactic

/-!
# Coefficients of the Potts-to-flow transform

The E5 postprocessor needs one coefficient of the Bernstein-form
polynomial. The formula below expresses it through ordinary integer
products and binomial coefficients, which have source-paid arithmetic
programs on physically bounded arguments.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial

private theorem coeff_one_sub_X_pow (n j : ℕ) :
    ((1 - X : Polynomial ℤ) ^ n).coeff j =
      (-1 : ℤ) ^ j * (n.choose j : ℤ) := by
  have hbase : (1 - X : Polynomial ℤ) =
      (-1 : Polynomial ℤ) * (X + C (-1)) := by
    simp only [map_neg, map_one]
    ring
  have hneg : (-1 : Polynomial ℤ) = C (-1 : ℤ) := by simp
  rw [hbase, mul_pow]
  rw [hneg]
  rw [← map_pow, coeff_C_mul, coeff_X_add_C_pow]
  by_cases hj : j ≤ n
  · have hn : n = (n - j) + j := by omega
    rw [hn, pow_add]
    rcases neg_one_pow_eq_or ℤ (n - j) with hsign | hsign
    · simp [hsign, mul_comm]
    · simp [hsign, mul_comm]
  · have hzero : n.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

/-- The integer coefficient at `δ` of the scaled transform. Terms with
`i > δ` vanish; binomial coefficients also vanish beyond the remaining
degree. -/
theorem scaledFlowFromPottsRow_coeff
    (q : ℤ) (m δ : ℕ) (z : ℕ → ℤ) :
    (scaledFlowFromPottsRow q m z).coeff δ =
      ∑ i ∈ Finset.range (m + 1),
        if i ≤ δ then
          z i * q ^ i * (-1 : ℤ) ^ (δ - i) *
            ((m - i).choose (δ - i) : ℤ)
        else 0 := by
  classical
  unfold scaledFlowFromPottsRow
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  have hterm :
      C (z i) * (C q * X) ^ i * (1 - X) ^ (m - i) =
        C (z i * q ^ i) *
          (X ^ i * (1 - X) ^ (m - i)) := by
    rw [mul_pow, ← map_pow, map_mul]
    ring
  rw [hterm, coeff_C_mul, coeff_X_pow_mul',
    coeff_one_sub_X_pow]
  split_ifs <;> ring

/-- One unscaled coefficient is a rational quotient of an explicit
signed integer sum. This is the scalar computed by the E5 row
postprocessor; the polynomial identity supplies its correctness. -/
theorem flowSupportFromPottsRow_coeff
    (q : ℤ) (n m δ : ℕ) (z : ℕ → ℤ) :
    (flowSupportFromPottsRow q n m z).coeff δ =
      ((∑ i ∈ Finset.range (m + 1),
        if i ≤ δ then
          z i * q ^ i * (-1 : ℤ) ^ (δ - i) *
            ((m - i).choose (δ - i) : ℤ)
        else 0 : ℤ) : ℚ) / (q : ℚ) ^ n := by
  unfold flowSupportFromPottsRow
  rw [coeff_C_mul, coeff_map, scaledFlowFromPottsRow_coeff]
  change ((q : ℚ) ^ n)⁻¹ * _ = _
  rw [div_eq_mul_inv, mul_comm]
  simp [Int.castRingHom]

end Undec.Core.Holant.Problem
