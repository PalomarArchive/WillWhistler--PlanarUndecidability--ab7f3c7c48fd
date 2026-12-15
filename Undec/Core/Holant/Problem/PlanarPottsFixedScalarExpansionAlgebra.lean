module

public import Undec.Core.Holant.Problem.PlanarPottsFixedFieldPoint
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Field algebra for fixed-scalar Potts expansions

This is the algebraic interface used by the generic stretch/thickening
case of Jaeger–Vertigan–Welsh interpolation. It concerns a fixed
nonzero Potts point and supplies no graph writer or hardness theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

variable {K : Type*} [Field K]

/-- The scalar obtained by summing the internal spins on a path of
`r` edges, for distinct endpoint colours. -/
noncomputable def pottsScalarSeriesFactor (q v : K) (r : ℕ) : K :=
  ((q + v) ^ r - v ^ r) / q

/-- The effective edge weight of a series path, when its factor is
nonzero. The nonzero condition is supplied separately. -/
noncomputable def pottsScalarSeriesWeight (q v : K) (r : ℕ) : K :=
  v ^ r / pottsScalarSeriesFactor q v r

theorem pottsScalarSeriesFactor_mul (q v : K) (r : ℕ)
    (hq : q ≠ 0) :
    q * pottsScalarSeriesFactor q v r + v ^ r = (q + v) ^ r := by
  unfold pottsScalarSeriesFactor
  field_simp
  ring

/-- A non-torsion first Tutte coordinate makes every positive
stretch denominator nonzero. -/
theorem pottsScalarSeriesFactor_ne_zero (q v : K) (r : ℕ)
    (hq : q ≠ 0) (hv : v ≠ 0)
    (hpow : (1 + q / v) ^ r ≠ 1) :
    pottsScalarSeriesFactor q v r ≠ 0 := by
  have hbase : q + v = v * (1 + q / v) := by
    field_simp
    ring
  have hfactor := pottsScalarSeriesFactor_mul q v r hq
  intro hzero
  rw [hzero, mul_zero, zero_add, hbase, mul_pow] at hfactor
  have hvanish : v ^ r * ((1 + q / v) ^ r - 1) = 0 := by
    calc
      v ^ r * ((1 + q / v) ^ r - 1) =
          v ^ r * (1 + q / v) ^ r - v ^ r := by ring
      _ = 0 := by rw [← hfactor]; ring
  rcases mul_eq_zero.mp hvanish with hz | hz
  · exact pow_ne_zero r hv hz
  · exact hpow (sub_eq_zero.mp hz)

/-- The first Tutte coordinate of the effective series edge is
the corresponding positive power of the original coordinate. -/
theorem pottsScalarSeriesWeight_coordinate (q v : K) (r : ℕ)
    (hq : q ≠ 0) (hv : v ≠ 0) :
    1 + q / pottsScalarSeriesWeight q v r =
      (1 + q / v) ^ r := by
  have hmass := pottsScalarSeriesFactor_mul q v r hq
  have hvpow : v ^ r ≠ 0 := pow_ne_zero r hv
  unfold pottsScalarSeriesWeight
  have hleft :
      1 + q / (v ^ r / pottsScalarSeriesFactor q v r) =
        (v ^ r + q * pottsScalarSeriesFactor q v r) / v ^ r := by
    field_simp [hvpow]
  rw [hleft, add_comm, hmass]
  rw [← div_pow]
  congr 1
  field_simp
  ring

/-- A nonzero, non-torsion field element has distinct natural powers. -/
theorem pottsScalarPowers_injective (z : K)
    (hz : z ≠ 0) (hfinite : ¬ IsOfFinOrder z) :
    Function.Injective (fun r : ℕ => z ^ r) := by
  intro r s hrs
  have helper : ∀ a b : ℕ, a ≤ b → z ^ a = z ^ b → a = b := by
    intro a b hab hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hkpow : z ^ k = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero a hz)
      calc
        z ^ a * z ^ k = z ^ (a + k) := (pow_add z a k).symm
        _ = z ^ a := hp.symm
        _ = z ^ a * 1 := by simp
    have hkzero : k = 0 := by
      by_contra hk
      exact hfinite ((isOfFinOrder_iff_pow_eq_one).2
        ⟨k, Nat.pos_of_ne_zero hk, hkpow⟩)
    simp [hkzero]
  by_cases hle : r ≤ s
  · exact helper r s hle hrs
  · exact (helper s r (Nat.le_of_not_ge hle) hrs.symm).symm

/-- Nonzero, non-torsion `1+v` gives distinct thickening nodes. -/
theorem pottsScalarThickeningNodes_injective (v : K)
    (hy0 : 1 + v ≠ 0) (hy : ¬ IsOfFinOrder (1 + v)) :
    Function.Injective (fun r : ℕ => (1 + v) ^ r - 1) := by
  intro r s hrs
  have hpow : (1 + v) ^ r = (1 + v) ^ s := by
    linear_combination hrs
  exact pottsScalarPowers_injective (1 + v) hy0 hy hpow

/-- On the generic stretch branch, every positive path has a
well-defined nonzero normalization factor. -/
theorem pottsScalarSeriesFactor_ne_zero_of_not_finite
    (q v : K) (r : ℕ) (hq : q ≠ 0) (hv : v ≠ 0)
    (hfinite : ¬ IsOfFinOrder (1 + q / v)) :
    pottsScalarSeriesFactor q v (r + 1) ≠ 0 := by
  apply pottsScalarSeriesFactor_ne_zero q v (r + 1) hq hv
  intro hpow
  exact hfinite ((isOfFinOrder_iff_pow_eq_one).2
    ⟨r + 1, Nat.succ_pos r, hpow⟩)

/-- The effective edge weights obtained by positive series lengths
are pairwise distinct on the generic stretch branch. -/
theorem pottsScalarSeriesNodes_injective (q v : K)
    (hq : q ≠ 0) (hv : v ≠ 0)
    (hx0 : 1 + q / v ≠ 0)
    (hfinite : ¬ IsOfFinOrder (1 + q / v)) :
    Function.Injective
      (fun r : ℕ => pottsScalarSeriesWeight q v (r + 1)) := by
  intro r s hrs
  change pottsScalarSeriesWeight q v (r + 1) =
    pottsScalarSeriesWeight q v (s + 1) at hrs
  have hpow : (1 + q / v) ^ (r + 1) =
      (1 + q / v) ^ (s + 1) := by
    rw [← pottsScalarSeriesWeight_coordinate q v (r + 1) hq hv,
      ← pottsScalarSeriesWeight_coordinate q v (s + 1) hq hv,
      hrs]
  have hlen :=
    pottsScalarPowers_injective (1 + q / v) hx0 hfinite hpow
  omega

end Undec.Core.Holant.Problem
