module

public import Undec.Core.Holant.Statement.CoordinateVariableProduct
public import Mathlib.Tactic

/-!
# Arithmetic on shared coordinate bounds

Variable products preserve a shared rational denominator. Polynomial
coefficient recurrences also add and negate intermediate field values.
These rules keep every coordinate on one explicit denominator, with
numerator growth that can later be measured in binary bits.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical

/-- Zero fits any positive shared denominator and any numerator bound. -/
theorem Presentation.coordinateBound_zero {d : ℕ}
    (P : Presentation d) (D B : ℕ) (hD : 0 < D) :
    P.CoordinateBound D B 0 := by
  refine ⟨hD, ?_⟩
  intro i
  refine ⟨0, ?_, by simp⟩
  simp [Rat.divInt_eq_div]

/-- Increasing only the numerator bound preserves a coordinate bound. -/
theorem Presentation.CoordinateBound.monoNumerator {d : ℕ}
    (P : Presentation d)
    {D B B' : ℕ} {x : P.K}
    (hbound : P.CoordinateBound D B x)
    (hle : B ≤ B') :
    P.CoordinateBound D B' x := by
  refine ⟨hbound.denominator_pos, ?_⟩
  intro i
  obtain ⟨num, hnum, hsize⟩ := hbound.coordinates i
  exact ⟨num, hnum, hsize.trans hle⟩

/-- Enlarging a shared denominator by a positive factor multiplies its
numerator bound by the same factor. -/
theorem Presentation.CoordinateBound.scaleDenominator {d : ℕ}
    (P : Presentation d)
    {D B : ℕ} {x : P.K}
    (hbound : P.CoordinateBound D B x)
    (factor : ℕ) (hfactor : 0 < factor) :
    P.CoordinateBound (D * factor) (B * factor) x := by
  refine ⟨Nat.mul_pos hbound.denominator_pos hfactor, ?_⟩
  intro i
  obtain ⟨numerator, hcoord, hnum⟩ := hbound.coordinates i
  refine ⟨numerator * (factor : ℤ), ?_, ?_⟩
  · rw [hcoord]
    have hfactorNe : (factor : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hfactor)
    simpa only [Nat.cast_mul] using
      (Rat.divInt_mul_right hfactorNe).symm
  · simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      Nat.mul_le_mul_right factor hnum

/-- Negation preserves the shared denominator and numerator bound. -/
theorem Presentation.CoordinateBound.neg {d : ℕ}
    (P : Presentation d)
    {D B : ℕ} {x : P.K}
    (hbound : P.CoordinateBound D B x) :
    P.CoordinateBound D B (-x) := by
  refine ⟨hbound.denominator_pos, ?_⟩
  intro i
  obtain ⟨numerator, hcoord, hnum⟩ := hbound.coordinates i
  refine ⟨-numerator, ?_, ?_⟩
  · rw [show P.coordinates (-x) i =
        -(P.coordinates x i) from
      congrFun (map_neg P.coordinates x) i, hcoord]
    simp only [Rat.neg_divInt]
  · simpa using hnum

/-- Addition of two variable field values uses the product denominator.
The cross-multiplied numerators add. -/
theorem Presentation.CoordinateBound.add {d : ℕ}
    (P : Presentation d)
    {leftDen leftBound rightDen rightBound : ℕ}
    {left right : P.K}
    (hleft : P.CoordinateBound leftDen leftBound left)
    (hright : P.CoordinateBound rightDen rightBound right) :
    P.CoordinateBound
      (leftDen * rightDen)
      (leftBound * rightDen + rightBound * leftDen)
      (left + right) := by
  refine ⟨Nat.mul_pos hleft.denominator_pos
    hright.denominator_pos, ?_⟩
  intro i
  obtain ⟨a, ha, haBound⟩ := hleft.coordinates i
  obtain ⟨b, hb, hbBound⟩ := hright.coordinates i
  refine ⟨a * (rightDen : ℤ) + b * (leftDen : ℤ), ?_, ?_⟩
  · rw [show P.coordinates (left + right) i =
        P.coordinates left i + P.coordinates right i from
      congrFun (map_add P.coordinates left right) i, ha, hb]
    have hleftNe : (leftDen : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hleft.denominator_pos)
    have hrightNe : (rightDen : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hright.denominator_pos)
    simpa only [Nat.cast_mul] using
      Rat.divInt_add_divInt a b hleftNe hrightNe
  · have hraw := Int.natAbs_add_le
      (a * (rightDen : ℤ)) (b * (leftDen : ℤ))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hraw
    have ha' := Nat.mul_le_mul_right rightDen haBound
    have hb' := Nat.mul_le_mul_right leftDen hbBound
    omega

/-- Adding values already on the same denominator only adds their
numerator bounds; it does not square the denominator. -/
theorem Presentation.CoordinateBound.addSameDenominator {d : ℕ}
    (P : Presentation d)
    {D leftBound rightBound : ℕ}
    {left right : P.K}
    (hleft : P.CoordinateBound D leftBound left)
    (hright : P.CoordinateBound D rightBound right) :
    P.CoordinateBound D (leftBound + rightBound)
      (left + right) := by
  refine ⟨hleft.denominator_pos, ?_⟩
  intro i
  obtain ⟨a, ha, haBound⟩ := hleft.coordinates i
  obtain ⟨b, hb, hbBound⟩ := hright.coordinates i
  refine ⟨a + b, ?_, ?_⟩
  · rw [show P.coordinates (left + right) i =
        P.coordinates left i + P.coordinates right i from
      congrFun (map_add P.coordinates left right) i, ha, hb]
    simp [Rat.divInt_eq_div, add_div]
  · exact (Int.natAbs_add_le a b).trans
      (Nat.add_le_add haBound hbBound)

/-- Subtraction combines the variable denominator rule with negation. -/
theorem Presentation.CoordinateBound.sub {d : ℕ}
    (P : Presentation d)
    {leftDen leftBound rightDen rightBound : ℕ}
    {left right : P.K}
    (hleft : P.CoordinateBound leftDen leftBound left)
    (hright : P.CoordinateBound rightDen rightBound right) :
    P.CoordinateBound
      (leftDen * rightDen)
      (leftBound * rightDen + rightBound * leftDen)
      (left - right) := by
  simpa only [sub_eq_add_neg] using
    hleft.add P (hright.neg P)

theorem Presentation.CoordinateBound.subSameDenominator {d : ℕ}
    (P : Presentation d)
    {D leftBound rightBound : ℕ}
    {left right : P.K}
    (hleft : P.CoordinateBound D leftBound left)
    (hright : P.CoordinateBound D rightBound right) :
    P.CoordinateBound D (leftBound + rightBound)
      (left - right) := by
  simpa only [sub_eq_add_neg] using
    hleft.addSameDenominator P (hright.neg P)

end Undec.Core.Holant.Statement
