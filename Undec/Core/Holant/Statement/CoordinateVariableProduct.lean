module

public import Undec.Core.Holant.Statement.CoordinateArithmetic
public import Mathlib.Tactic

/-!
# Common denominators for variable field products

The fixed-palette height bound does not apply when interpolation constructs
field values from the input. Here the rational structure constants remain
fixed, while both multiplicands may vary. A shared coordinate denominator
and numerator bound multiply at each step, so their binary sizes add over
an arbitrary input list.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical

/-- The rational coordinates of one input value, viewed as a finite set. -/
noncomputable def Presentation.coordinateValues {d : ℕ}
    (P : Presentation d) (x : P.K) : Finset ℚ :=
  Finset.univ.image (P.coordinates x)

theorem Presentation.coordinate_mem_coordinateValues {d : ℕ}
    (P : Presentation d) (x : P.K) (i : Fin P.dimension) :
    P.coordinates x i ∈ P.coordinateValues x := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- Every presented value has an explicit shared denominator in its
coordinates. The chosen numerator bound is positive even for dimension
zero. -/
theorem Presentation.coordinateBound_self {d : ℕ}
    (P : Presentation d) (x : P.K) :
    P.CoordinateBound
      (commonDenominator (P.coordinateValues x))
      (commonNumeratorBound (P.coordinateValues x)) x := by
  refine ⟨commonDenominator_pos _, ?_⟩
  intro i
  let q := P.coordinates x i
  exact ⟨commonNumerator (P.coordinateValues x) q,
    (commonNumerator_eq _
      (P.coordinate_mem_coordinateValues x i)).symm,
    commonNumerator_natAbs_le _
      (P.coordinate_mem_coordinateValues x i)⟩

/-- A fixed shared denominator and numerator bound for the rational
structure constants of a presentation. -/
theorem Presentation.structureCoeff_commonBound {d : ℕ}
    (P : Presentation d) (i j k : Fin P.dimension) :
    P.structureCoeff i j k =
        Rat.divInt
          (commonNumerator P.structureValues
            (P.structureCoeff i j k))
          (commonDenominator P.structureValues : ℤ) ∧
      (commonNumerator P.structureValues
        (P.structureCoeff i j k)).natAbs ≤
          commonNumeratorBound P.structureValues := by
  exact ⟨(commonNumerator_eq P.structureValues
      (P.structureCoeff_mem_structureValues i j k)).symm,
    commonNumerator_natAbs_le P.structureValues
      (P.structureCoeff_mem_structureValues i j k)⟩

/-- A double dot product of three common-denominator families preserves
one denominator. The numerator grows by the two finite loop bounds. -/
private theorem doubleSum_mul_mul_divInt
    {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ)
    (left : ι → ℤ) (right : κ → ℤ) (coeff : ι → κ → ℤ)
    (leftDen rightDen coeffDen leftBound rightBound coeffBound : ℕ)
    (hleft : ∀ i ∈ s, (left i).natAbs ≤ leftBound)
    (hright : ∀ j ∈ t, (right j).natAbs ≤ rightBound)
    (hcoeff : ∀ i ∈ s, ∀ j ∈ t,
      (coeff i j).natAbs ≤ coeffBound) :
    (∑ i ∈ s, ∑ j ∈ t,
        Rat.divInt (left i) (leftDen : ℤ) *
          Rat.divInt (right j) (rightDen : ℤ) *
          Rat.divInt (coeff i j) (coeffDen : ℤ)) =
      Rat.divInt (∑ i ∈ s, ∑ j ∈ t,
        left i * right j * coeff i j)
        ((leftDen * rightDen * coeffDen : ℕ) : ℤ) ∧
      (∑ i ∈ s, ∑ j ∈ t,
        left i * right j * coeff i j).natAbs ≤
        s.card * t.card * leftBound * rightBound * coeffBound := by
  constructor
  · simp_rw [Rat.divInt_mul_divInt]
    calc
      (∑ i ∈ s, ∑ j ∈ t,
          Rat.divInt (left i * right j * coeff i j)
            ((leftDen : ℤ) * (rightDen : ℤ) * (coeffDen : ℤ))) =
          ∑ i ∈ s,
            Rat.divInt (∑ j ∈ t,
              left i * right j * coeff i j)
              ((leftDen * rightDen * coeffDen : ℕ) : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Nat.cast_mul] using
          (sum_divInt_eq t
            (fun j => left i * right j * coeff i j)
            (leftDen * rightDen * coeffDen))
      _ = _ := sum_divInt_eq s
        (fun i : ι => ∑ j ∈ t,
          left i * right j * coeff i j)
        (leftDen * rightDen * coeffDen)
  · have hterm (i : ι) (hi : i ∈ s) (j : κ) (hj : j ∈ t) :
        (left i * right j * coeff i j).natAbs ≤
          leftBound * rightBound * coeffBound := by
      simp only [Int.natAbs_mul]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (hleft i hi) (hright j hj))
        (hcoeff i hi j hj)
    have hinner (i : ι) (hi : i ∈ s) :
        (∑ j ∈ t, left i * right j * coeff i j).natAbs ≤
          t.card * (leftBound * rightBound * coeffBound) := by
      calc
        _ ≤ ∑ j ∈ t, (left i * right j * coeff i j).natAbs :=
          Int.natAbs_sum_le t _
        _ ≤ ∑ _j ∈ t, leftBound * rightBound * coeffBound := by
          apply Finset.sum_le_sum
          intro j hj
          exact hterm i hi j hj
        _ = _ := by simp
    calc
      _ ≤ ∑ i ∈ s,
          (∑ j ∈ t, left i * right j * coeff i j).natAbs :=
        Int.natAbs_sum_le s _
      _ ≤ ∑ _i ∈ s,
          t.card * (leftBound * rightBound * coeffBound) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hinner i hi
      _ = s.card * t.card * leftBound * rightBound *
          coeffBound := by simp [mul_assoc]

/-- Multiplication of two variable field values multiplies their common
denominators and numerator bounds, with only a fixed factor from the
presentation's multiplication table. -/
theorem Presentation.CoordinateBound.mul {d : ℕ}
    (P : Presentation d)
    {leftDen leftBound rightDen rightBound : ℕ}
    {left right : P.K}
    (hleft : P.CoordinateBound leftDen leftBound left)
    (hright : P.CoordinateBound rightDen rightBound right) :
    P.CoordinateBound
      (leftDen * rightDen *
        commonDenominator P.structureValues)
      (P.dimension * P.dimension * leftBound * rightBound *
        commonNumeratorBound P.structureValues)
      (left * right) := by
  classical
  let C := commonDenominator P.structureValues
  let B := commonNumeratorBound P.structureValues
  refine ⟨Nat.mul_pos (Nat.mul_pos hleft.denominator_pos
    hright.denominator_pos)
    (commonDenominator_pos P.structureValues), ?_⟩
  intro i
  let a (j : Fin P.dimension) : ℤ :=
    Classical.choose (hleft.coordinates j)
  let b (k : Fin P.dimension) : ℤ :=
    Classical.choose (hright.coordinates k)
  let c (j k : Fin P.dimension) : ℤ :=
    commonNumerator P.structureValues (P.structureCoeff i j k)
  have ha (j : Fin P.dimension) :
      P.coordinates left j = Rat.divInt (a j) (leftDen : ℤ) ∧
      (a j).natAbs ≤ leftBound :=
    Classical.choose_spec (hleft.coordinates j)
  have hb (k : Fin P.dimension) :
      P.coordinates right k = Rat.divInt (b k) (rightDen : ℤ) ∧
      (b k).natAbs ≤ rightBound :=
    Classical.choose_spec (hright.coordinates k)
  have hc (j k : Fin P.dimension) :
      P.structureCoeff i j k = Rat.divInt (c j k) (C : ℤ) ∧
      (c j k).natAbs ≤ B :=
    P.structureCoeff_commonBound i j k
  have hsum := doubleSum_mul_mul_divInt
    (Finset.univ : Finset (Fin P.dimension))
    (Finset.univ : Finset (Fin P.dimension))
    a b c leftDen rightDen C leftBound rightBound B
    (by intro j _; exact (ha j).2)
    (by intro k _; exact (hb k).2)
    (by intro j _ k _; exact (hc j k).2)
  refine ⟨∑ j : Fin P.dimension,
      ∑ k : Fin P.dimension, a j * b k * c j k,
    ?_, ?_⟩
  · calc
      P.coordinates (left * right) i =
          ∑ j : Fin P.dimension,
            ∑ k : Fin P.dimension,
              P.coordinates left j * P.coordinates right k *
                P.structureCoeff i j k :=
        congrFun (P.coordinates_mul_eq_coordinateMul left right) i
      _ = ∑ j : Fin P.dimension,
            ∑ k : Fin P.dimension,
              Rat.divInt (a j) (leftDen : ℤ) *
                Rat.divInt (b k) (rightDen : ℤ) *
                Rat.divInt (c j k) (C : ℤ) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [(ha j).1, (hb k).1, (hc j k).1]
      _ = Rat.divInt
            (∑ j : Fin P.dimension,
              ∑ k : Fin P.dimension, a j * b k * c j k)
            ((leftDen * rightDen * C : ℕ) : ℤ) := hsum.1
  · simpa only [Finset.card_univ, Fintype.card_fin] using hsum.2

/-- Arbitrary field products carry a shared coordinate denominator. The
bound depends multiplicatively on the input coordinate bounds, and has
fixed per-factor overhead from the presentation. -/
theorem Presentation.coordinateBound_listProd_variable {d : ℕ}
    (P : Presentation d) (xs : List P.K) :
    P.CoordinateBound
      ((commonDenominator (P.coordinateValues 1)) *
        (xs.map fun x =>
          commonDenominator (P.coordinateValues x) *
            commonDenominator P.structureValues).prod)
      ((commonNumeratorBound (P.coordinateValues 1)) *
        (xs.map fun x =>
          P.dimension * P.dimension *
            commonNumeratorBound (P.coordinateValues x) *
            commonNumeratorBound P.structureValues).prod)
      xs.prod := by
  induction xs with
  | nil => simpa using P.coordinateBound_self 1
  | cons x xs ih =>
      have hstep := (P.coordinateBound_self x).mul P ih
      simpa [List.prod_cons, mul_assoc, mul_left_comm,
        mul_comm] using hstep

end Undec.Core.Holant.Statement
