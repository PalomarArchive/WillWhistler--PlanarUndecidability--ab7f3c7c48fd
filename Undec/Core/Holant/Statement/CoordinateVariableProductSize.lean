module

public import Undec.Core.Holant.Statement.CoordinateVariableProduct
public import Undec.Core.Holant.Statement.FieldListSumProgram
public import Mathlib.Tactic

/-!
# Binary sizes of variable field products

The common-denominator invariant becomes a polynomial bit bound because
the presentation dimension and multiplication table are fixed. These
lemmas connect the arithmetic invariant to the canonical field encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

theorem size_commonDenominator_le (values : Finset ℚ) :
    Nat.size (commonDenominator values) ≤
      1 + ∑ q ∈ values, Nat.size q.den := by
  classical
  unfold commonDenominator
  induction values using Finset.induction with
  | empty => simp
  | @insert q rest hq ih =>
      rw [Finset.prod_insert hq, Finset.sum_insert hq]
      have hmul := natBitEncoding_size_mul_le q.den
        (∏ x ∈ rest, x.den)
      simp only [natBitEncoding_size_eq_natSize] at hmul
      omega

theorem size_sup_ratHeight_le
    (values : Finset ℚ) (bound : ℕ)
    (hbound : ∀ q ∈ values,
      Nat.size (ratHeight q) ≤ bound) :
    Nat.size (values.sup ratHeight) ≤ bound := by
  classical
  apply Nat.size_le.mpr
  have hsub : 2 ^ bound - 1 < 2 ^ bound :=
    Nat.sub_lt (pow_pos (by decide : 0 < 2) _) (by decide)
  apply lt_of_le_of_lt (Finset.sup_le ?_) hsub
  intro q hq
  have hsize := Nat.lt_size_self (ratHeight q)
  have hpower := Nat.pow_le_pow_right
    (by omega : 0 < 2) (hbound q hq)
  omega

theorem size_commonNumeratorBound_le
    (values : Finset ℚ) (bound : ℕ)
    (hbound : ∀ q ∈ values,
      Nat.size (ratHeight q) ≤ bound) :
    Nat.size (commonNumeratorBound values) ≤
      3 + (values.card + 1) * bound := by
  classical
  have hsup := size_sup_ratHeight_le values bound hbound
  have hmax :
      Nat.size (max 1 (values.sup ratHeight)) ≤ bound + 2 := by
    have hle : max 1 (values.sup ratHeight) ≤
        1 + values.sup ratHeight := by omega
    have hsize := Nat.size_le_size hle
    have hadd := natBitEncoding_size_add_le 1
      (values.sup ratHeight)
    simp only [natBitEncoding_size_eq_natSize] at hadd
    norm_num at hadd
    omega
  have hden :
      Nat.size (commonDenominator values) ≤
        1 + values.card * bound := by
    have hsum : (∑ q ∈ values, Nat.size q.den) ≤
        values.card * bound := by
      calc
        _ ≤ ∑ _q ∈ values, bound := by
          apply Finset.sum_le_sum
          intro q hq
          exact (Nat.size_le_size
            (den_le_ratHeight q)).trans (hbound q hq)
        _ = _ := by simp
    have hD := size_commonDenominator_le values
    omega
  have hmul := natBitEncoding_size_mul_le
    (max 1 (values.sup ratHeight))
    (commonDenominator values)
  simp only [natBitEncoding_size_eq_natSize] at hmul
  unfold commonNumeratorBound
  have hbound' :
      Nat.size
          (max 1 (values.sup ratHeight) *
            commonDenominator values) ≤
        3 + values.card * bound + bound := by omega
  simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using hbound'

/-- The set of distinct coordinates has at most the fixed presentation
dimension many entries. -/
theorem Presentation.coordinateValues_card_le {d : ℕ}
    (P : Presentation d) (x : P.K) :
    (P.coordinateValues x).card ≤ P.dimension := by
  classical
  unfold Presentation.coordinateValues
  simpa using
    (Finset.card_image_le
      (s := (Finset.univ : Finset (Fin P.dimension)))
      (f := P.coordinates x))

/-- The shared denominator of one input value has binary length linear
in the value's canonical coordinate word. -/
theorem Presentation.coordinateDenominator_size_le {d : ℕ}
    (P : Presentation d) (x : P.K) :
    Nat.size (commonDenominator (P.coordinateValues x)) ≤
      1 + P.dimension * P.bitEncoding.size x := by
  let S := P.bitEncoding.size x
  have hentry (q : ℚ) (hq : q ∈ P.coordinateValues x) :
      Nat.size q.den ≤ S := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact (Nat.size_le_size
      (den_le_ratHeight (P.coordinates x i))).trans
      ((heightSize_le_rationalSize _).trans
        (P.coordinate_size_le_fieldSize x i))
  have hsum :
      (∑ q ∈ P.coordinateValues x, Nat.size q.den) ≤
        (P.coordinateValues x).card * S := by
    calc
      _ ≤ ∑ _q ∈ P.coordinateValues x, S := by
        apply Finset.sum_le_sum
        intro q hq
        exact hentry q hq
      _ = _ := by simp
  have hden := size_commonDenominator_le (P.coordinateValues x)
  have hcard := P.coordinateValues_card_le x
  dsimp [S] at *
  nlinarith

/-- The shared numerator bound of one input value also has binary
length linear in its coordinate word. -/
theorem Presentation.coordinateNumeratorBound_size_le {d : ℕ}
    (P : Presentation d) (x : P.K) :
    Nat.size (commonNumeratorBound (P.coordinateValues x)) ≤
      3 + (P.dimension + 1) * P.bitEncoding.size x := by
  have hentry (q : ℚ) (hq : q ∈ P.coordinateValues x) :
      Nat.size (ratHeight q) ≤ P.bitEncoding.size x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact (heightSize_le_rationalSize _).trans
      (P.coordinate_size_le_fieldSize x i)
  have hbound := size_commonNumeratorBound_le
    (P.coordinateValues x) (P.bitEncoding.size x) hentry
  have hcard := P.coordinateValues_card_le x
  nlinarith

/-- A shared coordinate bound controls the entire rational-vector
encoding, including the zero-dimensional case. -/
theorem Presentation.fieldSize_le_of_coordinateBound {d : ℕ}
    (P : Presentation d) {D B : ℕ} {x : P.K}
    (hbound : P.CoordinateBound D B x) :
    P.bitEncoding.size x ≤
      2 * (P.dimension *
        (3 * (Nat.size B + Nat.size D + 1) + 4) + 1) := by
  change (rationalVectorEncoding P.dimension).size
      (P.coordinates x) ≤ _
  apply (finitePiBitEncoding_size_le _ _ _ ?_).trans
  · rfl
  · intro i
    obtain ⟨numerator, hcoord, hnum⟩ := hbound.coordinates i
    have hheight := ratHeight_divInt_le numerator D
      hbound.denominator_pos
    have hmax : max numerator.natAbs D ≤ B + D := by omega
    have hheight' :
        ratHeight (P.coordinates x i) ≤ B + D := by
      rw [hcoord]
      exact hheight.trans hmax
    have hsize := Nat.size_le_size hheight'
    have hadd := natBitEncoding_size_add_le B D
    simp only [natBitEncoding_size_eq_natSize] at hadd
    have hrat := rationalSize_le_heightSize
      (P.coordinates x i)
    omega

/-- Fixed coefficient in the linear bit budget for one variable product
factor. Its dependence on the presentation is harmless: the presentation
is fixed before the input length varies. -/
noncomputable def Presentation.variableProductFactorCost {d : ℕ}
    (P : Presentation d) : ℕ :=
  5 + 2 * P.dimension + 2 * Nat.size P.dimension +
    Nat.size (commonDenominator P.structureValues) +
    Nat.size (commonNumeratorBound P.structureValues)

theorem Presentation.variableProductFactorCost_pos {d : ℕ}
    (P : Presentation d) :
    0 < P.variableProductFactorCost := by
  unfold Presentation.variableProductFactorCost
  omega

/-- Both common-denominator factors introduced by one variable field
operand fit a linear function of that operand's encoded length. -/
theorem Presentation.variableProductFactor_size_le {d : ℕ}
    (P : Presentation d) (x : P.K) :
    Nat.size
        (commonDenominator (P.coordinateValues x) *
          commonDenominator P.structureValues) +
      Nat.size
        (P.dimension * P.dimension *
          commonNumeratorBound (P.coordinateValues x) *
          commonNumeratorBound P.structureValues) ≤
      P.variableProductFactorCost * (P.bitEncoding.size x + 1) := by
  let S := P.bitEncoding.size x
  let D := commonDenominator P.structureValues
  let B := commonNumeratorBound P.structureValues
  let K := P.variableProductFactorCost
  have hden := P.coordinateDenominator_size_le x
  have hnum := P.coordinateNumeratorBound_size_le x
  have hmulDen := natBitEncoding_size_mul_le
    (commonDenominator (P.coordinateValues x)) D
  have hmulNum1 := natBitEncoding_size_mul_le
    P.dimension P.dimension
  have hmulNum2 := natBitEncoding_size_mul_le
    (P.dimension * P.dimension)
    (commonNumeratorBound (P.coordinateValues x))
  have hmulNum3 := natBitEncoding_size_mul_le
    (P.dimension * P.dimension *
      commonNumeratorBound (P.coordinateValues x)) B
  simp only [natBitEncoding_size_eq_natSize] at hmulDen hmulNum1 hmulNum2 hmulNum3
  have hcoeff :
      2 * P.dimension + 1 ≤ K := by
    dsimp [K, Presentation.variableProductFactorCost]
    omega
  have hconstant :
      4 + 2 * Nat.size P.dimension +
        Nat.size D + Nat.size B ≤ K := by
    dsimp [K, D, B,
      Presentation.variableProductFactorCost]
    omega
  have hscale := Nat.mul_le_mul_right S hcoeff
  dsimp [S, D, B] at *
  nlinarith

private theorem size_listProd_le
    (xs : List ℕ) :
    Nat.size xs.prod ≤ 1 + (xs.map Nat.size).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hmul := natBitEncoding_size_mul_le x xs.prod
      simp only [natBitEncoding_size_eq_natSize] at hmul
      simp only [List.prod_cons, List.map_cons, List.sum_cons]
      omega

/-- A list of encoded factors whose individual binary sizes have a
linear budget has a product with a linear budget in the complete framed
input size. -/
theorem size_map_prod_le
    {α : Type*} (E : BitEncoding α)
    (factor : α → ℕ) (cost : ℕ)
    (hfactor : ∀ x,
      Nat.size (factor x) ≤ cost * (E.size x + 1))
    (xs : List α) :
    Nat.size (xs.map factor).prod ≤
      cost * listEncodingTokenCount E xs + 1 := by
  induction xs with
  | nil => simp [listEncodingTokenCount]
  | cons x xs ih =>
      have hmul := natBitEncoding_size_mul_le
        (factor x) (xs.map factor).prod
      simp only [natBitEncoding_size_eq_natSize] at hmul
      simp only [List.map_cons, List.prod_cons,
        listEncodingTokenCount]
      have hx := hfactor x
      nlinarith

/-- Common denominator and numerator sizes of an arbitrary field list
product are linear in the total framed input size. -/
theorem Presentation.variableListProduct_boundSizes {d : ℕ}
    (P : Presentation d) (xs : List P.K) :
    Nat.size
        (commonDenominator (P.coordinateValues 1) *
          (xs.map fun x =>
            commonDenominator (P.coordinateValues x) *
              commonDenominator P.structureValues).prod) +
      Nat.size
        (commonNumeratorBound (P.coordinateValues 1) *
          (xs.map fun x =>
            P.dimension * P.dimension *
              commonNumeratorBound (P.coordinateValues x) *
              commonNumeratorBound P.structureValues).prod) ≤
      (Nat.size (commonDenominator (P.coordinateValues 1)) +
          Nat.size (commonNumeratorBound (P.coordinateValues 1)) +
          2 * P.variableProductFactorCost + 2) *
        listEncodingTokenCount P.bitEncoding xs := by
  let K := P.variableProductFactorCost
  let E := P.bitEncoding
  let fD (x : P.K) :=
    commonDenominator (P.coordinateValues x) *
      commonDenominator P.structureValues
  let fB (x : P.K) :=
    P.dimension * P.dimension *
      commonNumeratorBound (P.coordinateValues x) *
      commonNumeratorBound P.structureValues
  have hfD (x : P.K) :
      Nat.size (fD x) ≤ K * (E.size x + 1) := by
    have h := P.variableProductFactor_size_le x
    dsimp [fD, fB, K, E] at *
    omega
  have hfB (x : P.K) :
      Nat.size (fB x) ≤ K * (E.size x + 1) := by
    have h := P.variableProductFactor_size_le x
    dsimp [fD, fB, K, E] at *
    omega
  have hD := size_map_prod_le E fD K hfD xs
  have hB := size_map_prod_le E fB K hfB xs
  have hmulD := natBitEncoding_size_mul_le
    (commonDenominator (P.coordinateValues 1))
    (xs.map fD).prod
  have hmulB := natBitEncoding_size_mul_le
    (commonNumeratorBound (P.coordinateValues 1))
    (xs.map fB).prod
  simp only [natBitEncoding_size_eq_natSize] at hmulD hmulB
  have hT : 1 ≤ listEncodingTokenCount E xs := by
    induction xs with
    | nil => simp [listEncodingTokenCount]
    | cons x xs ih =>
        simp only [listEncodingTokenCount]
        omega
  dsimp [fD, fB, K, E] at *
  nlinarith

/-- A presentation-specific coefficient for the linear output-size bound
on arbitrary field products. -/
noncomputable def Presentation.variableProductCost {d : ℕ}
    (P : Presentation d) : ℕ :=
  let A :=
    Nat.size (commonDenominator (P.coordinateValues 1)) +
      Nat.size (commonNumeratorBound (P.coordinateValues 1)) +
      2 * P.variableProductFactorCost + 2
  2 * (P.dimension * (3 * (A + 1) + 4) + 1)

theorem Presentation.variableProductCost_pos {d : ℕ}
    (P : Presentation d) :
    0 < P.variableProductCost := by
  unfold Presentation.variableProductCost
  positivity

/-- The canonical binary encoding of a product of arbitrary input field
values has length linear in their total framed input length. -/
theorem Presentation.variableListProduct_size_le {d : ℕ}
    (P : Presentation d) (xs : List P.K) :
    P.bitEncoding.size xs.prod ≤
      P.variableProductCost *
        listEncodingTokenCount P.bitEncoding xs := by
  let A :=
    Nat.size (commonDenominator (P.coordinateValues 1)) +
      Nat.size (commonNumeratorBound (P.coordinateValues 1)) +
      2 * P.variableProductFactorCost + 2
  let T := listEncodingTokenCount P.bitEncoding xs
  let D := commonDenominator (P.coordinateValues 1) *
    (xs.map fun x => commonDenominator (P.coordinateValues x) *
      commonDenominator P.structureValues).prod
  let B := commonNumeratorBound (P.coordinateValues 1) *
    (xs.map fun x => P.dimension * P.dimension *
      commonNumeratorBound (P.coordinateValues x) *
      commonNumeratorBound P.structureValues).prod
  have hbound : Nat.size D + Nat.size B ≤ A * T :=
    P.variableListProduct_boundSizes xs
  have hsize :
      P.bitEncoding.size xs.prod ≤
        2 * (P.dimension *
          (3 * (Nat.size B + Nat.size D + 1) + 4) + 1) :=
    P.fieldSize_le_of_coordinateBound
      (P.coordinateBound_listProd_variable xs)
  have hT : 1 ≤ T := by
    dsimp [T]
    induction xs with
    | nil => simp [listEncodingTokenCount]
    | cons x xs ih =>
        simp only [listEncodingTokenCount]
        omega
  have hlinear :
      3 * (Nat.size B + Nat.size D + 1) + 4 ≤
        (3 * (A + 1) + 4) * T := by
    nlinarith
  have hmul := Nat.mul_le_mul_left P.dimension hlinear
  calc
    P.bitEncoding.size xs.prod ≤
        2 * (P.dimension *
          (3 * (Nat.size B + Nat.size D + 1) + 4) + 1) :=
      hsize
    _ ≤ 2 * (P.dimension * ((3 * (A + 1) + 4) * T) + T) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add hmul hT)
    _ = P.variableProductCost * T := by
      dsimp [Presentation.variableProductCost, A]
      ring

end Undec.Core.Holant.Statement
