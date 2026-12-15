module

public import Undec.Core.Holant.Statement.LinearFactorRowHeight
public import Undec.Core.Holant.Statement.CoordinateVariableProductSize
public import Mathlib.Tactic

/-!
# Encoded-size bounds for arbitrary coefficient-row folds

The generic fold host starts from any framed field row. The row's rational
coordinates supply one common denominator whose binary length is at most
quadratic in the initial row size. Each processed node then adds only a
linear amount to the denominator and numerator bit lengths.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity.Structured

/-- At most one rational coordinate occurs for each row position and
fixed presentation coordinate. -/
theorem Presentation.rowCoordinateValues_card_le {d : ℕ}
    (P : Presentation d) (row : List P.K) :
    (P.rowCoordinateValues row).card ≤
      row.length * P.dimension := by
  classical
  unfold Presentation.rowCoordinateValues
  simpa only [Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] using
    (Finset.card_image_le
      (s := (Finset.univ : Finset
        (Fin row.length × Fin P.dimension)))
      (f := fun pair =>
        P.coordinates (row.get pair.1) pair.2))

/-- Every rational coordinate appearing in the initial row has binary
height at most the complete framed row token count. -/
theorem Presentation.rowCoordinate_heightSize_le {d : ℕ}
    (P : Presentation d) (row : List P.K)
    {q : ℚ} (hq : q ∈ P.rowCoordinateValues row) :
    Nat.size (ratHeight q) ≤
      listEncodingTokenCount P.bitEncoding row := by
  classical
  obtain ⟨pair, _, rfl⟩ := Finset.mem_image.mp hq
  have hmem : row.get pair.1 ∈ row := List.get_mem row pair.1
  exact (heightSize_le_rationalSize _).trans
    ((P.coordinate_size_le_fieldSize _ pair.2).trans
      (Nat.le_of_lt
        (elementSize_add_one_le_listEncodingTokenCount
          P.bitEncoding hmem)))

/-- The initial common denominator has quadratic binary size in the
framed row. -/
theorem Presentation.rowCoordinateDenominator_size_le {d : ℕ}
    (P : Presentation d) (row : List P.K) :
    Nat.size (commonDenominator (P.rowCoordinateValues row)) ≤
      1 + P.dimension *
        (listEncodingTokenCount P.bitEncoding row) ^ 2 := by
  let S := listEncodingTokenCount P.bitEncoding row
  let values := P.rowCoordinateValues row
  have hsize (q : ℚ) (hq : q ∈ values) :
      Nat.size q.den ≤ S :=
    (Nat.size_le_size (den_le_ratHeight q)).trans
      (P.rowCoordinate_heightSize_le row hq)
  have hsum : (∑ q ∈ values, Nat.size q.den) ≤
      values.card * S := by
    calc
      _ ≤ ∑ _q ∈ values, S := by
        apply Finset.sum_le_sum
        intro q hq
        exact hsize q hq
      _ = _ := by simp
  have hcard := P.rowCoordinateValues_card_le row
  have hlength : row.length ≤ S :=
    length_le_listEncodingTokenCount P.bitEncoding row
  have hmul := Nat.mul_le_mul_right S hcard
  have hlengthScaled :=
    Nat.mul_le_mul_right (P.dimension * S) hlength
  have hsizeD := size_commonDenominator_le values
  dsimp [S, values] at *
  nlinarith

/-- The initial common numerator bound has the same quadratic bit
growth as the denominator. -/
theorem Presentation.rowCoordinateNumeratorBound_size_le {d : ℕ}
    (P : Presentation d) (row : List P.K) :
    Nat.size (commonNumeratorBound (P.rowCoordinateValues row)) ≤
      3 + P.dimension *
        (listEncodingTokenCount P.bitEncoding row) ^ 2 +
        listEncodingTokenCount P.bitEncoding row := by
  let S := listEncodingTokenCount P.bitEncoding row
  let values := P.rowCoordinateValues row
  have hsize := size_commonNumeratorBound_le values S
    (fun q hq => P.rowCoordinate_heightSize_le row hq)
  have hcard := P.rowCoordinateValues_card_le row
  have hlength : row.length ≤ S :=
    length_le_listEncodingTokenCount P.bitEncoding row
  have hmul := Nat.mul_le_mul_right S hcard
  have hlengthScaled :=
    Nat.mul_le_mul_right (P.dimension * S) hlength
  dsimp [S, values] at *
  nlinarith

/-- The sum of denominator and numerator bit lengths for any folded
coefficient row is controlled by the initial row and consumed node sizes. -/
theorem Presentation.linearFactorRowFold_boundSizes {d : ℕ}
    (P : Presentation d) (row nodes : List P.K) :
    let S := listEncodingTokenCount P.bitEncoding row
    let T := listEncodingTokenCount P.bitEncoding nodes
    Nat.size
        (commonDenominator (P.rowCoordinateValues row) *
          (nodes.map P.linearFactorDenominator).prod) +
      Nat.size
        (commonNumeratorBound (P.rowCoordinateValues row) *
          (nodes.map P.linearFactorNumerator).prod) ≤
      6 + 2 * P.dimension * S ^ 2 + S +
        2 * (P.variableProductFactorCost + 1) * T := by
  let S := listEncodingTokenCount P.bitEncoding row
  let T := listEncodingTokenCount P.bitEncoding nodes
  let K := P.variableProductFactorCost + 1
  have hD := size_map_prod_le P.bitEncoding
    P.linearFactorDenominator K
    (fun x => (P.linearFactor_sizes_le x).1) nodes
  have hB := size_map_prod_le P.bitEncoding
    P.linearFactorNumerator K
    (fun x => (P.linearFactor_sizes_le x).2) nodes
  have hmulD := natBitEncoding_size_mul_le
    (commonDenominator (P.rowCoordinateValues row))
    (nodes.map P.linearFactorDenominator).prod
  have hmulB := natBitEncoding_size_mul_le
    (commonNumeratorBound (P.rowCoordinateValues row))
    (nodes.map P.linearFactorNumerator).prod
  simp only [natBitEncoding_size_eq_natSize] at hmulD hmulB
  have hinitD := P.rowCoordinateDenominator_size_le row
  have hinitB := P.rowCoordinateNumeratorBound_size_le row
  dsimp [S, T, K] at *
  nlinarith

/-- Every node adds exactly one coefficient to the folded row. -/
theorem linearFactorCoefficientFold_length
    {K : Type*} [Ring K]
    (nodes row : List K) :
    (nodes.foldl
      (fun state node => linearFactorCoefficientStep node state)
      row).length = row.length + nodes.length := by
  induction nodes generalizing row with
  | nil => simp
  | cons node nodes ih =>
      rw [List.foldl_cons, ih,
        linearFactorCoefficientStep_length,
        List.length_cons]
      omega

/-- Fixed coefficient for a cubic framed-size bound on arbitrary
coefficient-row folds. -/
noncomputable def Presentation.linearFactorRowFoldCost {d : ℕ}
    (P : Presentation d) : ℕ :=
  let A := 7 + 2 * P.dimension +
    2 * (P.variableProductFactorCost + 1)
  let C := 2 * (P.dimension * (3 * (A + 1) + 4) + 1)
  2 * (C + 2)

theorem Presentation.linearFactorRowFoldCost_pos {d : ℕ}
    (P : Presentation d) :
    0 < P.linearFactorRowFoldCost := by
  unfold Presentation.linearFactorRowFoldCost
  positivity

/-- Any initial coefficient row, followed by any input list of linear
factors, has a cubic encoded-size bound in the two framed inputs. -/
theorem Presentation.linearFactorRowFold_size_le {d : ℕ}
    (P : Presentation d) (row nodes : List P.K) :
    let M := listEncodingTokenCount P.bitEncoding row +
      listEncodingTokenCount P.bitEncoding nodes + 1
    (listBitEncoding P.bitEncoding).size
        (nodes.foldl
          (fun state node => linearFactorCoefficientStep node state)
          row) ≤
      P.linearFactorRowFoldCost * M ^ 3 := by
  let S := listEncodingTokenCount P.bitEncoding row
  let T := listEncodingTokenCount P.bitEncoding nodes
  let M := S + T + 1
  let A := 7 + 2 * P.dimension +
    2 * (P.variableProductFactorCost + 1)
  let C := 2 * (P.dimension * (3 * (A + 1) + 4) + 1)
  let D := commonDenominator (P.rowCoordinateValues row) *
    (nodes.map P.linearFactorDenominator).prod
  let B := commonNumeratorBound (P.rowCoordinateValues row) *
    (nodes.map P.linearFactorNumerator).prod
  let result := nodes.foldl
    (fun state node => linearFactorCoefficientStep node state) row
  have hraw : Nat.size D + Nat.size B ≤
      6 + 2 * P.dimension * S ^ 2 + S +
        2 * (P.variableProductFactorCost + 1) * T :=
    P.linearFactorRowFold_boundSizes row nodes
  have hS : S ≤ M := by dsimp [M]; omega
  have hT : T ≤ M := by dsimp [M]; omega
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hS2 : S ^ 2 ≤ M ^ 2 :=
    Nat.pow_le_pow_left hS 2
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM2one : 1 ≤ M ^ 2 := by nlinarith
  have hscaledS2 := Nat.mul_le_mul_left
    (2 * P.dimension) hS2
  have hscaledS := Nat.mul_le_mul_left 1
    (hS.trans hM2)
  have hscaledT := Nat.mul_le_mul_left
    (2 * (P.variableProductFactorCost + 1))
    (hT.trans hM2)
  have hAB : Nat.size B + Nat.size D ≤ A * M ^ 2 := by
    dsimp [A]
    nlinarith
  have hentry (value : P.K) (hv : value ∈ result) :
      P.bitEncoding.size value ≤ C * M ^ 2 := by
    have hbound : P.CoordinateBound D B value := by
      apply P.coordinateBound_linearFactorRowFold
        nodes row (commonDenominator_pos _)
        (P.coordinateBound_rowEntries row)
      exact hv
    have hsize := P.fieldSize_le_of_coordinateBound hbound
    have hlinear :
        3 * (Nat.size B + Nat.size D + 1) + 4 ≤
          (3 * (A + 1) + 4) * M ^ 2 := by
      nlinarith
    have hmul := Nat.mul_le_mul_left P.dimension hlinear
    calc
      P.bitEncoding.size value ≤
          2 * (P.dimension *
            (3 * (Nat.size B + Nat.size D + 1) + 4) + 1) :=
        hsize
      _ ≤ 2 * (P.dimension *
            ((3 * (A + 1) + 4) * M ^ 2) + M ^ 2) :=
        Nat.mul_le_mul_left 2
          (Nat.add_le_add hmul hM2one)
      _ = C * M ^ 2 := by dsimp [C]; ring
  have hrow := listBitEncoding_size_le P.bitEncoding
    result (C * M ^ 2) hentry
  have hlen : result.length ≤ M := by
    rw [linearFactorCoefficientFold_length]
    have hr : row.length ≤ S :=
      length_le_listEncodingTokenCount P.bitEncoding row
    have hn : nodes.length ≤ T :=
      length_le_listEncodingTokenCount P.bitEncoding nodes
    dsimp [M]
    omega
  have hlenMul := Nat.mul_le_mul_right (C * M ^ 2 + 1) hlen
  have hM3 : M + 1 ≤ 2 * M ^ 3 := by
    nlinarith [sq_nonneg (M : ℤ)]
  have hcost : P.linearFactorRowFoldCost = 2 * (C + 2) :=
    rfl
  rw [hcost]
  change (listBitEncoding P.bitEncoding).size result ≤
    2 * (C + 2) * M ^ 3
  nlinarith

end Undec.Core.Holant.Statement
