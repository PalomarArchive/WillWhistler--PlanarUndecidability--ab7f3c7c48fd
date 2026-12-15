module

public import Undec.Core.Holant.Problem.GraphMatrixNormalize
public import Undec.Core.Holant.Statement.CoordinateHeight
public import Undec.Core.Holant.Bridge.ChallengeArithmeticEncoding
public import Mathlib.Tactic

/-!
# Exact output length for a fixed algebraic graph matrix

The public graph word pays for every declared vertex and edge
occurrence. For a fixed matrix in a fixed rational-coordinate number
field, all edge products share one denominator. Summing the
exponentially many assignments then increases numerator bit length
only linearly in the declared vertex count.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.GraphMatrix

open scoped BigOperators Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge

/-- The finite set of entries of one fixed graph matrix. -/
noncomputable def matrixWeights {d q : ℕ} (P : Presentation d)
    (M : Fin q → Fin q → P.K) : Finset P.K :=
  Finset.univ.image (fun pair : Fin q × Fin q => M pair.1 pair.2)

/-- Ordered matrix-entry factors for a checked public graph and one
vertex assignment. -/
def matrixFactorList {d q : ℕ} (P : Presentation d)
    (M : Fin q → Fin q → P.K) (code : Code)
    (assignment : Fin code.val.variableCount → Fin q) : List P.K :=
  (edgesOfCode code).map fun edge =>
    M (assignment edge.1) (assignment edge.2)

@[simp] theorem matrixFactorList_length {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K)
    (code : Code)
    (assignment : Fin code.val.variableCount → Fin q) :
    (matrixFactorList P M code assignment).length =
      code.val.constraints.length := by
  simp [matrixFactorList]

theorem matrixFactorList_mem_weights {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K)
    (code : Code)
    (assignment : Fin code.val.variableCount → Fin q)
    {weight : P.K}
    (hweight : weight ∈ matrixFactorList P M code assignment) :
    weight ∈ matrixWeights P M := by
  obtain ⟨edge, _hedge, rfl⟩ :=
    List.mem_map.mp hweight
  unfold matrixWeights
  exact Finset.mem_image.mpr
    ⟨(assignment edge.1, assignment edge.2),
      Finset.mem_univ _, rfl⟩

/-- The public graph value is a sum of equal-length products from the
fixed finite matrix-entry family. -/
theorem value_eq_sum_matrixFactorList {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K)
    (code : Code) :
    value M code =
      ∑ assignment : Fin code.val.variableCount → Fin q,
        (matrixFactorList P M code assignment).prod := by
  calc
    value M code =
        value M (ofEdges code.val.variableCount
          (edgesOfCode code)) := by rw [ofEdges_edgesOfCode]
    _ = ∑ assignment : Fin code.val.variableCount → Fin q,
          edgeWeight M (edgesOfCode code) assignment :=
      value_ofEdges_eq_list M (edgesOfCode code)
    _ = _ := rfl

/-- Shared coordinate denominator and numerator bound for every
fixed-matrix graph value. -/
theorem coordinateBound_graphValue {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K)
    (code : Code) :
    P.CoordinateBound
      ((commonDenominator (P.heightValues (matrixWeights P M))) ^
        (code.val.constraints.length + 1))
      (q ^ code.val.variableCount *
        (commonNumeratorBound (P.heightValues (matrixWeights P M)) *
          (P.dimension * commonNumeratorBound
            (P.heightValues (matrixWeights P M))) ^
              code.val.constraints.length))
      (value M code) := by
  classical
  let weights := matrixWeights P M
  let values := P.heightValues weights
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let m := code.val.constraints.length
  have hproduct
      (assignment : Fin code.val.variableCount → Fin q) :
      P.CoordinateBound (D ^ (m + 1))
        (B * (P.dimension * B) ^ m)
        (matrixFactorList P M code assignment).prod := by
    have h := P.coordinateBound_listProd weights
      (matrixFactorList P M code assignment)
      (fun x hx => matrixFactorList_mem_weights P M code assignment hx)
    simpa only [matrixFactorList_length] using h
  have hsum := Presentation.CoordinateBound.finset_sum P
    (Finset.univ : Finset (Fin code.val.variableCount → Fin q))
    (fun assignment => (matrixFactorList P M code assignment).prod)
    (D ^ (m + 1)) (B * (P.dimension * B) ^ m)
    (pow_pos (commonDenominator_pos values) _)
    (by intro assignment _; exact hproduct assignment)
  rw [value_eq_sum_matrixFactorList P M code]
  simpa only [Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] using hsum

/-- Fixed base controlling the matrix-entry coordinate constants. -/
noncomputable def matrixHeightBase {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K) : ℕ :=
  let values := P.heightValues (matrixWeights P M)
  let B := commonNumeratorBound values
  max 1 (max (commonDenominator values) (max B (P.dimension * B)))

private theorem matrixHeightBase_denominator_le {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K) :
    commonDenominator (P.heightValues (matrixWeights P M)) ≤
      matrixHeightBase P M := by
  unfold matrixHeightBase
  exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

private theorem matrixHeightBase_numerator_le {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K) :
    commonNumeratorBound (P.heightValues (matrixWeights P M)) ≤
      matrixHeightBase P M := by
  unfold matrixHeightBase
  exact (Nat.le_max_left _ _).trans
    ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

private theorem matrixHeightBase_step_le {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K) :
    P.dimension * commonNumeratorBound
        (P.heightValues (matrixWeights P M)) ≤
      matrixHeightBase P M := by
  unfold matrixHeightBase
  exact (Nat.le_max_right _ _).trans
    ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

/-- Coordinate height grows by a fixed base for each edge and by the
number of vertex assignments. -/
theorem graphValue_coordinate_height_le {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K)
    (code : Code) (i : Fin P.dimension) :
    ratHeight (P.coordinates (value M code) i) ≤
      (q ^ code.val.variableCount + 1) *
        (matrixHeightBase P M) ^ (code.val.constraints.length + 1) := by
  let values := P.heightValues (matrixWeights P M)
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let C := matrixHeightBase P M
  let m := code.val.constraints.length
  have hb := coordinateBound_graphValue P M code
  obtain ⟨numerator, hcoord, hnum⟩ := hb.coordinates i
  have hB : B ≤ C := matrixHeightBase_numerator_le P M
  have hstep : P.dimension * B ≤ C :=
    matrixHeightBase_step_le P M
  have hD : D ≤ C := matrixHeightBase_denominator_le P M
  have hprod : B * (P.dimension * B) ^ m ≤ C ^ (m + 1) := by
    calc
      B * (P.dimension * B) ^ m ≤ C * C ^ m :=
        Nat.mul_le_mul hB (Nat.pow_le_pow_left hstep _)
      _ = C ^ (m + 1) := by rw [pow_succ]; ring
  have hfirst :
      q ^ code.val.variableCount * (B * (P.dimension * B) ^ m) ≤
        (q ^ code.val.variableCount + 1) * C ^ (m + 1) := by
    calc
      _ ≤ q ^ code.val.variableCount * C ^ (m + 1) :=
        Nat.mul_le_mul_left _ hprod
      _ ≤ (q ^ code.val.variableCount + 1) * C ^ (m + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hsecond : D ^ (m + 1) ≤
      (q ^ code.val.variableCount + 1) * C ^ (m + 1) := by
    calc
      D ^ (m + 1) ≤ C ^ (m + 1) := Nat.pow_le_pow_left hD _
      _ ≤ (q ^ code.val.variableCount + 1) * C ^ (m + 1) :=
        le_mul_of_one_le_left' (Nat.succ_le_succ (Nat.zero_le _))
  rw [hcoord]
  exact (ratHeight_divInt_le numerator (D ^ (m + 1))
    hb.denominator_pos).trans
    (max_le (hnum.trans hfirst) hsecond)

/-- The exact statement value word has length linear in declared
vertices and stored edge occurrences, for a fixed presented matrix. -/
theorem encodeValue_graphValue_length_le_counts {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K)
    (code : Code) :
    (encodeValue P (value M code)).length ≤
      2 + P.dimension *
        (5 + 2 * (code.val.variableCount * Nat.size q +
          (code.val.constraints.length + 1) *
            Nat.size (matrixHeightBase P M) + 3)) := by
  let C := matrixHeightBase P M
  let n := code.val.variableCount
  let m := code.val.constraints.length
  let H := (q ^ n + 1) * C ^ (m + 1)
  have hcoordinates : ∀ i : Fin P.dimension,
      ratHeight (P.coordinates (value M code) i) ≤ H :=
    fun i => graphValue_coordinate_height_le P M code i
  have hvalue := P.encodeValue_length_le_of_coordinateHeight
    (value M code) H hcoordinates
  have hmul := natBitEncoding_size_mul_le
    (q ^ n + 1) (C ^ (m + 1))
  have hsucc := natBitEncoding_size_succ_le (q ^ n)
  simp only [natBitEncoding_size_eq_natSize] at hmul hsucc
  have hpowD := natSize_pow_le q n
  have hpowC := natSize_pow_le C (m + 1)
  have hsize : Nat.size H ≤
      n * Nat.size q + (m + 1) * Nat.size C + 3 := by
    dsimp only [H]
    omega
  have hfactor :
      5 + 2 * Nat.size H ≤
        5 + 2 * (n * Nat.size q +
          (m + 1) * Nat.size C + 3) := by omega
  change (encodeValue P (value M code)).length ≤
    2 + P.dimension *
      (5 + 2 * (n * Nat.size q +
        (m + 1) * Nat.size C + 3))
  exact hvalue.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left P.dimension hfactor) 2)

/-- Public graph-code word length pays for both declared vertices
and every edge occurrence. -/
theorem encodeValue_graphValue_length_le_input_size {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K)
    (code : Code) :
    (encodeValue P (value M code)).length ≤
      2 + P.dimension *
        (5 + 2 * (bitEncoding.size code *
          (Nat.size q + Nat.size (matrixHeightBase P M)) +
          Nat.size (matrixHeightBase P M) + 3)) := by
  let C := matrixHeightBase P M
  let L := bitEncoding.size code
  have hbound := encodeValue_graphValue_length_le_counts P M code
  have hv := vertexCount_le_bitEncoding_size code
  have he := edgeCount_le_bitEncoding_size code
  have hvMul := Nat.mul_le_mul_right (Nat.size q) hv
  have heMul := Nat.mul_le_mul_right (Nat.size C)
    (Nat.add_le_add_right he 1)
  have hinside :
      code.val.variableCount * Nat.size q +
          (code.val.constraints.length + 1) * Nat.size C + 3 ≤
        L * (Nat.size q + Nat.size C) + Nat.size C + 3 := by
    calc
      _ ≤ L * Nat.size q + (L + 1) * Nat.size C + 3 := by
        change code.val.variableCount * Nat.size q ≤
          L * Nat.size q at hvMul
        change (code.val.constraints.length + 1) * Nat.size C ≤
          (L + 1) * Nat.size C at heMul
        omega
      _ = L * (Nat.size q + Nat.size C) + Nat.size C + 3 := by
        ring
  have hfactor := Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 hinside) 5
  exact hbound.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left P.dimension hfactor) 2)

/-- Affine graph-matrix answer bound used by finite-query response
transcripts. Both coefficients are fixed with the matrix and its exact
number-field presentation. -/
noncomputable def graphAnswerLengthConstant {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K) : ℕ :=
  2 + P.dimension *
    (11 + 2 * Nat.size (matrixHeightBase P M))

noncomputable def graphAnswerLengthSlope {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K) : ℕ :=
  2 * P.dimension *
    (Nat.size q + Nat.size (matrixHeightBase P M))

theorem graphAnswerLength_le_affine {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K)
    (code : Code) :
    (encodeValue P (value M code)).length ≤
      graphAnswerLengthConstant P M +
        graphAnswerLengthSlope P M * bitEncoding.size code := by
  have h := encodeValue_graphValue_length_le_input_size P M code
  calc
    _ ≤ 2 + P.dimension *
        (5 + 2 * (bitEncoding.size code *
          (Nat.size q + Nat.size (matrixHeightBase P M)) +
          Nat.size (matrixHeightBase P M) + 3)) := h
    _ = graphAnswerLengthConstant P M +
        graphAnswerLengthSlope P M * bitEncoding.size code := by
      unfold graphAnswerLengthConstant graphAnswerLengthSlope
      ring

/-- The rational-coordinate bit encoding used by the structured
reduction has an explicit affine graph-answer bound. -/
theorem graphAnswerBitLength_le_affine {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K)
    (code : Code) :
    P.bitEncoding.size (value M code) ≤
      4 * graphAnswerLengthConstant P M +
        4 * graphAnswerLengthSlope P M * bitEncoding.size code := by
  have hbridge :=
    coordinateRatBitEncoding_size_le_four_encodeValue_length
      P (value M code)
  rw [coordinateRatBitEncoding_eq_bitEncoding] at hbridge
  have hanswer := graphAnswerLength_le_affine P M code
  have hscaled := Nat.mul_le_mul_left 4 hanswer
  calc
    P.bitEncoding.size (value M code) ≤
        4 * (encodeValue P (value M code)).length := hbridge
    _ ≤ 4 * (graphAnswerLengthConstant P M +
          graphAnswerLengthSlope P M * bitEncoding.size code) :=
      hscaled
    _ = _ := by ring

/-- Fixed factor bounding the complete framed answer list by the
framed public graph-query list. -/
noncomputable def graphResponseFactor {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K) : ℕ :=
  4 * (graphAnswerLengthConstant P M +
    graphAnswerLengthSlope P M) + 1

theorem graphResponseList_size_le {d q : ℕ}
    (P : Presentation d) (M : Fin q → Fin q → P.K)
    (queries : List Code) :
    (listBitEncoding P.bitEncoding).size
        (queries.map (value M)) ≤
      graphResponseFactor P M *
        (listBitEncoding bitEncoding).size queries := by
  let C := graphResponseFactor P M
  let A := 4 * graphAnswerLengthConstant P M
  let B := 4 * graphAnswerLengthSlope P M
  have hC : C = A + B + 1 := by
    simp [C, A, B, graphResponseFactor]
    ring
  have htoken (xs : List Code) :
      listEncodingTokenCount P.bitEncoding (xs.map (value M)) ≤
        C * listEncodingTokenCount bitEncoding xs := by
    induction xs with
    | nil => simp [listEncodingTokenCount, hC]
    | cons query rest ih =>
        simp only [List.map_cons, listEncodingTokenCount]
        have hanswer := graphAnswerBitLength_le_affine P M query
        have hsingle :
            1 + P.bitEncoding.size (value M query) ≤
              C * (1 + bitEncoding.size query) := by
          have hA : 1 + A ≤ C := by omega
          have hB : B ≤ C := by omega
          have hmul := Nat.mul_le_mul_right
            (bitEncoding.size query) hB
          change P.bitEncoding.size (value M query) ≤
            A + B * bitEncoding.size query at hanswer
          nlinarith
        nlinarith
  simp only [listBitEncoding_size]
  have h := Nat.mul_le_mul_left 2 (htoken queries)
  nlinarith

end Undec.Core.Holant.Problem.GraphMatrix
