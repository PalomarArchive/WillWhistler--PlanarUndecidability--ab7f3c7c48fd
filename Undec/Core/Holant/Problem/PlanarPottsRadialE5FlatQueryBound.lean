module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5WidthQuerySchedule
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5WordBound
public import Mathlib.Tactic

/-!
# Public size of the flat E5 chromatic query transcript

The red-subdivided map word at every source-paid width has one uniform
polynomial bound. The existing series-query bound is applied to each
such map, and the nested rows are flattened in the same order as the
oracle's public query list.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

set_option maxHeartbeats 1000000

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.Potts

local notation:max "radialE5MapWordBound" sourceWordLength:arg =>
  1250 * (3 * (sourceWordLength + 1)) ^ 12 + 4

local notation:max "radialE5SeriesRowWordBound" sourceWordLength:arg =>
  (fun W : ℕ => 2 + (3 * W + 1) * (200 * (W + 1) ^ 4 + 5))
    (radialE5MapWordBound sourceWordLength)

local notation:max "radialE5FlatQueryWordBound" sourceWordLength:arg =>
  2 + (2 * sourceWordLength + 1) * (radialE5SeriesRowWordBound sourceWordLength)

/-- Every selected radial width has a uniform map-word bound in the
original public source word, including the largest width `2N+1`. -/
private theorem radialE5_mapWord_le_public
    (source : PlanarPottsInput) (predecessor : ℕ)
    (hpredecessor : predecessor < 2 * source.val.edgeCount + 1) :
    (encodePlanarPottsInput
      (radialSourceE5Input source (predecessor + 1)
        (Nat.succ_pos _))).length ≤
      radialE5MapWordBound (encodePlanarPottsInput source).length := by
  let L := (encodePlanarPottsInput source).length
  let N := source.val.edgeCount
  have hdart := dartCount_le_encodePlanarPottsInput_length source
  have hN : N ≤ L := by
    rw [Undec.Core.Holant.Problem.MapCode.dartCount_eq_two_mul_edgeCount
      source.val source.property.1] at hdart
    dsimp [N, L]
    omega
  have hwidth : N + (predecessor + 1) + 1 ≤
      3 * (L + 1) := by
    dsimp [N, L] at *
    omega
  have hword := radialSourceE5Word_length_le_edges_width
    source (predecessor + 1) (Nat.succ_pos _)
  rw [radialSourceE5WordProgram_correct] at hword
  change (encodePlanarPottsInput
      (radialSourceE5Input source (predecessor + 1)
        (Nat.succ_pos _))).length ≤
      1250 * (N + (predecessor + 1) + 1) ^ 12 + 4 at hword
  exact hword.trans (by gcongr)

/-- The complete series-query row at a scheduled width has one
source-word bound, even though its sample count depends on the larger
red-subdivided output map. -/
private theorem radialE5_seriesRowWord_le_public
    (source : PlanarPottsInput) (predecessor : ℕ)
    (hpredecessor : predecessor < 2 * source.val.edgeCount + 1) :
    (encodeList encodePlanarPottsInput
      (seriesSampleQueryListProgram.run
        (radialSourceE5Input source (predecessor + 1)
          (Nat.succ_pos _)))).length ≤
      radialE5SeriesRowWordBound
        (encodePlanarPottsInput source).length := by
  let output := radialSourceE5Input source (predecessor + 1)
    (Nat.succ_pos _)
  have hrow := seriesSampleQueryList_publicWord_length_le output
  have hmap := radialE5_mapWord_le_public source predecessor
    hpredecessor
  change (encodePlanarPottsInput output).length ≤
    radialE5MapWordBound
      (encodePlanarPottsInput source).length at hmap
  have hfirst :
      3 * (encodePlanarPottsInput output).length + 1 ≤
        3 * radialE5MapWordBound
          (encodePlanarPottsInput source).length + 1 := by omega
  have hsecond :
      200 * ((encodePlanarPottsInput output).length + 1) ^ 4 + 5 ≤
        200 * (radialE5MapWordBound
          (encodePlanarPottsInput source).length + 1) ^ 4 + 5 := by
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left 200
        (Nat.pow_le_pow_left
          (Nat.add_le_add_right hmap 1) 4)) 5
  exact hrow.trans (Nat.add_le_add_left
    (Nat.mul_le_mul hfirst hsecond) 2)

private theorem encodeList_flatten_length_le_sum
    {α : Type} (encode : α → List Alphabet)
    (rows : List (List α)) :
    (encodeList encode rows.flatten).length ≤
      2 + (rows.map fun row =>
        (encodeList encode row).length).sum := by
  induction rows with
  | nil => simp [encodeList_length]
  | cons row rest ih =>
      have happend :
          (encodeList encode (row ++ rest.flatten)).length ≤
            (encodeList encode row).length +
              (encodeList encode rest.flatten).length := by
        simp only [encodeList_length, List.map_append, List.sum_append]
        omega
      simp only [List.flatten_cons, List.map_cons, List.sum_cons]
      omega

/-- The official flat list of all E5 chromatic series queries has an
explicit source-paid bound. The list order is width-major, then
series-sample order. -/
theorem radialE5FlatChromaticQuery_publicWord_length_le
    (source : PlanarPottsInput) :
    (encodeList encodePlanarPottsInput
      (radialE5ChromaticWidthQueryScheduleProgram.run source).flatten).length ≤
      radialE5FlatQueryWordBound
        (encodePlanarPottsInput source).length := by
  let L := (encodePlanarPottsInput source).length
  let N := source.val.edgeCount
  let rows := radialE5ChromaticWidthQueryScheduleProgram.run source
  let B := radialE5SeriesRowWordBound L
  have hentry : ∀ row ∈ rows,
      (encodeList encodePlanarPottsInput row).length ≤ B := by
    intro row hrow
    change row ∈ radialE5ChromaticWidthQueryScheduleProgram.run source at hrow
    rw [radialE5ChromaticWidthQueryScheduleProgram_run] at hrow
    obtain ⟨predecessor, hpredecessor, rfl⟩ := List.mem_map.mp hrow
    exact radialE5_seriesRowWord_le_public source predecessor
      (List.mem_range.mp hpredecessor)
  have hsum := List.sum_le_length_nsmul
    (rows.map fun row =>
      (encodeList encodePlanarPottsInput row).length) B (by
      intro value hvalue
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hvalue
      exact hentry row hrow)
  have hsum' :
      (rows.map fun row =>
        (encodeList encodePlanarPottsInput row).length).sum ≤
        rows.length * B := by
    simpa [List.length_map, nsmul_eq_mul, Nat.mul_comm] using hsum
  have hrows : rows.length = 2 * N + 1 :=
    radialE5ChromaticWidthQueryScheduleProgram_length source
  have hN : N ≤ L := by
    have hdart := dartCount_le_encodePlanarPottsInput_length source
    rw [Undec.Core.Holant.Problem.MapCode.dartCount_eq_two_mul_edgeCount
      source.val source.property.1] at hdart
    dsimp [N, L]
    omega
  have hcount : rows.length ≤ 2 * L + 1 := by omega
  have hflat := encodeList_flatten_length_le_sum
    encodePlanarPottsInput rows
  change (encodeList encodePlanarPottsInput rows.flatten).length ≤
      radialE5FlatQueryWordBound L
  change (encodeList encodePlanarPottsInput rows.flatten).length ≤
    2 + (2 * L + 1) * B
  have hmul := Nat.mul_le_mul_right B hcount
  exact hflat.trans ((Nat.add_le_add_left hsum' 2).trans
    (Nat.add_le_add_left hmul 2))

/-- A natural-coefficient polynomial bounds the official flat query
list for the encoded finite-query interface. -/
theorem radialE5FlatChromaticQuery_publicPolynomialBound :
    ∃ bound : Polynomial ℕ,
      ∀ source : PlanarPottsInput,
        (encodeList encodePlanarPottsInput
          (radialE5ChromaticWidthQueryScheduleProgram.run source).flatten).length ≤
          bound.eval (encodePlanarPottsInput source).length := by
  let L : Polynomial ℕ := Polynomial.X
  let W : Polynomial ℕ :=
    Polynomial.C 1250 *
      (Polynomial.C 3 * (L + Polynomial.C 1)) ^ 12 +
      Polynomial.C 4
  let B : Polynomial ℕ :=
    Polynomial.C 2 +
      (Polynomial.C 3 * W + Polynomial.C 1) *
        (Polynomial.C 200 * (W + Polynomial.C 1) ^ 4 +
          Polynomial.C 5)
  refine ⟨Polynomial.C 2 +
    (Polynomial.C 2 * L + Polynomial.C 1) * B, ?_⟩
  intro source
  have h := radialE5FlatChromaticQuery_publicWord_length_le source
  simpa [L, W, B, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X] using h

end Undec.Core.Holant.Problem
