module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntGridCounts
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullJoinFoldProgram
public import Mathlib.Tactic

/-!
# Exact sizes of the Hunt grid join packets

The Euler calculation needs counts for the printed south, east, and
diagonal-turn requests, as well as for the cells. All lists here are
the literal source-paid enumerations used by the public writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHuntPortPacket

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem southJoins_length_formula (m : ℕ) :
    (southJoins (m + 2)).length = m * (m + 1) / 2 := by
  simp only [southJoins, List.length_map,
    halfMatrixCells_rowMajor, List.filter_flatMap,
    List.length_flatMap]
  have hrow (row : ℕ) :
      (List.filter (fun cell : ℕ × ℕ =>
          decide (cell.1 + 1 < m + 2))
          (List.map (fun column => (row, column))
            (List.range row))).length =
        if row + 1 < m + 2 then row else 0 := by
    rw [List.filter_map]
    by_cases h : row + 1 < m + 2
    · simp only [Function.comp_def, Prod.fst, h, decide_true,
        List.filter_true, List.length_map, List.length_range,
        ite_eq_left]
    · simp only [Function.comp_def, Prod.fst, h, decide_false,
        List.filter_false, List.length_map, List.length_nil,
        ite_eq_right]
      simp
  simp_rw [hrow]
  have hrange : List.range (m + 2) =
      List.range (m + 1) ++ [m + 1] := by
    simpa [Nat.succ_eq_add_one, Nat.add_assoc] using
      (List.range_succ (n := m + 1))
  rw [hrange, List.map_append, List.sum_append]
  have hprefix :
      (List.range (m + 1)).map
          (fun row => if row + 1 < m + 2 then row else 0) =
        List.range (m + 1) := by
    calc
      _ = (List.range (m + 1)).map id := by
        apply List.map_congr_left
        intro row hmem
        have hlt := List.mem_range.mp hmem
        simp [show row + 1 < m + 2 by omega]
      _ = List.range (m + 1) := List.map_id _
  rw [hprefix]
  simp only [List.map_singleton, List.sum_singleton,
    lt_irrefl, ↓reduceIte, Nat.add_zero]
  have hsum := List.sum_toFinset (fun row : ℕ => row)
    (List.nodup_range (n := m + 1))
  have hsum' : (List.range (m + 1)).sum =
      ∑ row ∈ Finset.range (m + 1), row := by
    simpa [List.toFinset_range] using hsum.symm
  rw [hsum', Finset.sum_range_id]
  simp only [Nat.add_sub_cancel_right]
  rw [Nat.mul_comm]

/-- East joins occupy exactly the strict gaps of each row. -/
theorem eastJoins_length_formula (m : ℕ) :
    (eastJoins (m + 2)).length = m * (m + 1) / 2 := by
  rw [eastJoins_rowMajorEnumeration]
  simp only [List.length_flatMap, List.length_map,
    List.length_range]
  have hrange : m + 2 = (m + 1) + 1 := by omega
  rw [hrange, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.sum_cons,
    Nat.zero_sub, zero_add, Function.comp_def,
    Nat.succ_sub_one]
  have hsum := List.sum_toFinset (fun row : ℕ => row)
    (List.nodup_range (n := m + 1))
  have hsum' : (List.range (m + 1)).sum =
      ∑ row ∈ Finset.range (m + 1), row := by
    simpa [List.toFinset_range] using hsum.symm
  rw [show (List.range (m + 1)).map (fun x => x) =
    List.range (m + 1) from List.map_id _]
  rw [hsum', Finset.sum_range_id]
  simp only [Nat.add_sub_cancel_right]
  rw [Nat.mul_comm]

/-- Among the columns of a positive row, exactly the last column
feeds the diagonal turn. -/
private theorem diagonalColumnFilter (row : ℕ) :
    (List.range (row + 1)).filter
      (fun column => decide (column + 1 = row + 1)) = [row] := by
  rw [List.range_succ, List.filter_append]
  have hnone :
      (List.range row).filter
        (fun column => decide (column + 1 = row + 1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro column hlt
    have hcol : column < row := List.mem_range.mp hlt
    simp only [decide_eq_true_eq]
    omega
  simp [hnone]
  omega

private theorem diagonalRowCount (n row : ℕ) :
    ((List.range row).map (fun column => (row, column)) |>.filter
      (fun cell => decide (cell.2 + 1 = cell.1 ∧ cell.1 + 1 < n))).length =
        if 0 < row ∧ row + 1 < n then 1 else 0 := by
  cases row with
  | zero => simp
  | succ row =>
      by_cases hbound : row + 2 < n
      · simp only [List.filter_map, Function.comp_def, hbound,
          and_true, List.length_map]
        rw [diagonalColumnFilter]
        simp [hbound]
      · simp [List.filter_map, Function.comp_def, hbound]

/-- Exactly one turn is printed for each nonzero interior row. -/
theorem diagonalTurns_length_formula (m : ℕ) :
    (diagonalTurns (m + 2)).length = m := by
  simp only [diagonalTurns, List.length_map, halfMatrixCells_rowMajor,
    List.filter_flatMap, List.length_flatMap]
  simp_rw [diagonalRowCount]
  have hcut :
      ((List.range (m + 2)).map
        (fun row => if 0 < row ∧ row + 1 < m + 2 then 1 else 0)).sum =
      ((List.range (m + 1)).map
        (fun row => if 0 < row then 1 else 0)).sum := by
    have hrange : List.range (m + 2) =
        List.range (m + 1) ++ [m + 1] := by
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using
        (List.range_succ (n := m + 1))
    rw [hrange, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    have hprefix :
        (List.range (m + 1)).map
          (fun row => if 0 < row ∧ row + 1 < m + 2 then 1 else 0) =
        (List.range (m + 1)).map
          (fun row => if 0 < row then 1 else 0) := by
      apply List.map_congr_left
      intro row hmem
      have hlt := List.mem_range.mp hmem
      simp [show row + 1 < m + 2 by omega]
    rw [hprefix]
    simp
  rw [hcut, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.sum_cons]
  simp only [Function.comp_def, Nat.zero_lt_succ, ↓reduceIte,
    List.map_const', List.length_range, List.sum_replicate]
  simp

private theorem triangular_step (n : ℕ) :
    (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  calc
    (n + 1) * n / 2 = ∑ i ∈ Finset.range (n + 1), i := by
      rw [Finset.sum_range_id]
      simp
    _ = (∑ i ∈ Finset.range n, i) + n := by
      rw [Finset.sum_range_succ]
    _ = n * (n - 1) / 2 + n := by
      rw [Finset.sum_range_id]

/-- The source-paid full compact packet has two joins for each
strict row gap and one turn per interior row. -/
theorem fullPacket_length_formula (m : ℕ) :
    (fullPacket (m + 2)).length =
      2 * (m * (m + 1) / 2) + m := by
  simp only [fullPacket, southPacket, eastPacket, turnPacket,
    List.length_append, List.length_map,
    southJoins_length_formula, eastJoins_length_formula,
    diagonalTurns_length_formula]
  omega

/-- Exact Euler arithmetic for the half-matrix Hunt packet. The
geometry theorem only needs to prove at least the indexed face
orbits; these counts force equality. -/
theorem fullPacket_length_plus_two_eq_cells_add_faces (m : ℕ) :
    (fullPacket (m + 2)).length + 2 =
      (halfMatrixCells (m + 2)).length +
        Fintype.card (FaceIndex (m + 2)) := by
  rw [fullPacket_length_formula, halfMatrixCells_length,
    expectedFaceCount_formula]
  have hfirst :
      m * (m + 1) / 2 = m * (m - 1) / 2 + m := by
    simpa only [Nat.mul_comm] using triangular_step m
  have hsecond :
      (m + 2) * (m + 1) / 2 =
        m * (m + 1) / 2 + (m + 1) := by
    simpa only [Nat.add_assoc, Nat.add_sub_cancel_right,
      Nat.mul_comm (m + 1) m] using triangular_step (m + 1)
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub, hsecond]
  omega

end Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
