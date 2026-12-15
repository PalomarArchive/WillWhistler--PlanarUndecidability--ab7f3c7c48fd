module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastRowMajorEnumeration
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortFaceCard

/-!
# Exact sizes of the Hunt half-matrix grid

This begins the arithmetic part of the Euler certificate for the
physical grid. The exact lower-triangular cell count is established
first, directly from the row-major public schedule.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule

open NumberedThreeColouringHalfMatrixSchedule

/-- Row-major cells can be enumerated by the valid columns of each row. -/
theorem halfMatrixCells_rowMajor (n : ℕ) :
    halfMatrixCells n =
      (List.range n).flatMap fun row =>
        (List.range row).map fun column => (row, column) := by
  unfold halfMatrixCells
  simp only [List.filter_flatMap, List.filter_map]
  apply List.flatMap_congr
  intro row hrow
  have hrowLt : row < n := List.mem_range.mp hrow
  simp only [Function.comp_def]
  rw [range_filter_lt]
  rw [min_eq_right (Nat.le_of_lt hrowLt)]

/-- Exact number of strict lower-triangular cells. -/
theorem halfMatrixCells_length (n : ℕ) :
    (halfMatrixCells n).length = n * (n - 1) / 2 := by
  rw [halfMatrixCells_rowMajor]
  simp only [List.length_flatMap, List.length_map, List.length_range]
  have hsum := List.sum_toFinset (fun i : ℕ => i)
    (List.nodup_range (n := n))
  have hsum' : (List.map (fun i : ℕ => i) (List.range n)).sum =
      ∑ i ∈ Finset.range n, i := by
    simpa only [List.toFinset_range] using hsum.symm
  exact hsum'.trans (Finset.sum_range_id n)

end Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
