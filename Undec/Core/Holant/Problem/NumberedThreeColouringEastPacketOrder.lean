module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthJoinOrder

/-!
# The first east request across each column gap

East requests inherit row-major order. The earliest edge from column
`j` to `j+1` occurs in row `j+2`; every preceding east request uses a
strictly smaller source column.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule

open NumberedThreeColouringHalfMatrixSchedule

theorem eastJoins_pairwise_rowMajorBefore (n : ℕ) :
    (eastJoins n).Pairwise
      (fun first second => rowMajorBefore first.1 second.1) := by
  unfold eastJoins
  exact List.Pairwise.map (fun cell => (cell, east cell))
    (fun _ _ h => h)
    ((halfMatrixCells_pairwise_rowMajorBefore n).filter _)

theorem eastJoins_earlier_rowMajorBefore
    (n : ℕ) (first second : Fin (eastJoins n).length)
    (hbefore : first < second) :
    rowMajorBefore (eastJoins n)[first.val].1
      (eastJoins n)[second.val].1 := by
  exact (List.pairwise_iff_getElem.mp
    (eastJoins_pairwise_rowMajorBefore n))
      first.val second.val first.isLt second.isLt hbefore

theorem eastJoins_first_valid
    (n : ℕ) (index : Fin (eastJoins n).length) :
    let pair := (eastJoins n)[index.val]
    pair.1.2 + 1 < pair.1.1 := by
  let pair := (eastJoins n)[index.val]
  obtain ⟨cell, hcell, hpair⟩ :=
    List.mem_map.mp (show pair ∈ eastJoins n from List.getElem_mem _)
  obtain ⟨_, hvalid⟩ := List.mem_filter.mp hcell
  have hfirst : pair.1 = cell := congrArg Prod.fst hpair.symm
  change pair.1.2 + 1 < pair.1.1
  rw [hfirst]
  simpa using hvalid

theorem eastJoins_second_eq_east
    (n : ℕ) (pair : (ℕ × ℕ) × (ℕ × ℕ))
    (hpair : pair ∈ eastJoins n) :
    pair.2 = east pair.1 := by
  obtain ⟨cell, _, hcell⟩ :=
    List.mem_map.mp (show pair ∈ eastJoins n from hpair)
  rcases hcell with rfl
  rfl

/-- A request in the first possible row for its column gap has only
smaller-gap east requests before it. -/
theorem eastJoins_earlier_column_lt_of_minimal
    (n : ℕ) (first second : Fin (eastJoins n).length)
    (hbefore : first < second)
    (hminimal : (eastJoins n)[second.val].1.1 =
      (eastJoins n)[second.val].1.2 + 2) :
    (eastJoins n)[first.val].1.2 <
      (eastJoins n)[second.val].1.2 := by
  have horder := eastJoins_earlier_rowMajorBefore n first second hbefore
  have hvalid := eastJoins_first_valid n first
  simp only [rowMajorBefore] at horder
  dsimp only at hvalid
  omega

def eastColumnGapCut (gap : ℕ) (cell : ℕ × ℕ) : Prop :=
  cell.2 ≤ gap

theorem eastColumnGapCut_south
    (gap : ℕ) (cell : ℕ × ℕ) :
    eastColumnGapCut gap cell ↔
      eastColumnGapCut gap (south cell) := by
  simp [eastColumnGapCut, south]

theorem eastColumnGapCut_east_of_lt
    (gap : ℕ) (cell : ℕ × ℕ)
    (hcolumn : cell.2 < gap) :
    eastColumnGapCut gap cell ↔
      eastColumnGapCut gap (east cell) := by
  simp [eastColumnGapCut, east]
  omega

theorem eastColumnGapCut_crosses
    (cell : ℕ × ℕ) :
    eastColumnGapCut cell.2 cell ∧
      ¬ eastColumnGapCut cell.2 (east cell) := by
  simp [eastColumnGapCut, east]

end Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
