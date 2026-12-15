module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullJoinFoldProgram
public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthColumnIndex
public import Mathlib.Tactic

/-!
# A nonempty Hunt grid has a nonempty joined dart carrier

The lower-triangular schedule contains cell `(1,0)` at every width
greater than one. Each such cell carries at least 64 darts, and
corner joins keep the original dart carrier exactly.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinFoldProgram

theorem graphHuntCells_nonempty
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount) :
    (graphHalfMatrixScheduleProgram.run graph).length > 0 := by
  have hcell : (1, 0) ∈ halfMatrixCells graph.vertexCount :=
    (halfMatrixCells_mem_iff graph.vertexCount 1 0).mpr
      ⟨by omega, by omega⟩
  have hkey : (1, 0) ∈
      (graphHalfMatrixScheduleProgram.run graph).map Prod.fst := by
    rw [graphRequests_coordinates]
    exact hcell
  obtain ⟨entry, hentry, _⟩ := List.mem_map.mp hkey
  exact List.length_pos_of_mem hentry

theorem graphHuntSignalJoinedMap_nonempty
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount) :
    0 < (graphHuntSignalJoinedMap graph).val.dartCount := by
  have hcount := (graphHuntSignalJoinedMap graph).property
  rw [hcount, huntCellForestCode_dartCount,
    huntCellPrintedDarts_formula]
  have hlength := graphHuntCells_nonempty graph hwidth
  omega

theorem graphHuntFullJoinedMap_nonempty
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount) :
    0 < (graphHuntFullJoinedMap graph).val.dartCount := by
  have hcount := (graphHuntFullJoinedMap graph).property
  rw [hcount, huntCellForestCode_dartCount,
    huntCellPrintedDarts_formula]
  have hlength := graphHuntCells_nonempty graph hwidth
  omega

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
