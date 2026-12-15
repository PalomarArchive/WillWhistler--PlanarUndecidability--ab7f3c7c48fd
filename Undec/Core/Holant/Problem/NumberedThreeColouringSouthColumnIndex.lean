module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthLabeledPacket

/-!
# Unique physical block index of a lower-triangular cell

The public half-matrix schedule contains each valid `(row,column)`
exactly once, independently of its edge mark. This index identifies
the 740-dart guarded crossing used by the south and east packets.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open NumberedThreeColouringHalfMatrixSchedule

theorem graphRequests_coordinates
    (graph : NumberedThreeColouringGraph) :
    (graphHalfMatrixScheduleProgram.run graph).map Prod.fst =
      halfMatrixCells graph.vertexCount := by
  simp [graphHalfMatrixScheduleProgram_run, halfMatrixSchedule,
    List.map_map, Function.comp_def]

theorem graphRequests_coordinates_nodup
    (graph : NumberedThreeColouringGraph) :
    ((graphHalfMatrixScheduleProgram.run graph).map Prod.fst).Nodup := by
  rw [graphRequests_coordinates]
  exact halfMatrixCells_nodup graph.vertexCount

noncomputable def crossingIndex
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row < graph.vertexCount) :
    Fin (graphHalfMatrixScheduleProgram.run graph).length := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  have hmem : (row, column) ∈ requests.map Prod.fst := by
    rw [graphRequests_coordinates]
    exact (halfMatrixCells_mem_iff ..).mpr hvalid
  have hlt : (requests.map Prod.fst).idxOf (row, column) <
      (requests.map Prod.fst).length :=
    List.idxOf_lt_length_iff.mpr hmem
  exact ⟨(requests.map Prod.fst).idxOf (row, column), by
    simpa only [List.length_map] using hlt⟩

theorem crossingIndex_coordinate
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row < graph.vertexCount) :
    (graphHalfMatrixScheduleProgram.run graph)[(crossingIndex graph row column hvalid).val].1 =
        (row, column) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  have hmem : (row, column) ∈ requests.map Prod.fst := by
    rw [graphRequests_coordinates]
    exact (halfMatrixCells_mem_iff ..).mpr hvalid
  have hlt : (requests.map Prod.fst).idxOf (row, column) <
      (requests.map Prod.fst).length :=
    List.idxOf_lt_length_iff.mpr hmem
  have hget := List.getElem_idxOf hlt
  change (requests.map Prod.fst)[(requests.map Prod.fst).idxOf (row, column)] =
    (row, column) at hget
  simpa only [crossingIndex, List.getElem_map] using hget

/-- Any block index with the stated cell coordinate equals the
canonical index, regardless of the Boolean edge mark. -/
theorem crossingIndex_unique
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row < graph.vertexCount)
    (index : Fin (graphHalfMatrixScheduleProgram.run graph).length)
    (hcoord : (graphHalfMatrixScheduleProgram.run graph)[index.val].1 = (row, column)) :
    index = crossingIndex graph row column hvalid := by
  apply Fin.ext
  have hnodup := graphRequests_coordinates_nodup graph
  have hi : index.val < ((graphHalfMatrixScheduleProgram.run graph).map Prod.fst).length := by
    simpa only [List.length_map] using index.isLt
  have hj : (crossingIndex graph row column hvalid).val <
      ((graphHalfMatrixScheduleProgram.run graph).map Prod.fst).length := by
    simpa only [List.length_map] using (crossingIndex graph row column hvalid).isLt
  apply (List.Nodup.getElem_inj_iff (hi := hi) (hj := hj) hnodup).mp
  rw [List.getElem_map, List.getElem_map]
  exact hcoord.trans (crossingIndex_coordinate graph row column hvalid).symm

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
