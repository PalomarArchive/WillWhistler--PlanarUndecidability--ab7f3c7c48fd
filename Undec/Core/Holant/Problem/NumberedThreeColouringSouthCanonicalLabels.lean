module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthColumnIndex

/-!
# Canonical labels of physical south joins

Every valid vertical adjacency occurs in the literal south packet.
Its two compact boundary labels belong to the unique crossing blocks
for the two stated lower-triangular cells.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram

theorem boundarySignalReturn_on_side
    (count : ℕ) (block : Fin count) (side : Fin 4) :
    boundarySignalReturn count
      (block, crossingSignalPosition side) =
        (block, crossingSignalPosition (side + 1)) := by
  change (block, signalCycle (crossingSignalPosition side)) =
    (block, crossingSignalPosition (side + 1))
  congr 1
  fin_cases side <;> decide

theorem graphSouthBoundaryPacket_avoids_eastOrWest
    (graph : NumberedThreeColouringGraph)
    (block : Fin (graphHalfMatrixScheduleProgram.run graph).length)
    (side : Fin 4) (hside : side = 0 ∨ side = 2) :
    ∀ entry ∈ graphSouthBoundaryPacket graph,
      (block, crossingSignalPosition side) ≠ entry.2.1 ∧
      (block, crossingSignalPosition side) ≠ entry.2.2 := by
  intro entry hentry
  obtain ⟨index, _, rfl⟩ := List.mem_ofFn.mp hentry
  rcases hside with rfl | rfl
  · simp [southEntryAt, southLabelAt, crossingSignalPosition]
  · simp [southEntryAt, southLabelAt, crossingSignalPosition]

theorem graphSouthBoundaryPacket_north_to_east
    (graph : NumberedThreeColouringGraph)
    (block : Fin (graphHalfMatrixScheduleProgram.run graph).length) :
    Undec.Core.Holant.Source.FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph)
      (block, crossingSignalPosition 1) =
        (block, crossingSignalPosition 2) := by
  apply graphSouthBoundaryPacket_return_of_avoids graph
  · exact boundarySignalReturn_on_side _ block 1
  · exact graphSouthBoundaryPacket_avoids_eastOrWest graph block 2 (Or.inr rfl)

theorem graphSouthBoundaryPacket_south_to_west
    (graph : NumberedThreeColouringGraph)
    (block : Fin (graphHalfMatrixScheduleProgram.run graph).length) :
    Undec.Core.Holant.Source.FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph)
      (block, crossingSignalPosition 3) =
        (block, crossingSignalPosition 0) := by
  apply graphSouthBoundaryPacket_return_of_avoids graph
  · exact boundarySignalReturn_on_side _ block 3
  · exact graphSouthBoundaryPacket_avoids_eastOrWest graph block 0 (Or.inl rfl)

theorem southRequest_canonicalEntry
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row + 1 < graph.vertexCount) :
    ∃ entry ∈ graphSouthBoundaryPacket graph,
      entry.2.1 =
        (crossingIndex graph row column
          ⟨hvalid.1, by omega⟩, crossingSignalPosition 3) ∧
      entry.2.2 =
        (crossingIndex graph (row + 1) column
          ⟨by omega, hvalid.2⟩, crossingSignalPosition 1) := by
  have hrequest : ((row, column), (row + 1, column)) ∈
      southJoins graph.vertexCount :=
    (southJoins_mem_iff graph.vertexCount row column).mpr hvalid
  obtain ⟨k, hk, hpair⟩ := List.mem_iff_getElem.mp hrequest
  let index : Fin (southJoins graph.vertexCount).length := ⟨k, hk⟩
  have hentry : southEntryAt graph index ∈ graphSouthBoundaryPacket graph := by
    exact List.mem_ofFn.mpr ⟨index, rfl⟩
  have hcells := southEntryAt_cells graph index
  have hpair' : southPairAt graph index =
      ((row, column), (row + 1, column)) := by
    exact hpair
  change (graphHalfMatrixScheduleProgram.run graph)[(southEntryAt graph index).2.1.1.val].1 =
      (southPairAt graph index).1 ∧
    (graphHalfMatrixScheduleProgram.run graph)[(southEntryAt graph index).2.2.1.val].1 =
      (southPairAt graph index).2 at hcells
  refine ⟨southEntryAt graph index, hentry, ?_, ?_⟩
  · apply Prod.ext
    · exact crossingIndex_unique graph row column
        ⟨hvalid.1, by omega⟩ _ (by simpa [hpair'] using hcells.1)
    · rfl
  · apply Prod.ext
    · exact crossingIndex_unique graph (row + 1) column
        ⟨by omega, hvalid.2⟩ _ (by simpa [hpair'] using hcells.2)
    · rfl

theorem southPairAt_valid
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    (southPairAt graph index).1.2 < (southPairAt graph index).1.1 ∧
    (southPairAt graph index).1.1 + 1 < graph.vertexCount ∧
    (southPairAt graph index).2 =
      ((southPairAt graph index).1.1 + 1,
        (southPairAt graph index).1.2) := by
  have hmem : southPairAt graph index ∈ southJoins graph.vertexCount :=
    List.getElem_mem _
  obtain ⟨cell, hcell, hpair⟩ := List.mem_map.mp hmem
  have hcell' := List.mem_filter.mp hcell
  have hcellValid := (halfMatrixCells_mem_iff graph.vertexCount cell.1 cell.2).mp hcell'.1
  have hsouth : cell.1 + 1 < graph.vertexCount := by
    simpa using hcell'.2
  rw [← hpair]
  exact ⟨hcellValid.1, hsouth, by simp [south]⟩

/-- A joined east side of a crossing returns at the north side of
the next crossing in the same column. -/
theorem graphSouthBoundaryPacket_east_to_next_north
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row + 1 < graph.vertexCount) :
    Undec.Core.Holant.Source.FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph)
      (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
        crossingSignalPosition 2) =
        (crossingIndex graph (row + 1) column ⟨by omega, hvalid.2⟩,
          crossingSignalPosition 1) := by
  obtain ⟨entry, hentry, hsource, htarget⟩ :=
    southRequest_canonicalEntry graph row column hvalid
  rw [← htarget]
  apply graphSouthBoundaryPacket_return_of_selected graph entry hentry
  rw [hsource]
  exact boundarySignalReturn_on_side _ _ 2

/-- The west side of the lower crossing returns at the south side
of its immediate predecessor in the same column. -/
theorem graphSouthBoundaryPacket_west_to_previous_south
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row + 1 < graph.vertexCount) :
    Undec.Core.Holant.Source.FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph)
      (crossingIndex graph (row + 1) column ⟨by omega, hvalid.2⟩,
        crossingSignalPosition 0) =
        (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
          crossingSignalPosition 3) := by
  obtain ⟨entry, hentry, hsource, htarget⟩ :=
    southRequest_canonicalEntry graph row column hvalid
  rw [← hsource]
  apply graphSouthBoundaryPacket_return_of_selected_second graph entry hentry
  rw [htarget]
  exact boundarySignalReturn_on_side _ _ 0

/-- The bottom crossing in a column has no south join. Its east
target therefore retains the original successor, its own south target. -/
theorem graphSouthBoundaryPacket_bottom_east_to_south
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row + 1 = graph.vertexCount) :
    Undec.Core.Holant.Source.FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph)
      (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
        crossingSignalPosition 2) =
        (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
          crossingSignalPosition 3) := by
  apply graphSouthBoundaryPacket_return_of_avoids graph
  · exact boundarySignalReturn_on_side _ _ 2
  · intro entry hentry
    obtain ⟨index, _, rfl⟩ := List.mem_ofFn.mp hentry
    constructor
    · intro heq
      have hblock := congrArg Prod.fst heq
      have hcell := (southEntryAt_cells graph index).1
      change (graphHalfMatrixScheduleProgram.run graph)[(southEntryAt graph index).2.1.1.val].1 =
          (southPairAt graph index).1 at hcell
      have hblock' : crossingIndex graph row column ⟨hvalid.1, by omega⟩ =
          (southEntryAt graph index).2.1.1 := hblock
      have hidx := congrArg
        (fun block : Fin (graphHalfMatrixScheduleProgram.run graph).length =>
          (graphHalfMatrixScheduleProgram.run graph)[block.val].1) hblock'.symm
      have hcoord := crossingIndex_coordinate graph row column
        ⟨hvalid.1, by omega⟩
      have hcell' : (southPairAt graph index).1 = (row, column) :=
        hcell.symm.trans (hidx.trans hcoord)
      have hsource := (southPairAt_valid graph index).2.1
      have hrow := congrArg Prod.fst hcell'
      omega
    · intro heq
      simp [southEntryAt, southLabelAt, crossingSignalPosition] at heq

/-- The first crossing in a column has no incoming south join. Its
west target therefore returns to its own north target. -/
theorem graphSouthBoundaryPacket_top_west_to_north
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : row = column + 1 ∧ row < graph.vertexCount) :
    Undec.Core.Holant.Source.FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph)
      (crossingIndex graph row column ⟨by omega, hvalid.2⟩,
        crossingSignalPosition 0) =
        (crossingIndex graph row column ⟨by omega, hvalid.2⟩,
          crossingSignalPosition 1) := by
  apply graphSouthBoundaryPacket_return_of_avoids graph
  · exact boundarySignalReturn_on_side _ _ 0
  · intro entry hentry
    obtain ⟨index, _, rfl⟩ := List.mem_ofFn.mp hentry
    constructor
    · intro heq
      simp [southEntryAt, southLabelAt, crossingSignalPosition] at heq
    · intro heq
      have hblock := congrArg Prod.fst heq
      have hcell := (southEntryAt_cells graph index).2
      change (graphHalfMatrixScheduleProgram.run graph)[(southEntryAt graph index).2.2.1.val].1 =
          (southPairAt graph index).2 at hcell
      have hblock' : crossingIndex graph row column ⟨by omega, hvalid.2⟩ =
          (southEntryAt graph index).2.2.1 := hblock
      have hidx := congrArg
        (fun block : Fin (graphHalfMatrixScheduleProgram.run graph).length =>
          (graphHalfMatrixScheduleProgram.run graph)[block.val].1) hblock'.symm
      have hcoord := crossingIndex_coordinate graph row column
        ⟨by omega, hvalid.2⟩
      have hcell' : (southPairAt graph index).2 = (row, column) :=
        hcell.symm.trans (hidx.trans hcoord)
      have hsource := (southPairAt_valid graph index).1
      have htarget := (southPairAt_valid graph index).2.2
      have htargetRow := congrArg Prod.fst htarget
      have htargetCol := congrArg Prod.snd htarget
      have hrow := congrArg Prod.fst hcell'
      have hcol := congrArg Prod.snd hcell'
      omega

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
