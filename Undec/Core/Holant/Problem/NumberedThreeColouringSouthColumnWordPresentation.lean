module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthEastWestSquareLaws
public import Undec.Core.Holant.Problem.NumberedThreeColouringEastColumnWordGetElem
public import Undec.Core.Holant.Source.PermutationFormPermMappedWord

/-!
# Complete physical south-column return word

The exact E/W first-return permutation after the physical south
packet agrees, on each complete column word, with `List.formPerm` of
that column's actual crossing-boundary targets.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Equiv Equiv.Perm
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram
open NumberedThreeColouringEastActiveWord

noncomputable def physicalFullColumn
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (column : ℕ) : List (SouthBoundary graph) :=
  (fullColumn graph.vertexCount (column + 1) column).map
    (targetBoundary graph hbase)

theorem physicalFullColumn_return_agrees
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (column : ℕ)
    (hcolumn : column + 1 < graph.vertexCount)
    (target : Target)
    (hmem : target ∈ fullColumn graph.vertexCount (column + 1) column) :
    (FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph) ^ 2)
        (targetBoundary graph hbase target) =
      List.formPerm (physicalFullColumn graph hbase column)
        (targetBoundary graph hbase target) := by
  let word := fullColumn graph.vertexCount (column + 1) column
  have hnodup : (word.map (targetBoundary graph hbase)).Nodup :=
    physicalFullColumn_nodup graph hbase (column + 1) column (by omega)
  have hmapped := formPerm_map_apply_of_mem word
    (targetBoundary graph hbase) hnodup target hmem
  have hrow := fullColumn_mem_rows graph.vertexCount
    (column + 1) column target hmem
  obtain ⟨row, hstart, hrowlt, hkind⟩ := hrow
  rcases hkind with rfl | rfl
  · rw [show List.formPerm (physicalFullColumn graph hbase column)
        (targetBoundary graph hbase (Target.east row column)) =
        targetBoundary graph hbase
          (List.formPerm word (Target.east row column)) from hmapped]
    by_cases hnext : row + 1 < graph.vertexCount
    · rw [fullColumn_formPerm_eastSucc graph.vertexCount
        (column + 1) column row hstart hnext]
      simpa only [targetBoundary_east_valid graph hbase row column
          ⟨by omega, hrowlt⟩,
        targetBoundary_east_valid graph hbase (row + 1) column
          ⟨by omega, hnext⟩] using
        (graphSouthBoundaryPacket_eastWestSquare_eastSucc
          graph row column ⟨by omega, hnext⟩)
    · have hbottom : row + 1 = graph.vertexCount := by omega
      have hlast : row = graph.vertexCount - 1 := by omega
      rw [hlast, fullColumn_formPerm_eastBottom
        graph.vertexCount (column + 1) column hcolumn]
      have hphysical := graphSouthBoundaryPacket_eastWestSquare_bottom
        graph row column ⟨by omega, hbottom⟩
      subst row
      have hvalidLast : column < graph.vertexCount - 1 ∧
          graph.vertexCount - 1 < graph.vertexCount := by omega
      simpa only [targetBoundary_east_valid graph hbase
          (graph.vertexCount - 1) column hvalidLast,
        targetBoundary_west_valid graph hbase
          (graph.vertexCount - 1) column hvalidLast] using hphysical
  · rw [show List.formPerm (physicalFullColumn graph hbase column)
        (targetBoundary graph hbase (Target.west row column)) =
        targetBoundary graph hbase
          (List.formPerm word (Target.west row column)) from hmapped]
    by_cases htop : row = column + 1
    · subst row
      rw [fullColumn_formPerm_westTop graph.vertexCount
        (column + 1) column hcolumn]
      simpa only [targetBoundary_west_valid graph hbase (column + 1) column
          ⟨by omega, hcolumn⟩,
        targetBoundary_east_valid graph hbase (column + 1) column
          ⟨by omega, hcolumn⟩] using
        (graphSouthBoundaryPacket_eastWestSquare_top
          graph (column + 1) column ⟨rfl, hcolumn⟩)
    · have hpred : row - 1 + 1 = row := by omega
      rw [fullColumn_formPerm_westPred graph.vertexCount
        (column + 1) column row (by omega) hrowlt]
      have hsource : column < row - 1 ∧ row - 1 + 1 < graph.vertexCount :=
        ⟨by omega, by omega⟩
      have hphysical := graphSouthBoundaryPacket_eastWestSquare_westPred
        graph (row - 1) column hsource
      simpa only [hpred,
        targetBoundary_west_valid graph hbase row column
          ⟨by omega, hrowlt⟩,
        targetBoundary_west_valid graph hbase (row - 1) column
          ⟨by omega, by omega⟩] using hphysical

theorem physicalFullColumn_subset_eastWestMarked
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (column : ℕ) :
    {point | point ∈ physicalFullColumn graph hbase column} ⊆
      southEastWestMarked graph := by
  intro point hpoint
  obtain ⟨target, htarget, rfl⟩ := List.mem_map.mp hpoint
  obtain ⟨row, hstart, hrow, hkind⟩ :=
    fullColumn_mem_rows graph.vertexCount (column + 1) column
      target htarget
  rcases hkind with rfl | rfl
  · rw [targetBoundary_east_valid graph hbase row column
      ⟨by omega, hrow⟩]
    exact Or.inr rfl
  · rw [targetBoundary_west_valid graph hbase row column
      ⟨by omega, hrow⟩]
    exact Or.inl rfl

/-- A complete physical column word is the exact first-return word
on its own E/W targets in the compact boundary after all south joins.
This is the base presentation for east-packet active-word splicing. -/
theorem graphSouthBoundaryPacket_fullColumn_firstReturn
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (column : ℕ)
    (hcolumn : column + 1 < graph.vertexCount) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let boundary := FixedDartMap.boundaryPermFold
      (boundaryShift requests.length) (graphSouthBoundaryPacket graph)
    FirstReturnOnMarked boundary
      {point | point ∈ physicalFullColumn graph hbase column}
      (List.formPerm (physicalFullColumn graph hbase column)) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let boundary := FixedDartMap.boundaryPermFold
    (boundaryShift requests.length) (graphSouthBoundaryPacket graph)
  let returned := FixedDartMap.boundaryPermFold
    (boundarySignalReturn requests.length) (graphSouthBoundaryPacket graph)
  have hEW := graphSouthBoundaryPacket_eastWestBoundaryFirstReturn graph
  have hsubset := physicalFullColumn_subset_eastWestMarked
    graph hbase column
  dsimp only [FirstReturnOnMarked]
  intro point hpoint
  obtain ⟨target, htarget, rfl⟩ := List.mem_map.mp hpoint
  have hsegment := hEW (targetBoundary graph hbase target)
    (hsubset (List.mem_map.mpr ⟨target, htarget, rfl⟩))
  have hsmall := FirstReturnSegment.mono boundary
    (southEastWestMarked graph)
    {point | point ∈ physicalFullColumn graph hbase column}
    hsubset _ _ hsegment
  have hagree := physicalFullColumn_return_agrees graph
    hbase column hcolumn target htarget
  rw [hagree] at hsmall
  exact hsmall

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
