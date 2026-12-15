module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthCanonicalLabels

/-!
# Erased-cap first returns after the physical south packet

After all south joins, keep only east and west signal targets marked.
Every such target has an exact two-step return through one north or
south target. These four local laws are the pointwise content of the
column cycle after erasing its two terminal caps and every internal
N/S target. They are proved on the actual graph-indexed packet.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Equiv Equiv.Perm
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram

def southEastWestMarked (graph : NumberedThreeColouringGraph) :
    Set (SouthBoundary graph) :=
  {point | point.2 = crossingSignalPosition 0 ∨
    point.2 = crossingSignalPosition 2}

private theorem north_not_southEastWestMarked
    (graph : NumberedThreeColouringGraph)
    (block : Fin (graphHalfMatrixScheduleProgram.run graph).length) :
    (block, crossingSignalPosition 1) ∉ southEastWestMarked graph := by
  simp [southEastWestMarked, crossingSignalPosition]

private theorem south_not_southEastWestMarked
    (graph : NumberedThreeColouringGraph)
    (block : Fin (graphHalfMatrixScheduleProgram.run graph).length) :
    (block, crossingSignalPosition 3) ∉ southEastWestMarked graph := by
  simp [southEastWestMarked, crossingSignalPosition]

private theorem two_step_firstReturn
    {α : Type*} (permutation : Equiv.Perm α)
    (marked : Set α) (first middle last : α)
    (hfirst : permutation first = middle)
    (hsecond : permutation middle = last)
    (hnot : middle ∉ marked) :
    FirstReturnSegment permutation marked first last := by
  refine ⟨2, by decide, ?_, ?_⟩
  · simp [pow_succ', mul_apply, hfirst, hsecond]
  · intro step hpositive hshort
    have hstep : step = 1 := by omega
    subst step
    simpa [hfirst] using hnot

/-- An east target above the bottom returns to the next east target
after skipping precisely one north target. -/
theorem graphSouthBoundaryPacket_eastWestReturn_eastSucc
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row + 1 < graph.vertexCount) :
    FirstReturnSegment
      (FixedDartMap.boundaryPermFold
        (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
        (graphSouthBoundaryPacket graph))
      (southEastWestMarked graph)
      (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
        crossingSignalPosition 2)
      (crossingIndex graph (row + 1) column ⟨by omega, hvalid.2⟩,
        crossingSignalPosition 2) := by
  exact two_step_firstReturn _ _ _
    (crossingIndex graph (row + 1) column ⟨by omega, hvalid.2⟩,
      crossingSignalPosition 1) _
    (graphSouthBoundaryPacket_east_to_next_north graph row column hvalid)
    (graphSouthBoundaryPacket_north_to_east graph _)
    (north_not_southEastWestMarked graph _)

/-- At the bottom, east returns to west through the terminal south
target. -/
theorem graphSouthBoundaryPacket_eastWestReturn_bottom
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row + 1 = graph.vertexCount) :
    FirstReturnSegment
      (FixedDartMap.boundaryPermFold
        (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
        (graphSouthBoundaryPacket graph))
      (southEastWestMarked graph)
      (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
        crossingSignalPosition 2)
      (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
        crossingSignalPosition 0) := by
  exact two_step_firstReturn _ _ _
    (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
      crossingSignalPosition 3) _
    (graphSouthBoundaryPacket_bottom_east_to_south graph row column hvalid)
    (graphSouthBoundaryPacket_south_to_west graph _)
    (south_not_southEastWestMarked graph _)

/-- A west target below the top returns to the previous west target
after skipping precisely one south target. -/
theorem graphSouthBoundaryPacket_eastWestReturn_westPred
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row + 1 < graph.vertexCount) :
    FirstReturnSegment
      (FixedDartMap.boundaryPermFold
        (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
        (graphSouthBoundaryPacket graph))
      (southEastWestMarked graph)
      (crossingIndex graph (row + 1) column ⟨by omega, hvalid.2⟩,
        crossingSignalPosition 0)
      (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
        crossingSignalPosition 0) := by
  exact two_step_firstReturn _ _ _
    (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
      crossingSignalPosition 3) _
    (graphSouthBoundaryPacket_west_to_previous_south graph row column hvalid)
    (graphSouthBoundaryPacket_south_to_west graph _)
    (south_not_southEastWestMarked graph _)

/-- At the top, west returns to east through the terminal north
target. -/
theorem graphSouthBoundaryPacket_eastWestReturn_top
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : row = column + 1 ∧ row < graph.vertexCount) :
    FirstReturnSegment
      (FixedDartMap.boundaryPermFold
        (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
        (graphSouthBoundaryPacket graph))
      (southEastWestMarked graph)
      (crossingIndex graph row column ⟨by omega, hvalid.2⟩,
        crossingSignalPosition 0)
      (crossingIndex graph row column ⟨by omega, hvalid.2⟩,
        crossingSignalPosition 2) := by
  exact two_step_firstReturn _ _ _
    (crossingIndex graph row column ⟨by omega, hvalid.2⟩,
      crossingSignalPosition 1) _
    (graphSouthBoundaryPacket_top_west_to_north graph row column hvalid)
    (graphSouthBoundaryPacket_north_to_east graph _)
    (north_not_southEastWestMarked graph _)

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
