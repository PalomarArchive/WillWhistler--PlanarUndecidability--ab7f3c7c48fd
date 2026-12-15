module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthCanonicalLabels

/-!
# Pointwise square laws for the cap-erased south return

The first-return permutation on east/west ports is the square of the
all-signal south return. These four laws give its exact successor on
each valid lower-triangular cell.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Equiv Equiv.Perm
open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram

private theorem square_apply
    {α : Type*} (permutation : Equiv.Perm α)
    (first middle last : α)
    (hfirst : permutation first = middle)
    (hsecond : permutation middle = last) :
    (permutation ^ 2) first = last := by
  simp [pow_succ', mul_apply, hfirst, hsecond]

theorem graphSouthBoundaryPacket_eastWestSquare_eastSucc
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row + 1 < graph.vertexCount) :
    (FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph) ^ 2)
      (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
        crossingSignalPosition 2) =
      (crossingIndex graph (row + 1) column ⟨by omega, hvalid.2⟩,
        crossingSignalPosition 2) :=
  square_apply _ _ _ _
    (graphSouthBoundaryPacket_east_to_next_north graph row column hvalid)
    (graphSouthBoundaryPacket_north_to_east graph _)

theorem graphSouthBoundaryPacket_eastWestSquare_bottom
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row + 1 = graph.vertexCount) :
    (FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph) ^ 2)
      (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
        crossingSignalPosition 2) =
      (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
        crossingSignalPosition 0) :=
  square_apply _ _ _ _
    (graphSouthBoundaryPacket_bottom_east_to_south graph row column hvalid)
    (graphSouthBoundaryPacket_south_to_west graph _)

theorem graphSouthBoundaryPacket_eastWestSquare_westPred
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : column < row ∧ row + 1 < graph.vertexCount) :
    (FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph) ^ 2)
      (crossingIndex graph (row + 1) column ⟨by omega, hvalid.2⟩,
        crossingSignalPosition 0) =
      (crossingIndex graph row column ⟨hvalid.1, by omega⟩,
        crossingSignalPosition 0) :=
  square_apply _ _ _ _
    (graphSouthBoundaryPacket_west_to_previous_south graph row column hvalid)
    (graphSouthBoundaryPacket_south_to_west graph _)

theorem graphSouthBoundaryPacket_eastWestSquare_top
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hvalid : row = column + 1 ∧ row < graph.vertexCount) :
    (FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph) ^ 2)
      (crossingIndex graph row column ⟨by omega, hvalid.2⟩,
        crossingSignalPosition 0) =
      (crossingIndex graph row column ⟨by omega, hvalid.2⟩,
        crossingSignalPosition 2) :=
  square_apply _ _ _ _
    (graphSouthBoundaryPacket_top_west_to_north graph row column hvalid)
    (graphSouthBoundaryPacket_north_to_east graph _)

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
