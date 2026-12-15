module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthCapErasureGlobal
public import Undec.Core.Holant.Source.PermutationMarkedSegmentSubsetConcat

/-!
# Exact east/west first return on the physical compact boundary

The graph-indexed south corner joins act on the actual compact
boundary face permutation. After all north and south signal targets
are forgotten, its first return to the east/west set is the square
of the known south signal-return permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram

theorem southEastWestMarked_subset_signalMarked
    (graph : NumberedThreeColouringGraph) :
    southEastWestMarked graph ⊆
      signalMarked (graphHalfMatrixScheduleProgram.run graph).length := by
  intro point hpoint
  rcases hpoint with hwest | heast
  · exact ⟨0, hwest⟩
  · exact ⟨2, heast⟩

theorem graphSouthBoundaryPacket_eastWestBoundaryFirstReturn
    (graph : NumberedThreeColouringGraph) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let boundary := FixedDartMap.boundaryPermFold
      (boundaryShift requests.length) (graphSouthBoundaryPacket graph)
    let returned := FixedDartMap.boundaryPermFold
      (boundarySignalReturn requests.length) (graphSouthBoundaryPacket graph)
    FirstReturnOnMarked boundary (southEastWestMarked graph)
      (returned ^ 2) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let boundary := FixedDartMap.boundaryPermFold
    (boundaryShift requests.length) (graphSouthBoundaryPacket graph)
  let returned := FixedDartMap.boundaryPermFold
    (boundarySignalReturn requests.length) (graphSouthBoundaryPacket graph)
  have hsignal := graphSouthBoundaryPacket_signalFirstReturn graph
  have hclosed := graphSouthBoundaryPacket_signalClosed graph
  have hsubset := southEastWestMarked_subset_signalMarked graph
  dsimp only [FirstReturnOnMarked]
  intro point hpoint
  have hsignalPoint := hsignal point (hsubset hpoint)
  have hmiddleMarked := hclosed point (hsubset hpoint)
  have hsignalMiddle := hsignal (returned point) hmiddleMarked
  have hmiddleNS := graphSouthBoundaryPacket_eastWest_to_northSouth
    graph point hpoint
  have hmiddleNotEW : returned point ∉ southEastWestMarked graph :=
    fun hew => southEastWestMarked_disjoint_northSouth
      graph (returned point) hew hmiddleNS
  apply FirstReturnSegment.concat_subset boundary
    (signalMarked requests.length) (southEastWestMarked graph)
    hsubset point (returned point) ((returned ^ 2) point)
    hmiddleNotEW hsignalPoint
  simpa [pow_succ', Equiv.Perm.mul_apply] using hsignalMiddle

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
