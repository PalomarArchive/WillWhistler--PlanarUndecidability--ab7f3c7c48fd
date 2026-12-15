module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPhysicalEulerCount
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntForestComponentCount
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullPacketBridge
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullJoinConnectivity
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntJoinedNonempty
public import Undec.Core.Holant.Source.MapFiniteCornerJoinEulerCounts

/-!
# The precise remaining face-count interface for Hunt planarity

The physical grid's connectivity, vertex separation, initial
component count and packet Euler arithmetic are proved. This
theorem isolates the one remaining geometric inequality: enough
face cycles in the final 64/66-dart rotation table.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringHuntPortPacket

/-- The concrete Hunt grid is plane if its face count meets the
explicit lower bound predicted by the compact square, triangle and
exterior face indices. -/
theorem graphHuntFullJoinedMap_isPlane_of_faceLowerBound
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount)
    (hfaces :
      (graphHuntSignalInitialMap graph).val.faceCount +
        Fintype.card (FaceIndex graph.vertexCount) ≤
      (graphHuntFullJoinedMap graph).val.faceCount +
        (halfMatrixCells graph.vertexCount).length) :
    (graphHuntFullJoinedMap graph).val.IsPlane := by
  exact (graphHuntSignalInitialMap graph).joinFold_isPlane_of_faceLowerBound
    (huntCellForestCode_isPlanar
      (graphHalfMatrixScheduleProgram.run graph)).1
    (huntCellForestCode_isPlanar
      (graphHalfMatrixScheduleProgram.run graph))
    (graphHuntSignalInitialMap_componentCount_eq_cells graph)
    (graphHuntFullTypedSites graph)
    (graphHuntFullDistinctVertexJoinSchedule graph)
    (graphHuntFullJoinedMap_connected_of_distinctVertices
      graph hwidth (graphHuntFullDistinctVertexJoinSchedule graph))
    (graphHuntFullJoinedMap_nonempty graph hwidth)
    hfaces
    (graphHuntFullTypedSites_length_plus_two_eq_cells_add_faces
      graph hwidth)

end Undec.Core.Holant.Problem
