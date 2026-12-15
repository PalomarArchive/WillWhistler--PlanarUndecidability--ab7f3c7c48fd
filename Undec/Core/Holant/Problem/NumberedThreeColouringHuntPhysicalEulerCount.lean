module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntJoinCounts
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullPacketBridge

/-!
# Euler count for the physical Hunt join writer

The compact count is transported to the exact typed and numeric
corner lists of the source-paid writer. No planarity assumption is
used in this arithmetic step.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringHuntPortPacket

/-- The physical typed join list has the same length as its compact
four-port packet. -/
theorem graphHuntFullTypedSites_length_eq_fullPacket
    (graph : NumberedThreeColouringGraph) :
    (graphHuntFullTypedSites graph).length =
      (fullPacket graph.vertexCount).length := by
  rw [← graphHuntValidTypedSites_eq_fullTypedSites]
  simp [graphHuntValidTypedSites, graphHuntValidPacket]

/-- The numeric writer's printed sites also have exactly the compact
packet length. -/
theorem graphHuntFullSites_length_eq_fullPacket
    (graph : NumberedThreeColouringGraph) :
    (graphHuntFullSites graph).length =
      (fullPacket graph.vertexCount).length := by
  rw [graphHuntFullSites_eq_packetMap]
  simp

/-- The exact Euler arithmetic needed by the physical face proof:
joins plus two equal cells plus indexed faces for every width at
least two. -/
theorem graphHuntFullTypedSites_length_plus_two_eq_cells_add_faces
    (graph : NumberedThreeColouringGraph)
    (hwidth : 2 ≤ graph.vertexCount) :
    (graphHuntFullTypedSites graph).length + 2 =
      (halfMatrixCells graph.vertexCount).length +
        Fintype.card (FaceIndex graph.vertexCount) := by
  have hcount := fullPacket_length_plus_two_eq_cells_add_faces
    (graph.vertexCount - 2)
  have hindex : graph.vertexCount - 2 + 2 = graph.vertexCount := by
    omega
  rw [hindex] at hcount
  rwa [graphHuntFullTypedSites_length_eq_fullPacket]

end Undec.Core.Holant.Problem
