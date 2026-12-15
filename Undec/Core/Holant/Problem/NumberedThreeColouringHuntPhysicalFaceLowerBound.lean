module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCompactInitialOrbitCount

/-!
# Uniform physical face lower bound for the complete Hunt grid

The physical south/east/turn corner joins change the ambient face
count by exactly the change in the compact valid-port cycle count.
There is one initial port cycle per cell and at least one final cycle
for each exterior, square, and diagonal-triangle face index. This
accounts for all internal cell faces without enumerating them.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHuntPortPacket
open NumberedThreeColouringHuntCellTablesProgram

/-- Exact face resource needed by the final Euler planarity theorem.
It holds for every source graph with at least two vertices and every
Boolean marking pattern of the 64/66-dart cell forest. -/
theorem graphHuntFull_faceLowerBound
    (graph : NumberedThreeColouringGraph)
    (hwidth : 2 ≤ graph.vertexCount) :
    (graphHuntSignalInitialMap graph).val.faceCount +
      Fintype.card (FaceIndex graph.vertexCount) ≤
    (graphHuntFullJoinedMap graph).val.faceCount +
      (halfMatrixCells graph.vertexCount).length := by
  have hbalance := graphHuntFull_compactOrbitBalance graph
  rw [FixedDartMap.fixedFacePermutation_orbitCount_eq_faceCount
      (graphHuntFullJoinedMap graph)
      ((graphHuntSignalInitialMap graph).joinFold_wellFormed
        (huntCellForestCode_isPlanar
          (graphHalfMatrixScheduleProgram.run graph)).1
        (graphHuntFullTypedSites graph)),
    FixedDartMap.fixedFacePermutation_orbitCount_eq_faceCount
      (graphHuntSignalInitialMap graph)
      (huntCellForestCode_isPlanar
        (graphHalfMatrixScheduleProgram.run graph)).1,
    graphHuntValidInitialReturn_orbitCount] at hbalance
  have hcompact := graphHuntExpectedFaces_le_compactOrbits
    graph hwidth
  omega

end Undec.Core.Holant.Problem
