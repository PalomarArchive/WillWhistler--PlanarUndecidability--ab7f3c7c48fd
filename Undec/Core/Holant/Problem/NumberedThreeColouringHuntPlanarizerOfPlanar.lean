module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPlanarizerProgram
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullJoinConnectivity
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntJoinedNonempty

/-!
# Public Hunt compiler from a componentwise planarity certificate

The printed Hunt map is connected and nonempty at widths at least two
once the physical corner schedule is vertex-separated. Thus a future
whole-grid certificate need assert only componentwise planarity; the
existing source-paid standard-TM2 public-word program remains exact.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Source
open Undec.Core.Holant.Bridge
open NumberedThreeColouringHalfMatrixSchedule

theorem graphHuntFullJoinedMap_isPlane_of_isPlanar
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount)
    (hseparate :
      (graphHuntSignalInitialMap graph).DistinctVertexJoinSchedule
        (huntCellForestCode_isPlanar
          (graphHalfMatrixScheduleProgram.run graph)).1
        (graphHuntFullTypedSites graph))
    (hplanar : (graphHuntFullJoinedMap graph).val.IsPlanar) :
    (graphHuntFullJoinedMap graph).val.IsPlane := by
  exact ((graphHuntFullJoinedMap graph).val.isPlanar_iff_isPlane_of_connected
    (graphHuntFullJoinedMap_connected_of_distinctVertices
      graph hwidth hseparate)
    (graphHuntFullJoinedMap_nonempty graph hwidth)).mp hplanar

/-- The same source-paid public printer gives a typed PlanarPottsInput
program from only componentwise planarity plus the proved physical
vertex-separation interface. -/
noncomputable def graphHuntPlanarizerProgram_of_isPlanar
    (hseparate : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
      (graphHuntSignalInitialMap graph).DistinctVertexJoinSchedule
        (huntCellForestCode_isPlanar
          (graphHalfMatrixScheduleProgram.run graph)).1
        (graphHuntFullTypedSites graph))
    (hplanar : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlanar) :
    Undec.Core.Holant.Complexity.Structured.Program
      NumberedThreeColouringGraph PlanarPottsInput
      numberedThreeColouringBitEncoding pottsInputBitEncoding :=
  graphHuntPlanarizerProgram
    (fun graph hwidth => graphHuntFullJoinedMap_isPlane_of_isPlanar
      graph hwidth (hseparate graph hwidth) (hplanar graph hwidth))

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
