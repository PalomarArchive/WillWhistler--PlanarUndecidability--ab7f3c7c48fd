module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCompleteAnchorBridge
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntBoundarySourceEquiv
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPlanarizerOfPlanar

/-!
# Sharp planar three-colouring anchor from the last grid certificate

The physical south/east/turn writer is already a source-paid TM2
program. Its exact counting law and current-vertex geometry are proved.
The one remaining premise here is componentwise planarity of that
literal final rotation table for every source width above one.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringHuntCompleteAnchorBridge
open NumberedThreeColouringHalfMatrixCellPowerProgram

/-- A whole-grid `IsPlanar` certificate for the concrete Hunt writer
completes the named sharp-#P-complete planar three-colouring anchor.
The exact factor and source recovery program are discharged by existing
theorems; this premise makes no claim about a different join schedule. -/
theorem planarThreeColouringsSharpPComplete_of_huntFullGrid_isPlanar
    (hplanar : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlanar) :
    PlanarThreeColouringsSharpPComplete := by
  have hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane := by
    intro graph hwidth
    exact graphHuntFullJoinedMap_isPlane_of_isPlanar graph hwidth
      (graphHuntFullDistinctVertexJoinSchedule graph)
      (hplanar graph hwidth)
  apply planarThreeColouringsSharpPComplete_of_huntFullGrid hplane
  intro formula
  let graph := fusedAnchorNumberedGraph formula
  have hwidth : 2 ≤ graph.vertexCount := by
    simp only [graph, fusedAnchorNumberedGraph_vertexCount]
    omega
  have hloop : graph.Loopless :=
    fusedAnchorNumberedGraph_loopless formula
  simpa only [graphCellPower_run] using
    graphHuntFullPlanarCount_eq_graphCount_unconditional
      graph hloop hwidth (hplane graph (by omega))

end Undec.Core.Holant.Problem
