module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPhysicalFaceLowerBound
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPlanarityFromFaceCount
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntHardnessFromPlanarity

/-!
# Completed planar three-colouring counting anchor

The literal source-paid Hunt grid has enough physical face cycles.
Its exact Euler count and connectivity make it a plane rotation map.
The checked fixed-carrier colour count and costed public compiler
then prove the named sharp-#P-complete starting problem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open NumberedThreeColouringHuntCellTablesProgram

/-- Every nontrivial literal Hunt grid is a connected plane map. -/
theorem graphHuntFullJoinedMap_isPlane
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount) :
    (graphHuntFullJoinedMap graph).val.IsPlane :=
  graphHuntFullJoinedMap_isPlane_of_faceLowerBound graph hwidth
    (graphHuntFull_faceLowerBound graph (by omega))

/-- Componentwise planarity in the interface used by the costed
public compiler. -/
theorem graphHuntFullJoinedMap_isPlanar
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount) :
    (graphHuntFullJoinedMap graph).val.IsPlanar := by
  have hplane := graphHuntFullJoinedMap_isPlane graph hwidth
  exact ((graphHuntFullJoinedMap graph).val.isPlanar_iff_isPlane_of_connected
    hplane.2.2.1 hplane.2.1).mpr hplane

/-- The concrete 64/66-dart lower-triangular Hunt planarizer,
including its source-paid normalization factor, proves the named
sharp-#P-complete planar three-colouring problem. -/
theorem planarThreeColouringsSharpPComplete :
    PlanarThreeColouringsSharpPComplete :=
  planarThreeColouringsSharpPComplete_of_huntFullGrid_isPlanar
    graphHuntFullJoinedMap_isPlanar

end Undec.Core.Holant.Problem
