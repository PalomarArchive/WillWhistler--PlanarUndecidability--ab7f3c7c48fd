module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPlanarizerProgram
public import Undec.Core.Holant.Problem.PlanarThreeColouringsHalfMatrixFactorBridge

/-!
# The exact remaining Hunt anchor obligations

The public Hunt writer is already a costed program. This theorem records
the two mathematical facts still needed to turn that particular writer
into the named planar three-colouring hardness anchor: the complete
joined grid is plane, and its official colouring count has the claimed
factor on the fused-anchor source family. Both hypotheses refer to the
literal full south/east/diagonal-turn join schedule.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCompleteAnchorBridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
open Undec.Core.Holant.Problem.PlanarThreeColouringsHalfMatrixFactorBridge
open Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixCellPowerProgram

/-- Every fused-anchor graph has at least two vertices. -/
theorem fusedAnchor_width_gt_one
    (formula : PositiveOneInThreeCNF) :
    1 < (fusedAnchorNumberedGraph formula).vertexCount := by
  simp only [fusedAnchorNumberedGraph_vertexCount]
  omega

/-- On the fused-anchor family the public costed program returns the
literal complete Hunt join, with no small-width default. -/
theorem graphHuntPlanarizerProgram_fusedAnchor_run
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane)
    (formula : PositiveOneInThreeCNF) :
    (graphHuntPlanarizerProgram hplane).run
        (fusedAnchorNumberedGraph formula) =
      ⟨(graphHuntFullJoinedMap
          (fusedAnchorNumberedGraph formula)).val,
        hplane _ (fusedAnchor_width_gt_one formula)⟩ := by
  rw [graphHuntPlanarizerProgram_run]
  simp only [graphHuntPlanarizerOutput,
    dite_eq_left (fusedAnchor_width_gt_one formula)]

/-- The named sharp-#P-complete planar three-colouring anchor follows
from planarity of the exact printed map and its exact official value
equation. No abstract sequential-cell attachment count is substituted
for the complete physical join schedule. -/
theorem planarThreeColouringsSharpPComplete_of_huntFullGrid
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane)
    (hcount : ∀ formula : PositiveOneInThreeCNF,
      planarThreeColouringCount
        ⟨(graphHuntFullJoinedMap
            (fusedAnchorNumberedGraph formula)).val,
          hplane _ (fusedAnchor_width_gt_one formula)⟩ =
        graphCellPower.run (fusedAnchorNumberedGraph formula) *
          (fusedAnchorNumberedGraph formula).count) :
    PlanarThreeColouringsSharpPComplete :=
  planarThreeColouringsSharpPComplete_of_halfMatrixFactor
    (graphHuntPlanarizerProgram hplane) (by
      intro formula
      rw [graphHuntPlanarizerProgram_fusedAnchor_run]
      exact hcount formula)

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCompleteAnchorBridge
