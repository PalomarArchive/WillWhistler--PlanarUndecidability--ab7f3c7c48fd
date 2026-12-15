module

public import Undec.Core.Holant.Problem.FiniteMultigraphGlobalTwoRegularFlow
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5CoefficientEquation
public import Undec.Core.Holant.Problem.PlanarPottsFlowDegreeOne

/-!
# E5 physical flow from global selected degree two

The geometric premise refers only to the official sorted occurrence
graph and its canonical selected edge set. The selected components
are extracted canonically by the finite-multigraph theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open scoped Classical

/-- The remaining geometric facts for the canonical E5 phase subsets:
all selected-incident vertices have two selected half-edges, and the
number of active selected components is the source port count. -/
def RadialE5GlobalTwoRegularGeometry : Prop :=
  ∀ (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)),
    (∀ vertex,
      (planarPottsSortedOccurrenceGraph
        (radialSourceE5Input source k hk)).incidentTo
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles) vertex →
      (planarPottsSortedOccurrenceGraph
        (radialSourceE5Input source k hk)).selectedHalfEdgeDegree
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles) vertex = 2) ∧
    ((planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).activeComponents
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles)).card =
      (planarPottsSelectedPortSystem source
        (planarPottsSortedSelectedDarts source
          (radialE5SourceSortedSelection source verticalTiles))
        k).componentCount

/-- The global two-regular theorem evaluates the official physical
flow value for every E5 phase. -/
theorem radialE5PhysicalFlowValue_of_globalTwoRegularGeometry
    (q : ℕ) (hgeometry : RadialE5GlobalTwoRegularGeometry) :
    RadialE5PhysicalFlowValue q := by
  intro source k hk verticalTiles
  obtain ⟨hdegree, hcount⟩ := hgeometry source k hk verticalTiles
  rw [planarPottsSorted_flowSupportCoefficient_eq_public]
  rw [(planarPottsSortedOccurrenceGraph
    (radialSourceE5Input source k hk)).flowSupportCoefficient_twoRegular_global
      (q : ℤ) (radialE5EdgesOfVerticalTiles source k hk verticalTiles)
      hdegree, hcount]

/-- The official radial coefficient equation follows from the two
geometric facts on each canonical selected phase. -/
theorem radialE5CoefficientEquation_of_globalTwoRegularGeometry
    (q : ℕ) (hgeometry : RadialE5GlobalTwoRegularGeometry) :
    RadialE5CoefficientEquation q :=
  radialE5CoefficientEquation_of_physicalFlowValue q
    (radialE5PhysicalFlowValue_of_globalTwoRegularGeometry q hgeometry)

end Undec.Core.Holant.Problem
