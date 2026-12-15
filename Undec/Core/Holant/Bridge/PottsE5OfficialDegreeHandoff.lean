module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5OfficialCircuitCount
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5OutputVertexExhaustion
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5NewVertexDegree
public import Undec.Core.Holant.Bridge.PottsE5PositiveRationalTarget

/-!
# E5 handoff from official selected degree

The official sorted component count is already the source port-system
count. Thus uniform selected degree two is the remaining geometric
input to the fixed positive Potts hardness reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Every vertex in every canonical phase of the official radial
output graph has selected half-edge degree two. -/
def RadialE5OfficialUniformDegree : Prop :=
  ∀ (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) vertex,
    (planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).selectedHalfEdgeDegree
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles) vertex = 2

/-- The red-block degree theorem and output-vertex classifier reduce
uniform degree to the old compact-dart images. -/
theorem radialE5OfficialUniformDegree_of_old
    (hold : ∀ (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
      (verticalTiles : Finset (Fin source.val.edgeCount))
      (old : Fin (radialSourceJoinedMap source.val source.property.1
        k hk).dartCount),
      (planarPottsSortedOccurrenceGraph
        (radialSourceE5Input source k hk)).selectedHalfEdgeDegree
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles)
          (canonicalOrbitIndex
            ((radialSourceE5Input source k hk).val.rotationPermutation
              (radialSourceE5Input source k hk).property.1)
            (radialE5OldDart source k hk old)) = 2) :
    RadialE5OfficialUniformDegree := by
  intro source k hk verticalTiles vertex
  rcases radialE5OutputVertex_old_or_redBlock
    source k hk vertex with ⟨old, rfl⟩ | ⟨redSite, step, rfl⟩
  · exact hold source k hk verticalTiles old
  · exact radialE5RedBlock_selectedHalfEdgeDegree_two
      source k hk verticalTiles redSite step

theorem radialE5TotalComponentGeometry_of_officialUniformDegree
    (hdegree : RadialE5OfficialUniformDegree) :
    RadialE5TotalComponentGeometry := by
  intro source k hk verticalTiles
  exact ⟨hdegree source k hk verticalTiles,
    radialE5OfficialSortedComponentCount_sourcePortSystem
      source k hk verticalTiles⟩

end Undec.Core.Holant.Problem

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Statement

theorem qPositiveRationalPotts_isSharpPHard_of_officialUniformDegree
    (q : ℕ) (hq : 4 ≤ q)
    (hdegree : RadialE5OfficialUniformDegree) :
    IsSharpPHard (Potts.qPositiveRationalPresentation q) :=
  qPositiveRationalPotts_isSharpPHard_of_totalComponentGeometry
    q hq (radialE5TotalComponentGeometry_of_officialUniformDegree hdegree)

end Undec.Core.Holant.Bridge
