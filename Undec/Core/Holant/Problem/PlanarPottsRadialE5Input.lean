module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedEdgeSites
public import Undec.Core.Holant.Problem.PlanarPottsRadialStretchedDegree
public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceOfficialWord
public import Mathlib.Tactic

/-!
# Certified red-subdivided radial input

For a connected public source and positive width, the compact radial
join is plane. The explicit red-site schedule applies the certified
series operation `4k²N-1` times at each chosen original red dart.
Its edge count matches the degree used by the E5 coefficient readout.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The public plane input after the explicit red-site subdivision. -/
noncomputable def radialSourceE5Input
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    PlanarPottsInput :=
  radialSourceJoinedRedSubdivisionInput source.val source.property.1
    k hk (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk)
    (pottsE5RedPathLength k source.val.edgeCount - 1)

/-- The red-subdivided input has exactly the prescribed total edge
count, including when the source contains loops or parallel edges. -/
theorem radialSourceE5Input_edgeCount
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    (radialSourceE5Input source k hk).val.edgeCount =
      pottsE5StretchedEdgeCount k source.val.edgeCount := by
  have hsource : 0 < source.val.edgeCount := by
    have hpositive := source.property.2.1
    rw [Undec.Core.Holant.Problem.MapCode.dartCount_eq_two_mul_edgeCount
      source.val source.property.1] at hpositive
    omega
  unfold radialSourceE5Input
  rw [radialSourceJoinedRedSubdivision_edgeCount,
    radialSourceJoinedMap_edgeCount]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    pottsE5StretchedEdgeCount_from_compact
      k source.val.edgeCount hk hsource

/-- The E5 selected degree is a valid coefficient degree of the
red-subdivided public input. -/
theorem radialSourceE5Input_targetDegree_lt_edgeCount
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    pottsE5FlowTargetDegree k source.val.edgeCount <
      (radialSourceE5Input source k hk).val.edgeCount := by
  rw [radialSourceE5Input_edgeCount]
  have hsource : 0 < source.val.edgeCount := by
    have hpositive := source.property.2.1
    rw [Undec.Core.Holant.Problem.MapCode.dartCount_eq_two_mul_edgeCount
      source.val source.property.1] at hpositive
    omega
  exact pottsE5FlowTargetDegree_lt_stretchedEdges
    k source.val.edgeCount hk hsource

end Undec.Core.Holant.Problem
