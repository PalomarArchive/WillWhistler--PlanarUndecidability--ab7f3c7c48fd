module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBandSuccessorBlue

/-!
# One physical special-vertex split switch

At special diagonal vertex `j`, the ordinary `NE | SW` split has a
southwest right-rail half `R_j` and a northeast left-rail half
`L_{j+1}`. The alternative `NW | SE` split is represented on the
same two vertex names by their incoming west/east blue edges:

* the south edge that formerly ended at `R_j` now ends at `L_{j+1}`;
* the north edge that formerly began at `L_{j+1}` now begins at `R_j`.

All other blue edge occurrences retain their endpoints. This is the
local graph edit underlying the successor-target transposition.
The file does not yet identify the edited graph's full successor
permutation or construct its numbered plane-map code.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The south edge entering the old southwest half. -/
def radialBandSpecialSouthEdge
    (k j : ℕ) (hj : j + 1 < k) : RadialSquareBlueEdge k :=
  radialBandRightLowerEdge k j (k - 1) (by omega) (by omega)

/-- The north edge leaving the old northeast half. -/
def radialBandSpecialNorthEdge
    (k j : ℕ) (hj : j + 1 < k) : RadialSquareBlueEdge k :=
  radialBandLeftBottomEdge k (j + 1) hj

/-- These are different edge occurrences; their target heights are
`2k−1` and `2k`. -/
theorem radialBandSpecial_edges_ne
    (k j : ℕ) (hj : j + 1 < k) :
    radialBandSpecialSouthEdge k j hj ≠
      radialBandSpecialNorthEdge k j hj := by
  intro heq
  have hheight := congrArg RadialSquareBlueEdge.targetV heq
  change 2 * (k - 1) + 1 = 2 * k at hheight
  omega

/-- Exact old endpoints of the two edited occurrences. -/
theorem radialBandSpecialSouth_target
    (k j : ℕ) (hj : j + 1 < k) :
    (radialBandSpecialSouthEdge k j hj).targetHalf =
      radialBandSpecialRight k j hj := by
  exact radialBandRightLowerEdge_target k j (k - 1)
    (by omega) (by omega)

theorem radialBandSpecialNorth_source
    (k j : ℕ) (hj : j + 1 < k) :
    (radialBandSpecialNorthEdge k j hj).sourceHalf =
      radialBandSpecialLeft k j hj := by
  rfl

/-- Change precisely the two endpoint slots described above. -/
noncomputable def radialSquareBlueSwitchAt
    (k j : ℕ) (hj : j + 1 < k) :
    EdgeOccurrenceGraph (RadialSquareHalf k) (RadialSquareBlueEdge k) := by
  classical
  exact {
    source := fun edge =>
      if edge = radialBandSpecialNorthEdge k j hj then
        radialBandSpecialRight k j hj else edge.sourceHalf
    target := fun edge =>
      if edge = radialBandSpecialSouthEdge k j hj then
        radialBandSpecialLeft k j hj else edge.targetHalf
  }

theorem radialSquareBlueSwitchAt_source_other
    (k j : ℕ) (hj : j + 1 < k)
    (edge : RadialSquareBlueEdge k)
    (hne : edge ≠ radialBandSpecialNorthEdge k j hj) :
    (radialSquareBlueSwitchAt k j hj).source edge =
      edge.sourceHalf := by
  simp [radialSquareBlueSwitchAt, hne]

theorem radialSquareBlueSwitchAt_target_other
    (k j : ℕ) (hj : j + 1 < k)
    (edge : RadialSquareBlueEdge k)
    (hne : edge ≠ radialBandSpecialSouthEdge k j hj) :
    (radialSquareBlueSwitchAt k j hj).target edge =
      edge.targetHalf := by
  simp [radialSquareBlueSwitchAt, hne]

/-- The south edge now ends at the old northeast name, while its
source remains unchanged. -/
theorem radialSquareBlueSwitchAt_south_endpoints
    (k j : ℕ) (hj : j + 1 < k) :
    (radialSquareBlueSwitchAt k j hj).source
        (radialBandSpecialSouthEdge k j hj) =
      (radialBandSpecialSouthEdge k j hj).sourceHalf ∧
    (radialSquareBlueSwitchAt k j hj).target
        (radialBandSpecialSouthEdge k j hj) =
      radialBandSpecialLeft k j hj := by
  constructor
  · apply radialSquareBlueSwitchAt_source_other
    exact radialBandSpecial_edges_ne k j hj
  · simp [radialSquareBlueSwitchAt]

/-- The north edge now begins at the old southwest name, while its
target remains unchanged. -/
theorem radialSquareBlueSwitchAt_north_endpoints
    (k j : ℕ) (hj : j + 1 < k) :
    (radialSquareBlueSwitchAt k j hj).source
        (radialBandSpecialNorthEdge k j hj) =
      radialBandSpecialRight k j hj ∧
    (radialSquareBlueSwitchAt k j hj).target
        (radialBandSpecialNorthEdge k j hj) =
      (radialBandSpecialNorthEdge k j hj).targetHalf := by
  constructor
  · simp [radialSquareBlueSwitchAt]
  · apply radialSquareBlueSwitchAt_target_other
    exact (radialBandSpecial_edges_ne k j hj).symm

end Undec.Core.Holant.Problem
