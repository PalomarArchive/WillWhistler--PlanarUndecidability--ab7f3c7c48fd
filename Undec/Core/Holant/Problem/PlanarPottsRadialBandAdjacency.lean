module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBandRails

/-!
# Blue adjacency along a radial band's left rail

The first non-boundary edge in the explicit band cycle goes from
left-rail point `t` to the southwest middle half at height `t+1`.
Its target is interior because `t+1<k`; this supplies the exact
boundary decision used by the blue edge-occurrence graph.

The endpoint certificate is intentionally local. The top, bottom,
and right-rail cases can be added against the same typed graph before
assembling the full length-`4k` cycle.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The blue edge from left rail `t` to the next southwest middle
half, away from the bottom boundary. -/
def radialBandLeftDownInteriorEdge
    (k j t : ℕ) (hj : j < k) (ht : t + 1 < k) :
    RadialSquareBlueEdge k where
  source := (radialBandLeft k j t hj (by omega)).vertex
  targetV := 2 * (t + 1)
  targetU_bound := by
    change 2 * j + 1 ≤ 2 * k
    omega
  targetV_bound := by omega
  diagonal := by
    left
    change 2 * t + 1 + 1 = 2 * (t + 1)
    omega

/-- The numbered source half is exactly the displayed rail point. -/
theorem radialBandLeftDownInteriorEdge_source
    (k j t : ℕ) (hj : j < k) (ht : t + 1 < k) :
    (radialBandLeftDownInteriorEdge k j t hj ht).sourceHalf =
      radialBandLeft k j t hj (by omega) := by
  rfl

/-- The target boundary test is false at this interior middle point. -/
theorem radialBandLeftDownInteriorEdge_target_interior
    (k j t : ℕ) (_hj : j < k) (ht : t + 1 < k) :
    ¬radialSquareBoundary k (2 * j + 1) (2 * (t + 1)) := by
  unfold radialSquareBoundary
  omega

/-- The edge target is exactly the southwest middle half. -/
theorem radialBandLeftDownInteriorEdge_target
    (k j t : ℕ) (hj : j < k) (ht : t + 1 < k) :
    (radialBandLeftDownInteriorEdge k j t hj ht).targetHalf =
      radialBandMiddleSouthwest k j (t + 1) hj (by omega) ht := by
  apply RadialSquareHalf.ext
  · apply RadialSquareVertex.ext <;>
      simp [RadialSquareBlueEdge.targetHalf,
        RadialSquareBlueEdge.targetVertex,
        radialBandLeftDownInteriorEdge,
        radialBandMiddleSouthwest, radialBandLeft]
  · simp [RadialSquareBlueEdge.targetHalf,
      radialBandLeftDownInteriorEdge, radialBandLeft,
      radialBandMiddleSouthwest,
      radialBandLeftDownInteriorEdge_target_interior k j t hj ht]

/-- The other blue edge at left rail `t` goes to the southwest
middle half at the same height, when `t>0`. -/
def radialBandLeftUpInteriorEdge
    (k j t : ℕ) (hj : j < k) (_ht0 : 0 < t) (ht : t < k) :
    RadialSquareBlueEdge k where
  source := (radialBandLeft k j t hj ht).vertex
  targetV := 2 * t
  targetU_bound := by
    change 2 * j + 1 ≤ 2 * k
    omega
  targetV_bound := by omega
  diagonal := by right; rfl

theorem radialBandLeftUpInteriorEdge_endpoints
    (k j t : ℕ) (hj : j < k) (ht0 : 0 < t) (ht : t < k) :
    (radialBandLeftUpInteriorEdge k j t hj ht0 ht).sourceHalf =
      radialBandLeft k j t hj ht ∧
    (radialBandLeftUpInteriorEdge k j t hj ht0 ht).targetHalf =
      radialBandMiddleSouthwest k j t hj ht0 ht := by
  constructor
  · rfl
  · apply RadialSquareHalf.ext
    · apply RadialSquareVertex.ext <;>
        simp [RadialSquareBlueEdge.targetHalf,
          RadialSquareBlueEdge.targetVertex,
          radialBandLeftUpInteriorEdge,
          radialBandMiddleSouthwest, radialBandLeft]
    · have hnot : ¬radialSquareBoundary k (2 * j + 1) (2 * t) := by
        unfold radialSquareBoundary
        omega
      simp [RadialSquareBlueEdge.targetHalf,
        radialBandLeftUpInteriorEdge, radialBandLeft,
        radialBandMiddleSouthwest, hnot]

/-- The first left-rail vertex meets the top boundary vertex. -/
def radialBandLeftTopEdge (k j : ℕ) (hj : j < k) :
    RadialSquareBlueEdge k where
  source := (radialBandLeft k j 0 hj (by omega)).vertex
  targetV := 0
  targetU_bound := by
    change 2 * j + 1 ≤ 2 * k
    omega
  targetV_bound := by omega
  diagonal := by
    right
    rfl

theorem radialBandLeftTopEdge_endpoints (k j : ℕ) (hj : j < k) :
    (radialBandLeftTopEdge k j hj).sourceHalf =
      radialBandLeft k j 0 hj (by omega) ∧
    (radialBandLeftTopEdge k j hj).targetHalf =
      radialBandTop k j hj := by
  constructor
  · rfl
  · apply RadialSquareHalf.ext
    · apply RadialSquareVertex.ext <;>
        simp [RadialSquareBlueEdge.targetHalf,
          RadialSquareBlueEdge.targetVertex,
          radialBandLeftTopEdge, radialBandLeft,
          radialBandTop]
    · simp [RadialSquareBlueEdge.targetHalf,
        radialBandLeftTopEdge, radialBandLeft,
        radialBandTop, radialSquareBoundary]

/-- The last left-rail vertex meets the bottom boundary vertex. -/
def radialBandLeftBottomEdge (k j : ℕ) (hj : j < k) :
    RadialSquareBlueEdge k where
  source := (radialBandLeft k j (k - 1) hj (by omega)).vertex
  targetV := 2 * k
  targetU_bound := by
    change 2 * j + 1 ≤ 2 * k
    omega
  targetV_bound := by omega
  diagonal := by
    left
    change 2 * (k - 1) + 1 + 1 = 2 * k
    omega

theorem radialBandLeftBottomEdge_endpoints (k j : ℕ) (hj : j < k) :
    (radialBandLeftBottomEdge k j hj).sourceHalf =
      radialBandLeft k j (k - 1) hj (by omega) ∧
    (radialBandLeftBottomEdge k j hj).targetHalf =
      radialBandBottom k j hj := by
  constructor
  · rfl
  · apply RadialSquareHalf.ext
    · apply RadialSquareVertex.ext <;>
        simp [RadialSquareBlueEdge.targetHalf,
          RadialSquareBlueEdge.targetVertex,
          radialBandLeftBottomEdge, radialBandLeft,
          radialBandBottom]
    · simp [RadialSquareBlueEdge.targetHalf,
        radialBandLeftBottomEdge, radialBandLeft,
        radialBandBottom, radialSquareBoundary]

/-- The right rail is on the square boundary exactly in the last
band. Its odd height excludes the horizontal sides. -/
theorem radialBandRight_boundary_iff
    (k j t : ℕ) (hj : j < k) (ht : t < k) :
    radialSquareBoundary k (2 * j + 2) (2 * t + 1) ↔
      j + 1 = k := by
  unfold radialSquareBoundary
  omega

/-- Any blue edge with the right rail's target coordinates arrives
at the displayed split half, including the last-band boundary case. -/
theorem radialBandRight_targetHalf_of_coords
    {k j t : ℕ} (hj : j < k) (ht : t < k)
    (edge : RadialSquareBlueEdge k)
    (hu : edge.source.u = 2 * j + 1)
    (hv : edge.targetV = 2 * t + 1) :
    edge.targetHalf = radialBandRight k j t hj ht := by
  apply RadialSquareHalf.ext
  · apply RadialSquareVertex.ext
    · change edge.source.u + 1 = 2 * j + 2
      omega
    · exact hv
  · change (if radialSquareBoundary k
        (edge.source.u + 1) edge.targetV then false else true) =
      (if j + 1 = k then false else true)
    rw [hu, hv]
    by_cases hlast : j + 1 = k
    · simp [(radialBandRight_boundary_iff k j t hj ht).mpr hlast,
        hlast]
    · have hnot : ¬radialSquareBoundary k
          (2 * j + 1 + 1) (2 * t + 1) := by
        unfold radialSquareBoundary
        omega
      simp [hnot, hlast]

/-- From the lower middle point at height `2t` to right rail `t`.
At `t=0` this starts at the top boundary. -/
def radialBandRightLowerEdge
    (k j t : ℕ) (hj : j < k) (ht : t < k) :
    RadialSquareBlueEdge k where
  source := ⟨2 * j + 1, 2 * t, by omega, by omega, by omega⟩
  targetV := 2 * t + 1
  targetU_bound := by
    change 2 * j + 1 + 1 ≤ 2 * k
    omega
  targetV_bound := by omega
  diagonal := by left; rfl

/-- From the upper middle point at height `2(t+1)` to right rail
`t`. At `t=k−1` this starts at the bottom boundary. -/
def radialBandRightUpperEdge
    (k j t : ℕ) (hj : j < k) (ht : t < k) :
    RadialSquareBlueEdge k where
  source := ⟨2 * j + 1, 2 * (t + 1), by omega, by omega,
    by omega⟩
  targetV := 2 * t + 1
  targetU_bound := by
    change 2 * j + 1 + 1 ≤ 2 * k
    omega
  targetV_bound := by omega
  diagonal := by
    right
    change 2 * t + 1 + 1 = 2 * (t + 1)
    omega

theorem radialBandRightLowerEdge_target
    (k j t : ℕ) (hj : j < k) (ht : t < k) :
    (radialBandRightLowerEdge k j t hj ht).targetHalf =
      radialBandRight k j t hj ht := by
  apply radialBandRight_targetHalf_of_coords hj ht
  · rfl
  · rfl

theorem radialBandRightUpperEdge_target
    (k j t : ℕ) (hj : j < k) (ht : t < k) :
    (radialBandRightUpperEdge k j t hj ht).targetHalf =
      radialBandRight k j t hj ht := by
  apply radialBandRight_targetHalf_of_coords hj ht
  · rfl
  · rfl

theorem radialBandRightLowerEdge_source_top
    (k j : ℕ) (hj : j < k) :
    (radialBandRightLowerEdge k j 0 hj (by omega)).sourceHalf =
      radialBandTop k j hj := by
  apply RadialSquareHalf.ext
  · apply RadialSquareVertex.ext <;>
      simp [RadialSquareBlueEdge.sourceHalf,
        radialBandRightLowerEdge, radialBandTop]
  · rfl

theorem radialBandRightLowerEdge_source_middle
    (k j t : ℕ) (hj : j < k) (ht0 : 0 < t) (ht : t < k) :
    (radialBandRightLowerEdge k j t hj ht).sourceHalf =
      radialBandMiddleNortheast k j t hj ht0 ht := by
  apply RadialSquareHalf.ext
  · apply RadialSquareVertex.ext <;>
      simp [RadialSquareBlueEdge.sourceHalf,
        radialBandRightLowerEdge, radialBandMiddleNortheast]
  · rfl

theorem radialBandRightUpperEdge_source_bottom
    (k j : ℕ) (hj : j < k) :
    (radialBandRightUpperEdge k j (k - 1) hj (by omega)).sourceHalf =
      radialBandBottom k j hj := by
  apply RadialSquareHalf.ext
  · apply RadialSquareVertex.ext <;>
      simp [RadialSquareBlueEdge.sourceHalf,
        radialBandRightUpperEdge, radialBandBottom]; omega
  · rfl

theorem radialBandRightUpperEdge_source_middle
    (k j t : ℕ) (hj : j < k) (ht : t + 1 < k) :
    (radialBandRightUpperEdge k j t hj (by omega)).sourceHalf =
      radialBandMiddleNortheast k j (t + 1) hj (by omega) ht := by
  apply RadialSquareHalf.ext
  · apply RadialSquareVertex.ext <;>
      simp [RadialSquareBlueEdge.sourceHalf,
        radialBandRightUpperEdge, radialBandMiddleNortheast]
  · rfl

end Undec.Core.Holant.Problem
