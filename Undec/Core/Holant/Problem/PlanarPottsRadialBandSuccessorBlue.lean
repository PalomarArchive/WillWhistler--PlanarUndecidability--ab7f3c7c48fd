module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBandSuccessorOrbit
public import Undec.Core.Holant.Problem.PlanarPottsRadialBandAdjacency

/-!
# Every displayed successor step is a blue edge

The cyclic slot permutation is compared with the actual typed
edge-occurrence graph, one of the six local transition forms at a
time. Orientation of a grid edge may run opposite to the chosen
cyclic order, so `radialSquareBlueAdjacent` accepts either direction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

private theorem adjacent_of_endpoints {k : ℕ}
    {first second : RadialSquareHalf k}
    (edge : RadialSquareBlueEdge k)
    (hsource : edge.sourceHalf = first)
    (htarget : edge.targetHalf = second) :
    radialSquareBlueAdjacent k first second := by
  simpa [hsource, htarget] using
    radialSquareBlueAdjacent_of_edge edge

private theorem radialBandSlotNext_adjacent_left
    (k j : ℕ) (hj : j < k) (position : Fin k) :
    radialSquareBlueAdjacent k
      (radialBandSlotHalf k j hj (0, position))
      (radialBandSlotHalf k j hj
        (radialBandSlotNext k (by omega) (0, position))) := by
  by_cases hnext : position.val + 1 < k
  · have hphysical := adjacent_of_endpoints
        (radialBandLeftDownInteriorEdge k j position.val hj hnext)
        (radialBandLeftDownInteriorEdge_source k j position.val
          hj hnext)
        (radialBandLeftDownInteriorEdge_target k j position.val
          hj hnext)
    simpa [radialBandSlotHalf, radialBandSlotNext, hnext,
      show position.val + 1 ≠ 0 by omega] using hphysical
  · have hlast : position.val = k - 1 := by
      have := position.isLt
      omega
    have hpos : position = ⟨k - 1, by omega⟩ := by
      apply Fin.ext
      exact hlast
    rw [hpos]
    obtain ⟨hsource, htarget⟩ :=
      radialBandLeftBottomEdge_endpoints k j hj
    have hphysical := adjacent_of_endpoints
      (radialBandLeftBottomEdge k j hj) hsource htarget
    simpa [radialBandSlotHalf, radialBandSlotNext,
      show ¬k - 1 + 1 < k by omega] using hphysical

private theorem radialBandSlotNext_adjacent_down
    (k j : ℕ) (hj : j < k) (position : Fin k) :
    radialSquareBlueAdjacent k
      (radialBandSlotHalf k j hj (2, position))
      (radialBandSlotHalf k j hj
        (radialBandSlotNext k (by omega) (2, position))) := by
  by_cases hzero : position.val = 0
  · have hpos : position = ⟨0, by omega⟩ :=
      Fin.ext hzero
    rw [hpos]
    obtain ⟨hsource, htarget⟩ :=
      radialBandLeftTopEdge_endpoints k j hj
    have hphysical := radialSquareBlueAdjacent_symm
      (adjacent_of_endpoints (radialBandLeftTopEdge k j hj)
        hsource htarget)
    simpa [radialBandSlotHalf, radialBandSlotNext] using hphysical
  · have hpositive : 0 < position.val := by omega
    obtain ⟨hsource, htarget⟩ :=
      radialBandLeftUpInteriorEdge_endpoints k j position.val
        hj hpositive position.isLt
    have hphysical := radialSquareBlueAdjacent_symm
      (adjacent_of_endpoints
        (radialBandLeftUpInteriorEdge k j position.val
          hj hpositive position.isLt) hsource htarget)
    simpa [radialBandSlotHalf, radialBandSlotNext,
      hzero] using hphysical

private theorem radialBandSlotNext_adjacent_up
    (k j : ℕ) (hj : j < k) (position : Fin k) :
    radialSquareBlueAdjacent k
      (radialBandSlotHalf k j hj (3, position))
      (radialBandSlotHalf k j hj
        (radialBandSlotNext k (by omega) (3, position))) := by
  by_cases hzero : position.val = 0
  · have hpos : position = ⟨0, by omega⟩ :=
      Fin.ext hzero
    rw [hpos]
    have hphysical := adjacent_of_endpoints
      (radialBandRightUpperEdge k j (k - 1) hj (by omega))
      (radialBandRightUpperEdge_source_bottom k j hj)
      (radialBandRightUpperEdge_target k j (k - 1)
        hj (by omega))
    simpa [radialBandSlotHalf, radialBandSlotNext] using hphysical
  · have hpositive : 0 < position.val := by omega
    have hprev : position.val - 1 < k := by omega
    have hnext : position.val - 1 + 1 < k := by omega
    have hphysical := adjacent_of_endpoints
      (radialBandRightUpperEdge k j (position.val - 1) hj hprev)
      (radialBandRightUpperEdge_source_middle k j
        (position.val - 1) hj hnext)
      (radialBandRightUpperEdge_target k j
        (position.val - 1) hj hprev)
    simpa [radialBandSlotHalf, radialBandSlotNext,
      hzero, show position.val - 1 + 1 = position.val by omega]
      using hphysical

private theorem radialBandSlotNext_adjacent_right
    (k j : ℕ) (hj : j < k) (position : Fin k) :
    radialSquareBlueAdjacent k
      (radialBandSlotHalf k j hj (1, position))
      (radialBandSlotHalf k j hj
        (radialBandSlotNext k (by omega) (1, position))) := by
  by_cases hzero : position.val = 0
  · have hpos : position = ⟨0, by omega⟩ :=
      Fin.ext hzero
    rw [hpos]
    have hphysical := radialSquareBlueAdjacent_symm
      (adjacent_of_endpoints
        (radialBandRightLowerEdge k j 0 hj (by omega))
        (radialBandRightLowerEdge_source_top k j hj)
        (radialBandRightLowerEdge_target k j 0 hj (by omega)))
    simpa [radialBandSlotHalf, radialBandSlotNext] using hphysical
  · have hpositive : 0 < position.val := by omega
    have hphysical := radialSquareBlueAdjacent_symm
      (adjacent_of_endpoints
        (radialBandRightLowerEdge k j position.val
          hj position.isLt)
        (radialBandRightLowerEdge_source_middle k j
          position.val hj hpositive position.isLt)
        (radialBandRightLowerEdge_target k j position.val
          hj position.isLt))
    simpa [radialBandSlotHalf, radialBandSlotNext,
      hzero] using hphysical

/-- Every step of the all-width cyclic slot successor follows an
actual blue grid edge occurrence, in one of its two directions. -/
theorem radialBandSlotNext_blue_adjacent
    (k j : ℕ) (hj : j < k) (slot : RadialBandSlot k) :
    radialSquareBlueAdjacent k
      (radialBandSlotHalf k j hj slot)
      (radialBandSlotHalf k j hj
        (radialBandSlotNext k (by omega) slot)) := by
  rcases slot with ⟨row, position⟩
  fin_cases row
  · exact radialBandSlotNext_adjacent_left k j hj position
  · exact radialBandSlotNext_adjacent_right k j hj position
  · exact radialBandSlotNext_adjacent_down k j hj position
  · exact radialBandSlotNext_adjacent_up k j hj position

end Undec.Core.Holant.Problem
