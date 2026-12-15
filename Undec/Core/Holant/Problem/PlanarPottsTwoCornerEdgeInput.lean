module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeConnected
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeColouring

/-!
# Certified planar two-corner edge insertion

Two distinct old corners may be joined by one edge when their rotation
targets belong to the same old face. The resulting numbered map is
connected, well formed, and has the same Euler characteristic. Its exact
three-colouring count imposes only the new endpoint inequality.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- A same-face edge insertion as an actual official planar Potts input. -/
def twoCornerPlanarPottsInput (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hdistinct : first ≠ second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    PlanarPottsInput := by
  refine ⟨twoCornerEdgeMapCode input.val first second, ?_⟩
  refine ⟨twoCornerEdgeMapCode_wellFormed input.val input.property.1
      first second, ?_, ?_, ?_⟩
  · exact Nat.lt_add_right 2 input.property.2.1
  · exact twoCornerEdgeMapCode_connected input.val input.property.1
      input.property.2.2.1 first second hdistinct
  · rw [twoCornerEdgeMapCode_eulerCharacteristic
      input.val input.property.1 first second hsame]
    exact input.property.2.2.2

@[simp]
theorem twoCornerPlanarPottsInput_dartCount
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hdistinct : first ≠ second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    (twoCornerPlanarPottsInput input first second hdistinct hsame).val.dartCount =
      input.val.dartCount + 2 := rfl

/-- The official planar count is the old count with precisely the new
endpoint inequality imposed; no multiplicity is introduced. -/
theorem planarThreeColouringCount_twoCorner
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hdistinct : first ≠ second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    planarThreeColouringCount
        (twoCornerPlanarPottsInput input first second hdistinct hsame) =
      ∑ old : Fin input.val.dartCount → Fin 3,
        if ProperThreeColouring input.val old ∧ old first ≠ old second
          then 1 else 0 := by
  classical
  unfold planarThreeColouringCount
  convert count_twoCornerEdge input.val input.property.1
    first second hdistinct using 1
  apply Finset.sum_congr rfl
  intro colour _
  by_cases h : ProperThreeColouring
      (twoCornerEdgeMapCode input.val first second) colour <;>
    simp [twoCornerPlanarPottsInput, h]

/-- If the two old vertices were already forced to differ, a certified
same-face edge insertion preserves the official count exactly. -/
theorem planarThreeColouringCount_twoCorner_of_forced
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hdistinct : first ≠ second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second))
    (hforced : ∀ old, ProperThreeColouring input.val old →
      old first ≠ old second) :
    planarThreeColouringCount
        (twoCornerPlanarPottsInput input first second hdistinct hsame) =
      planarThreeColouringCount input := by
  rw [planarThreeColouringCount_twoCorner]
  unfold planarThreeColouringCount
  apply Finset.sum_congr rfl
  intro old _
  by_cases hproper : ProperThreeColouring input.val old
  · simp [hproper, hforced old hproper]
  · simp [hproper]

end Undec.Core.Holant.Problem
