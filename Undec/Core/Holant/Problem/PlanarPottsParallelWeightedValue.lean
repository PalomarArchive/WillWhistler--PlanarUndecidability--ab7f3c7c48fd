module

public import Undec.Core.Holant.Problem.PlanarPottsParallelWeightedSum

/-!
# Weighted Potts spin sum for parallel thickening

An arbitrary colouring weight passes through the one-edge map writer.
The new edge contributes one local matrix factor; this is the step
needed to iterate over a fixed list of original edge occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped BigOperators

noncomputable def pottsDartWeightedValue
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    (input : PlanarPottsInput)
    (extra : (Fin input.val.dartCount → Fin q) → K) : K :=
  ∑ colour : Fin input.val.dartCount → Fin q,
    if ∀ dart, colour (input.val.rotation dart) = colour dart then
      (∏ dart ∈ planarPottsEdgeRepresentatives input.val,
        pottsPointMatrix v (colour dart)
          (colour (input.val.pairing dart))) * extra colour
    else 0

theorem pottsDartWeightedValue_one
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    (input : PlanarPottsInput) :
    pottsDartWeightedValue K q v input (fun _ => 1) =
      planarPottsQPointValue K q v input := by
  rw [planarPottsQPointValue_eq_dartSpinSum]
  unfold pottsDartWeightedValue
  simp

/-- The weighted scalar identity for one canonical public parallel
insertion, valid even when the original selected edge is a loop. -/
theorem pottsDartWeightedValue_parallelInsert
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (extra : (Fin
      (parallelInsertPlanarPottsInput input site).val.dartCount → Fin q) → K) :
    pottsDartWeightedValue K q v
        (parallelInsertPlanarPottsInput input site) extra =
      pottsDartWeightedValue K q v input
        (fun old =>
          pottsPointMatrix v (old site) (old (input.val.pairing site)) *
            extra (extendParallelColour input.val site
              (parallelSecondCorner input.val input.property.1 site) old)) := by
  let second := parallelSecondCorner input.val input.property.1 site
  unfold pottsDartWeightedValue
  change (∑ colour : Fin (input.val.dartCount + 2) → Fin q,
      if ∀ dart : Fin (input.val.dartCount + 2), colour
          (twoCornerEdgeRotation input.val site second dart) =
            colour dart then
        (∏ dart ∈ planarPottsEdgeRepresentatives
            (twoCornerEdgeMapCode input.val site second),
          pottsPointMatrix v (colour dart)
            (colour ((twoCornerEdgeMapCode input.val site second).pairing dart))) *
          extra colour
      else 0) = _
  classical
  have htransport := parallelCompatibleSum K q input.val
    input.property.1 site second
    (fun colour =>
      (∏ dart ∈ planarPottsEdgeRepresentatives
          (twoCornerEdgeMapCode input.val site second),
        pottsPointMatrix v (colour dart)
          (colour ((twoCornerEdgeMapCode input.val site second).pairing dart))) *
        extra colour)
  have htransport' :
      (∑ colour : Fin (input.val.dartCount + 2) → Fin q,
        if ∀ dart : Fin (input.val.dartCount + 2),
            colour (twoCornerEdgeRotation input.val site second dart) =
              colour dart then
          (∏ dart ∈ planarPottsEdgeRepresentatives
              (twoCornerEdgeMapCode input.val site second),
            pottsPointMatrix v (colour dart)
              (colour ((twoCornerEdgeMapCode input.val site second).pairing dart))) *
            extra colour
        else 0) =
      ∑ old : Fin input.val.dartCount → Fin q,
        if ∀ dart, old (input.val.rotation dart) = old dart then
          (∏ dart ∈ planarPottsEdgeRepresentatives
              (twoCornerEdgeMapCode input.val site second),
            pottsPointMatrix v
              (extendParallelColour input.val site second old dart)
              (extendParallelColour input.val site second old
                ((twoCornerEdgeMapCode input.val site second).pairing dart))) *
            extra (extendParallelColour input.val site second old)
        else 0 := by
          refine Eq.trans ?_ htransport
          apply Finset.sum_congr rfl
          intro colour _
          by_cases h : ∀ dart : Fin (input.val.dartCount + 2),
              colour (twoCornerEdgeRotation input.val site second dart) =
                colour dart
          · simp [h, twoCornerEdgeMapCode]
          · simp [h, twoCornerEdgeMapCode]
  rw [htransport']
  apply Finset.sum_congr rfl
  intro old _
  by_cases hrot : ∀ dart, old (input.val.rotation dart) = old dart
  · rw [ite_eq_left hrot, ite_eq_left hrot]
    have hweight := parallelInsert_edgeWeightProduct K q v
      input.val site second old
    have hsecond : old second = old (input.val.pairing site) := by
      rw [← parallelSecondCorner_rotation input.val input.property.1 site]
      exact (hrot second).symm
    rw [hweight, hsecond]
    ring
  · simp [hrot]

end Undec.Core.Holant.Problem
