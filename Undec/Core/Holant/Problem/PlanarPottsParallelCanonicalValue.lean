module

public import Undec.Core.Holant.Problem.PlanarPottsParallelScalarStep

/-!
# Scalar effect at the canonical parallel corner

The second insertion corner rotates directly to the original partner.
Thus rotation compatibility identifies the new edge's second spin
with the old selected edge's second spin.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical BigOperators

theorem planarPottsQPointValue_parallelInsert
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    planarPottsQPointValue K q v
        (parallelInsertPlanarPottsInput input site) =
      ∑ colour : Fin input.val.dartCount → Fin q,
        if ∀ dart,
            colour (input.val.rotation dart) = colour dart then
          (∏ dart ∈ planarPottsEdgeRepresentatives input.val,
            pottsPointMatrix v (colour dart)
              (colour (input.val.pairing dart))) *
            pottsPointMatrix v
              (colour site) (colour (input.val.pairing site))
        else 0 := by
  let second := parallelSecondCorner input.val input.property.1 site
  have hstep := planarPottsQPointValue_twoCornerEdge K q v input
    (parallelInsertPlanarPottsInput input site) site second rfl
  rw [hstep]
  apply Finset.sum_congr rfl
  intro colour _
  by_cases hrot : ∀ dart,
      colour (input.val.rotation dart) = colour dart
  · rw [ite_eq_left hrot, ite_eq_left hrot]
    have hsecond : colour second = colour (input.val.pairing site) := by
      rw [← parallelSecondCorner_rotation input.val input.property.1 site]
      exact (hrot second).symm
    rw [hsecond]
  · simp [hrot]

end Undec.Core.Holant.Problem
