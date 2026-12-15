module

public import Undec.Core.Holant.Problem.PlanarPottsAnchor
public import Undec.Core.Holant.Source.MapPermutations
public import Undec.Core.Holant.Source.PermutationInvariantColouring

/-!
# The named Potts count as vertex-orbit colourings

The public hardness anchor numbers darts. A proper colouring is
rotation-invariant, so it assigns one of three colours to each orbit
of the vertex permutation. This statement gives the exact semantic
interface needed by a later map-to-incidence-code construction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical BigOperators

/-- Proper three-colourings of the named plane map are ordinary spins
on its vertex orbits, constrained by the paired graph edges. -/
theorem planarThreeColouringCount_eq_vertexOrbitSum
    (input : PlanarPottsInput) :
    planarThreeColouringCount input =
      ∑ spin : Permutation.OrbitQuotient
          (input.val.rotationPermutation input.property.1) → Fin 3,
        if ∀ dart : Fin input.val.dartCount,
            spin ⟦input.val.pairing dart⟧ ≠ spin ⟦dart⟧
          then 1 else 0 := by
  classical
  let rotation :=
    input.val.rotationPermutation input.property.1
  calc
    planarThreeColouringCount input =
        ∑ colour : Fin input.val.dartCount → Fin 3,
          if ∀ dart, colour (rotation dart) = colour dart then
            (if ∀ dart, colour (input.val.pairing dart) ≠ colour dart
              then 1 else 0)
          else 0 := by
      unfold planarThreeColouringCount
      apply Finset.sum_congr rfl
      intro colour _
      by_cases hrotation :
          ∀ dart, colour (input.val.rotation dart) = colour dart
      · simp [ProperThreeColouring, rotation, hrotation]
      · simp [ProperThreeColouring, rotation, hrotation]
    _ = _ := by
      simpa using (Permutation.sum_invariant_eq_sum_orbits
        (β := Fin 3) rotation
        (fun colour =>
          if ∀ dart, colour (input.val.pairing dart) ≠ colour dart
            then (1 : ℕ) else 0))

end Undec.Core.Holant.Problem
