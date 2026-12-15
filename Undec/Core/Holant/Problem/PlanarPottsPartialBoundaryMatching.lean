module

public import Undec.Core.Holant.Problem.PlanarPottsPartialBoundaryRank
public import Undec.Core.Holant.Source.TwoCrossMatchingOrbit
public import Undec.Core.Holant.Source.PermutationOrbitProductIdentity

/-!
# The selected radial port-matching model

The source rotation joins a left port to the next dart's right port.
At each source edge, the blue phase either pairs the two ports of each
dart or crosses to the paired dart. This finite two-matching model has
`k` independent layers. The physical radial graph must still be shown
to contract to this model along its red and chosen blue paths.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- Alternating red/blue port matchings for a selected source edge set. -/
noncomputable def planarPottsSelectedPortSystem
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) (k : ℕ) :
    PermutationSystem
      (((Fin input.val.dartCount × Fin k) ⊕
        (Fin input.val.dartCount × Fin k))) :=
  TwoCrossMatching.system
    (prodIdentity (β := Fin k)
      (input.val.rotationPermutation input.property.1))
    (prodIdentity (β := Fin k)
      (planarPottsPartialPairing input.val input.property.1 selected))

/-- The two cross matchings have one component per source boundary
orbit and per width layer. -/
theorem planarPottsSelectedPortSystem_componentCount
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) (k : ℕ) :
    (planarPottsSelectedPortSystem input selected k).componentCount =
      k * orbitCount
        (input.val.rotationPermutation input.property.1 *
          planarPottsPartialPairing input.val input.property.1 selected) := by
  let red := input.val.rotationPermutation input.property.1
  let blue := planarPottsPartialPairing input.val input.property.1 selected
  let redK := prodIdentity (β := Fin k) red
  let blueK := prodIdentity (β := Fin k) blue
  have hblueInvolution : blue * blue = 1 :=
    partialInvolution_mul_self _ _ _ _
  have hblueKInvolution : blueK * blueK = 1 := by
    apply Equiv.ext
    rintro ⟨dart, index⟩
    apply Prod.ext
    · change blue (blue dart) = dart
      have h := congrArg (fun p : Equiv.Perm _ => p dart) hblueInvolution
      simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h
    · rfl
  have hproduct : redK * blueK =
      prodIdentity (β := Fin k) (red * blue) := by
    apply Equiv.ext
    rintro ⟨dart, index⟩
    apply Prod.ext <;> rfl
  change (TwoCrossMatching.system redK blueK).componentCount =
    k * orbitCount (red * blue)
  rw [TwoCrossMatching.componentCount_eq_orbitCount_red_mul_blue
    redK blueK hblueKInvolution, hproduct,
    orbitCount_prodCongr_one]
  simp [Fintype.card_fin, Nat.mul_comm]

end Undec.Core.Holant.Problem
