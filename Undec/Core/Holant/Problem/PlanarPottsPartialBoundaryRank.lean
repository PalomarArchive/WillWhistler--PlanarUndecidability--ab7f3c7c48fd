module

public import Undec.Core.Holant.Problem.PlanarPottsPartialBoundaryComponents
public import Undec.Core.Holant.Problem.PlanarPottsSubsetGraphicRank
public import Undec.Core.Holant.Source.MapEulerBound

/-!
# Planar selected-edge boundary count

The partial pairing of a selected source edge set has boundary orbit
count `2c(A) - V + |A|`. This is the Euler form of Vertigan's
selected-circuit exponent. The theorem applies to every nonempty
connected plane map code, including loops, bridges and parallel edges.
It concerns the source permutation; the physical radial selected-cycle
identification is a separate theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- The full source rotation/pairing system has Euler equality. -/
theorem planarPottsFullEulerOrbitEquality
    (input : PlanarPottsInput) :
    let code := input.val
    let hwell := input.property.1
    (orbitCount (code.rotationPermutation hwell) : ℤ) +
        (orbitCount
          (code.rotationPermutation hwell *
            code.pairingPermutation hwell) : ℤ) -
        ((code.pairingPermutation hwell).support.card / 2 : ℕ) =
      2 * ((eulerComponentSystem
        (code.rotationPermutation hwell)
        (code.pairingPermutation hwell)).componentCount : ℤ) := by
  dsimp only
  let code := input.val
  let hwell := input.property.1
  have hcount : code.componentCount = 1 :=
    code.componentCount_eq_one_of_connected
      input.property.2.2.1 input.property.2.1
  have heuler : code.eulerCharacteristic = 2 :=
    input.property.2.2.2
  have hsource :
      (orbitCount (code.rotationPermutation hwell) : ℤ) +
          (orbitCount
            (code.rotationPermutation hwell *
              code.pairingPermutation hwell) : ℤ) -
          ((code.pairingPermutation hwell).support.card / 2 : ℕ) =
        code.eulerCharacteristic := by
    rw [MapCode.eulerCharacteristic,
      code.vertexCount_eq_orbitCount hwell,
      code.faceCount_eq_orbitCount hwell,
      code.facePermutation_eq_rotation_mul_pairing hwell,
      code.pairingPermutation_support_half_eq_edgeCount hwell]
  calc
    _ = code.eulerCharacteristic := hsource
    _ = 2 := heuler
    _ = 2 * ((eulerComponentSystem
        (code.rotationPermutation hwell)
        (code.pairingPermutation hwell)).componentCount : ℤ) := by
      rw [code.eulerComponentSystem_eq_componentPermutationSystem hwell,
        code.componentPermutationSystem_componentCount hwell, hcount]
      norm_num

/-- Boundary cycles of a selected source edge set satisfy the exact
Euler/rank identity. It uses the same selected component count as the
Fortuin–Kasteleyn expansion. -/
theorem planarPottsPartialBoundaryOrbitCount
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (hselected : selected ⊆
      planarPottsEdgeRepresentatives input.val) :
    let code := input.val
    let hwell := input.property.1
    (orbitCount
      (code.rotationPermutation hwell *
        planarPottsPartialPairing code hwell selected) : ℤ) +
      (code.vertexCount : ℤ) =
        2 * (planarPottsSubsetComponentCount input selected : ℤ) +
          (selected.card : ℤ) := by
  dsimp only
  let code := input.val
  let hwell := input.property.1
  let rotation := code.rotationPermutation hwell
  let full := code.pairingPermutation hwell
  have hfull := planarPottsFullEulerOrbitEquality input
  have hpartial :=
    eulerOrbitEquality_partialInvolution
      rotation full
      (code.pairingPermutation_mul_self hwell)
      (code.pairingPermutation_ne hwell)
      (planarPottsSelectedDarts code selected)
      (planarPottsSelectedDarts_pair_stable code hwell selected)
      hfull
  change
    (orbitCount rotation : ℤ) +
        (orbitCount (rotation *
          planarPottsPartialPairing code hwell selected) : ℤ) -
        ((planarPottsSelectedDarts code selected).card / 2 : ℕ) =
      2 * ((planarPottsPartialSystem input selected).componentCount : ℤ)
    at hpartial
  have hcard :=
    planarPottsSelectedDarts_card code hwell selected hselected
  have hcomponents :=
    planarPottsSubsetComponentCount_eq_partialSystem input selected
  have hvertices := code.vertexCount_eq_orbitCount hwell
  rw [hcard, ← hcomponents] at hpartial
  rw [hvertices]
  change
    (orbitCount
      (rotation * planarPottsPartialPairing code hwell selected) : ℤ) +
      (orbitCount rotation : ℤ) =
        2 * (planarPottsSubsetComponentCount input selected : ℤ) +
          (selected.card : ℤ)
  omega

/-- Vertigan's exponent in its public intrinsic graphic-rank form. -/
theorem planarPottsPartialBoundaryOrbitCount_rank
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (hselected : selected ⊆
      planarPottsEdgeRepresentatives input.val) :
    (orbitCount
      (input.val.rotationPermutation input.property.1 *
        planarPottsPartialPairing input.val input.property.1 selected) : ℤ) =
      (input.val.vertexCount : ℤ) -
        2 * (planarPottsSubsetGraphicRank input selected : ℤ) +
        (selected.card : ℤ) := by
  have hboundary :=
    planarPottsPartialBoundaryOrbitCount input selected hselected
  have hrank :=
    planarPottsSubsetGraphicRank_add_componentCount input selected
  have hrankInt :
      (planarPottsSubsetGraphicRank input selected : ℤ) +
        (planarPottsSubsetComponentCount input selected : ℤ) =
          (input.val.vertexCount : ℤ) := by
    exact_mod_cast hrank
  omega

end Undec.Core.Holant.Problem
