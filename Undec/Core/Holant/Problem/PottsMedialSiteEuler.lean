module

public import Undec.Core.Holant.Problem.PottsMedialSiteConnectivity
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount
public import Undec.Core.Holant.Source.MapGeneratedComponents
public import Mathlib.Tactic

/-!
# The medial site's planar Euler equation

For a connected source plane map, the unsplit medial site system has
one vertex per source edge, one edge per source dart, and face cycles
indexed by the source faces and vertices. Its connected Euler
characteristic is therefore two.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- The unsplit medial site system has one component when the source
map is connected and nonempty. -/
theorem siteSystem_componentCount_eq_one
    (code : MapCode) (hplane : code.IsPlane) :
    (siteSystem code hplane.1).componentCount = 1 := by
  classical
  let system := siteSystem code hplane.1
  letI : Fintype system.ComponentQuotient := Fintype.ofFinite _
  change Nat.card system.ComponentQuotient = 1
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_eq_one_iff.mpr
  let first : Fin code.dartCount := ⟨0, hplane.2.1⟩
  refine ⟨(⟦(first, false)⟧ : system.ComponentQuotient), ?_⟩
  intro orbit
  induction orbit using Quotient.inductionOn with
  | _ port =>
      exact Quotient.sound
        (siteSystem_connected_of_source code hplane port
          (first, false))

/-- The site graph's Euler characteristic is exactly two. The
edge count here is `code.dartCount`: the four ports per source edge
are paired into two medial edges. -/
theorem siteSystem_euler_eq_two
    (code : MapCode) (hplane : code.IsPlane) :
    (orbitCount (siteSystem code hplane.1).left : ℤ) -
      (code.dartCount : ℤ) +
      (orbitCount
        ((siteSystem code hplane.1).left *
          (siteSystem code hplane.1).right) : ℤ) = 2 := by
  have hvertex := siteRotation_orbitCount_eq_edgeCount
    code hplane.1
  have hface := faceOrbitCount
    (code.rotationPermutation hplane.1)
    (code.pairingPermutation hplane.1)
    hplane.1.2.1
  have hsourceVertex := code.vertexCount_eq_orbitCount hplane.1
  have hsourceFace := code.faceCount_eq_orbitCount hplane.1
  have hfacePermutation :
      code.facePermutation hplane.1 =
        code.rotationPermutation hplane.1 *
          code.pairingPermutation hplane.1 := by
    ext dart
    rfl
  rw [hfacePermutation] at hsourceFace
  have hdarts := MapCode.dartCount_eq_two_mul_edgeCount
    code hplane.1
  have heuler := hplane.2.2.2
  change (code.vertexCount : ℤ) + (code.faceCount : ℤ) -
      (code.edgeCount : ℤ) = 2 at heuler
  change
    (orbitCount
      (siteRotation (code.pairingPermutation hplane.1)
        hplane.1.2.1) : ℤ) -
      (code.dartCount : ℤ) +
      (orbitCount
        (siteRotation (code.pairingPermutation hplane.1)
          hplane.1.2.1 *
          wirePairing (code.rotationPermutation hplane.1)) : ℤ) = 2
  omega

end Undec.Core.Holant.Problem.PottsMedial
