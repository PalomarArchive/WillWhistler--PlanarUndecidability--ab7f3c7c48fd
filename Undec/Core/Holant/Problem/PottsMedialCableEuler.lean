module

public import Undec.Core.Holant.Problem.PottsMedialCableConnectivity
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount
public import Undec.Core.Holant.Source.MapGeneratedComponents
public import Mathlib.Tactic

/-!
# Euler characteristic of the physical medial cable

The site/turn permutation system has one component, one site orbit
per source edge, one turn orbit per source dart and strand, and the
face count from the explicit boundary/lens decomposition. Its
componentwise Euler characteristic is exactly two at every positive
width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- Every cable port is in the one component inherited from the
connected source map. -/
theorem cableSiteSystem_componentCount_eq_one
    (code : MapCode) (hplane : code.IsPlane)
    (u : ℕ) (hu : 0 < u) :
    (cableSiteSystem code hplane.1 u).componentCount = 1 := by
  classical
  let system := cableSiteSystem code hplane.1 u
  letI : Fintype system.ComponentQuotient := Fintype.ofFinite _
  change Nat.card system.ComponentQuotient = 1
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_eq_one_iff.mpr
  let first : CablePort code u :=
    ((⟨0, hplane.2.1⟩, false), ⟨0, hu⟩)
  refine ⟨(⟦first⟧ : system.ComponentQuotient), ?_⟩
  intro orbit
  induction orbit using Quotient.inductionOn with
  | _ port =>
      exact Quotient.sound
        (cableSiteSystem_connected_of_source code hplane
          u hu port first)

/-- Physical cable subdivision preserves the source map's Euler
characteristic. The `n` extra strands contribute `D*n` extra edges
and exactly `D*n` lens faces. -/
theorem cableSiteSystem_euler_eq_two
    (code : MapCode) (hplane : code.IsPlane) (n : ℕ) :
    (orbitCount (cableSiteSystem code hplane.1 (n + 1)).left : ℤ) -
      (code.dartCount * (n + 1) : ℤ) +
      (orbitCount
        ((cableSiteSystem code hplane.1 (n + 1)).left *
          (cableSiteSystem code hplane.1 (n + 1)).right) : ℤ) = 2 := by
  have hsite := cableSiteRotation_orbitCount code hplane.1
    (n + 1) (by omega)
  have hface := cableFaceRotation_orbitCount code hplane.1 n
  rw [cableFaceRotation_eq_site_turn] at hface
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
    (orbitCount (cableSiteRotation code hplane.1 (n + 1)) : ℤ) -
      (code.dartCount * (n + 1) : ℤ) +
      (orbitCount
        (cableSiteRotation code hplane.1 (n + 1) *
          cableTurnRotation code hplane.1 (n + 1)) : ℤ) = 2
  have hmul : (code.dartCount : ℤ) * ((n : ℤ) + 1) =
      (code.dartCount : ℤ) * (n : ℤ) +
        (code.dartCount : ℤ) := by ring
  omega

end Undec.Core.Holant.Problem.PottsMedial
