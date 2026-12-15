module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenCompactBackward

/-!
# Exact selected-circuit count in the compact radial map

The canonical E5 compact selection contains all red edges and one
alternating blue phase per source-edge tile. Its selected components
are counted by the partial source boundary permutation. The Euler
form uses intrinsic graphic rank and applies to loops and bridges.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open scoped Classical

noncomputable def radialE5VerticalRepresentatives
    (source : PlanarPottsInput)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    Finset (RadialEdgeRepresentative source.val) :=
  verticalTiles.image
    (radialRepresentativeNumbering source.val source.property.1).symm

theorem radialE5VerticalRepresentatives_mem_iff
    (source : PlanarPottsInput)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (tile : RadialEdgeRepresentative source.val) :
    tile ∈ radialE5VerticalRepresentatives source verticalTiles ↔
      radialRepresentativeNumbering source.val source.property.1 tile ∈
        verticalTiles := by
  simp only [radialE5VerticalRepresentatives, Finset.mem_image]
  constructor
  · rintro ⟨number, hmem, hnumber⟩
    have hnumber' := congrArg
      (radialRepresentativeNumbering source.val source.property.1) hnumber
    rw [(radialRepresentativeNumbering
      source.val source.property.1).apply_symm_apply] at hnumber'
    exact hnumber' ▸ hmem
  · intro hmem
    exact ⟨radialRepresentativeNumbering
      source.val source.property.1 tile, hmem,
        (radialRepresentativeNumbering
          source.val source.property.1).symm_apply_apply tile⟩

theorem radialE5CompactPhase_eq_verticalRepresentatives
    (source : PlanarPottsInput)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    radialE5CompactPhase source verticalTiles =
      (fun tile => decide (tile ∈
        radialE5VerticalRepresentatives source verticalTiles)) := by
  funext tile
  by_cases hmem : radialRepresentativeNumbering
      source.val source.property.1 tile ∈ verticalTiles
  · have hmem' := (radialE5VerticalRepresentatives_mem_iff
      source verticalTiles tile).mpr hmem
    simp [radialE5CompactPhase, hmem, hmem']
  · have hmem' := (radialE5VerticalRepresentatives_mem_iff
      source verticalTiles tile).not.mpr hmem
    simp [radialE5CompactPhase, hmem, hmem']

/-- The compact physical selected components are exactly `k` copies
of the partial source boundary orbits. -/
theorem radialE5CompactSelectedComponentCount
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    Nat.card (Quotient (pottsSubsetSetoid
      (radialE5CompactInput source k hk)
      (radialE5CompactSelectedDarts source k hk verticalTiles))) =
      k * orbitCount
        (source.val.rotationPermutation source.property.1 *
          planarPottsPartialPairing source.val source.property.1
            (radialChosenRepresentativeDarts source.val
              (radialE5VerticalRepresentatives source verticalTiles))) := by
  letI : DecidableEq (RadialEdgeRepresentative source.val) :=
    fun first second => Classical.propDecidable (first = second)
  let repTiles := radialE5VerticalRepresentatives source verticalTiles
  let phase : RadialEdgeRepresentative source.val → Bool :=
    fun tile => decide (tile ∈ repTiles)
  have hphase : radialE5CompactPhase source verticalTiles = phase := by
    funext tile
    by_cases hmem : tile ∈ repTiles
    · have hnumber := (radialE5VerticalRepresentatives_mem_iff
        source verticalTiles tile).mp hmem
      simp [radialE5CompactPhase, phase, hmem, hnumber]
    · have hnumber := (radialE5VerticalRepresentatives_mem_iff
        source verticalTiles tile).not.mp hmem
      simp [radialE5CompactPhase, phase, hmem, hnumber]
  have hcompact := Nat.card_congr
    (radialE5CompactSelectedComponentEquiv source k hk verticalTiles)
  rw [hphase] at hcompact
  have hleaf := Nat.card_congr
    (radialChosenLeafComponentEquiv source.val source.property.1 k hk
      phase)
  have hslot := radialChosenGlobalSlotComponentCount
    source k hk repTiles
  exact hcompact.trans (hleaf.trans hslot)

/-- Euler's pair-removal identity gives the intrinsic graphic-rank
form of the same physical circuit count. -/
theorem radialE5CompactSelectedComponentCount_rank
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    (Nat.card (Quotient (pottsSubsetSetoid
      (radialE5CompactInput source k hk)
      (radialE5CompactSelectedDarts source k hk verticalTiles))) : ℤ) =
      (k : ℤ) *
        ((source.val.vertexCount : ℤ) -
          2 * (planarPottsSubsetGraphicRank source
            (radialChosenRepresentativeDarts source.val
              (radialE5VerticalRepresentatives source verticalTiles)) : ℤ) +
          ((radialChosenRepresentativeDarts source.val
            (radialE5VerticalRepresentatives source verticalTiles)).card : ℤ)) := by
  have hcount := radialE5CompactSelectedComponentCount
    source k hk verticalTiles
  have hcountInt :
      (Nat.card (Quotient (pottsSubsetSetoid
        (radialE5CompactInput source k hk)
        (radialE5CompactSelectedDarts source k hk verticalTiles))) : ℤ) =
      (k : ℤ) *
        (orbitCount (source.val.rotationPermutation source.property.1 *
          planarPottsPartialPairing source.val source.property.1
            (radialChosenRepresentativeDarts source.val
              (radialE5VerticalRepresentatives source verticalTiles))) : ℤ) := by
    exact_mod_cast hcount
  have hsubset : radialChosenRepresentativeDarts source.val
      (radialE5VerticalRepresentatives source verticalTiles) ⊆
        planarPottsEdgeRepresentatives source.val := by
    intro dart hmem
    obtain ⟨representative, _, rfl⟩ := Finset.mem_image.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, representative.property⟩
  have hrank := planarPottsPartialBoundaryOrbitCount_rank source
    (radialChosenRepresentativeDarts source.val
      (radialE5VerticalRepresentatives source verticalTiles)) hsubset
  rw [hcountInt, hrank]

end Undec.Core.Holant.Problem
