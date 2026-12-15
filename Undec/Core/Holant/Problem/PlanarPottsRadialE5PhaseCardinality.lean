module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5CoefficientReindex

/-!
# Edge counts for every E5 phase subset

Each radial tile has exactly two blue edges per band position in
either orientation. A chosen source-edge phase subset therefore
selects exactly half the physical blue edges, while all stretched
red paths contribute the prescribed remaining target degree.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- A single vertical or horizontal blue phase uses exactly half
of a tile's `4k²` blue slots. -/
theorem radialTileBluePhase_card
    (k : ℕ) (phase : Bool) :
    ((Finset.univ : Finset (RadialTileSlot k)).filter
      (fun slot => radialTileBlueVertical slot = phase)).card =
        2 * k ^ 2 := by
  let rows : Finset (Fin 4) :=
    Finset.univ.filter fun row => decide (row.val < 2) = phase
  have hrows : rows.card = 2 := by
    cases phase <;> decide
  have hset : ((Finset.univ : Finset (RadialTileSlot k)).filter
      (fun slot => radialTileBlueVertical slot = phase)) =
      (Finset.univ : Finset (Fin k)).product
        (rows.product (Finset.univ : Finset (Fin k))) := by
    ext ⟨band, row, position⟩
    simp [radialTileBlueVertical, rows]
  rw [hset]
  calc
    ((Finset.univ : Finset (Fin k)).product
        (rows.product (Finset.univ : Finset (Fin k)))).card =
      (Finset.univ : Finset (Fin k)).card *
        (rows.product (Finset.univ : Finset (Fin k))).card :=
      Finset.card_product _ _
    _ = 2 * k ^ 2 := by
      have hinner :
          (rows.product (Finset.univ : Finset (Fin k))).card =
            rows.card * (Finset.univ : Finset (Fin k)).card :=
        Finset.card_product _ _
      rw [hinner, hrows]
      simp only [Finset.card_univ, Fintype.card_fin]
      ring

/-- Any subset of source-edge tiles chooses exactly `2k²` blue
edge occurrences per tile. -/
theorem radialE5BlueSitesOfVerticalTiles_card
    (source : PlanarPottsInput) (k : ℕ)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    (radialE5BlueSitesOfVerticalTiles source k verticalTiles).card =
      2 * k ^ 2 * source.val.edgeCount := by
  let chosen := radialE5BlueSitesOfVerticalTiles source k verticalTiles
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun site : Fin source.val.edgeCount × RadialTileSlot k => site.1)
    (s := chosen)
    (t := (Finset.univ : Finset (Fin source.val.edgeCount)))
    (by intro site hsite; exact Finset.mem_univ _)
  rw [h]
  have hfiber (tile : Fin source.val.edgeCount) :
      (chosen.filter fun site => site.1 = tile).card =
        ((Finset.univ : Finset (RadialTileSlot k)).filter
          (fun slot => radialTileBlueVertical slot =
            decide (tile ∈ verticalTiles))).card := by
    symm
    apply Finset.card_bij (fun slot _ => (tile, slot))
    · intro slot hslot
      have hphase := (Finset.mem_filter.mp hslot).2
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mpr ⟨Finset.mem_univ _, hphase⟩), rfl⟩
    · intro first _ second _ heq
      exact congrArg Prod.snd heq
    · intro site hsite
      have hmem := Finset.mem_filter.mp hsite
      refine ⟨site.2, ?_, ?_⟩
      · have hchosen := (Finset.mem_filter.mp hmem.1).2
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_univ _
        · simpa only [hmem.2] using hchosen
      · exact Prod.ext hmem.2.symm rfl
  calc
    (∑ tile : Fin source.val.edgeCount,
        (chosen.filter fun site => site.1 = tile).card) =
      ∑ _tile : Fin source.val.edgeCount, 2 * k ^ 2 := by
        apply Finset.sum_congr rfl
        intro tile _
        rw [hfiber, radialTileBluePhase_card]
    _ = 2 * k ^ 2 * source.val.edgeCount := by simp; ring

/-- The chosen complete public edge subset has exactly the E5
coefficient degree, for every source-edge phase subset. -/
theorem radialE5EdgesOfVerticalTiles_card
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    (radialE5EdgesOfVerticalTiles source k hk verticalTiles).card =
      pottsE5FlowTargetDegree k source.val.edgeCount := by
  have hblueSubset : radialE5BlueIndicesOfVerticalTiles
      source k hk verticalTiles ⊆ radialE5AllBlueIndices source k hk := by
    intro index hindex
    obtain ⟨site, _, rfl⟩ := Finset.mem_image.mp hindex
    exact Finset.mem_image.mpr ⟨site, Finset.mem_univ _, rfl⟩
  have hdisjoint : Disjoint (radialE5AllRedPathIndices source k hk)
      (radialE5BlueIndicesOfVerticalTiles source k hk verticalTiles) :=
    (radialE5AllRedBlueIndices_disjoint source k hk).mono_right
      hblueSubset
  unfold radialE5EdgesOfVerticalTiles
  rw [Finset.card_union_of_disjoint hdisjoint,
    radialE5AllRedPathIndices_card]
  change (source.val.edgeCount * (2 * k * (k + 1))) *
      pottsE5RedPathLength k source.val.edgeCount +
      ((radialE5BlueSitesOfVerticalTiles source k verticalTiles).image
        (radialE5BlueEdgeIndex source k hk)).card = _
  have hinj : Function.Injective
      (radialE5BlueEdgeIndex source k hk) :=
    radialStretchedBlueSortedIndex_injective
      source.val source.property.1 k hk
      (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk)
      (pottsE5RedPathLength k source.val.edgeCount - 1)
  rw [Finset.card_image_of_injective _ hinj,
    radialE5BlueSitesOfVerticalTiles_card]
  unfold pottsE5FlowTargetDegree pottsE5RedPathLength
  ring

end Undec.Core.Holant.Problem
