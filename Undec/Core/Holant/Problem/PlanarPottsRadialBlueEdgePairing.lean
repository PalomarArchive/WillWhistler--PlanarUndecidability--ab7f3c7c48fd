module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueVertexIncidence
public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueAlternatingMatching

/-!
# Physical blue edges on the joined radial map

The typed tile pairs its mode-zero dart at one blue slot with the
mode-one dart at the successor slot. Arithmetic numbering, repeated
tile placement and source leaf joins preserve this pairing.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

private theorem radialTileBlueNextLabel_of_slot
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileBlueNextLabel k hk
        ((radialTileVertexLabelEquiv k hk).symm slot) =
      (radialTileVertexLabelEquiv k hk).symm
        (radialTileFinalPerm k hk slot) := by
  apply (radialTileVertexLabelEquiv k hk).injective
  simp [radialTileBlueNextLabel]

/-- The physical outgoing blue edge at `slot` ends at the incoming
blue dart of its successor slot, in the same radial tile. -/
theorem radialSourceJoinedMap_pairing_blue_out
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k) :
    (radialSourceJoinedMap code hwell k hk).pairing
        (radialJoinedBlueSlotDart code hwell k hk tile slot 0) =
      radialJoinedBlueSlotDart code hwell k hk tile
        (radialTileFinalPerm k hk slot) 1 := by
  let label := (radialTileVertexLabelEquiv k hk).symm slot
  have hpair := radialSourceJoinedMap_pairing code hwell k hk
    (radialJoinedBlueSlotDart code hwell k hk tile slot 0)
  change (radialSourceJoinedMap code hwell k hk).pairing
      (radialRepeatedDart k hk code.edgeCount tile
        (radialTileDartNumberEquiv k (.inl (label, 0)))) =
    (repeatedRadialTileMapCode k hk code.edgeCount).pairing
      (radialRepeatedDart k hk code.edgeCount tile
        (radialTileDartNumberEquiv k (.inl (label, 0)))) at hpair
  rw [radialRepeatedDart_pairing,
    radialTileArithmeticMapCode_pairing_encode] at hpair
  change (radialSourceJoinedMap code hwell k hk).pairing
      (radialRepeatedDart k hk code.edgeCount tile
        (radialTileDartNumberEquiv k (.inl (label, 0)))) =
    radialRepeatedDart k hk code.edgeCount tile
      (radialTileDartNumberEquiv k
        (.inl ((radialTileVertexLabelEquiv k hk).symm
          (radialTileFinalPerm k hk slot), 1)))
  rw [hpair]
  simp [radialTileDartMate, label,
    radialTileBlueNextLabel_of_slot]
  rfl

/-- The opposite orientation of the same physical blue edge starts
at the preceding blue slot. -/
theorem radialSourceJoinedMap_pairing_blue_in
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k) :
    (radialSourceJoinedMap code hwell k hk).pairing
        (radialJoinedBlueSlotDart code hwell k hk tile slot 1) =
      radialJoinedBlueSlotDart code hwell k hk tile
        ((radialTileFinalPerm k hk).symm slot) 0 := by
  have hout := radialSourceJoinedMap_pairing_blue_out
    code hwell k hk tile ((radialTileFinalPerm k hk).symm slot)
  simp only [Equiv.apply_symm_apply] at hout
  have hmate :=
    (radialSourceJoinedMap_wellFormed code hwell k hk).2.1
      (radialJoinedBlueSlotDart code hwell k hk tile
        ((radialTileFinalPerm k hk).symm slot) 0)
  rw [hout] at hmate
  exact hmate

/-- With the unique red edge selected, the remaining incidence count
at one blue-cycle vertex comes from its outgoing and incoming blue
edges. -/
noncomputable def radialBlueLocalSelectedDegree
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (RadialTileSlot k))
    (vertex : RadialTileSlot k) : ℕ :=
  1 + (if vertex ∈ selected then 1 else 0) +
    (if (radialTileFinalPerm k hk).symm vertex ∈ selected then 1 else 0)

/-- A selected red edge and no degree-one main vertex force at least
one of the two incident blue edges to be selected. -/
theorem radialBlueLocalSelectedDegree_cover
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (RadialTileSlot k))
    (hnoDegreeOne : ∀ vertex,
      radialBlueLocalSelectedDegree k hk selected vertex ≠ 1) :
    ∀ vertex,
      vertex ∈ selected ∨
        (radialTileFinalPerm k hk).symm vertex ∈ selected := by
  intro vertex
  by_cases hout : vertex ∈ selected
  · exact Or.inl hout
  · by_cases hin :
        (radialTileFinalPerm k hk).symm vertex ∈ selected
    · exact Or.inr hin
    · have hdegree :
          radialBlueLocalSelectedDegree k hk selected vertex = 1 := by
        simp [radialBlueLocalSelectedDegree, hout, hin]
      exact False.elim ((hnoDegreeOne vertex) hdegree)

private theorem radialBlueCover_card_le_twice
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (RadialTileSlot k))
    (hcover : ∀ vertex,
      vertex ∈ selected ∨
        (radialTileFinalPerm k hk).symm vertex ∈ selected) :
    Fintype.card (RadialTileSlot k) ≤ 2 * selected.card := by
  let targets := selected.image (radialTileFinalPerm k hk)
  have htargets : targets.card = selected.card :=
    Finset.card_image_of_injective selected
      (radialTileFinalPerm k hk).injective
  have hcoverSet : selected ∪ targets = Finset.univ := by
    ext vertex
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hcover vertex with hout | hin
    · exact Or.inl hout
    · exact Or.inr
        (Finset.mem_image.mpr
          ⟨(radialTileFinalPerm k hk).symm vertex,
            hin, by simp⟩)
  have hcard := Finset.card_union_add_card_inter selected targets
  rw [hcoverSet, Finset.card_univ, htargets] at hcard
  omega

/-- If all main vertices avoid degree one and the total selected blue
edge count is half of all blue edges, each tile chooses exactly one
of the vertical and horizontal phases. This uses a global count; it
does not assume half-selection separately for each tile. -/
theorem radialBlueSelected_globalHalf_orientations
    (k : ℕ) (hk : 0 < k)
    {Tile : Type*} [Fintype Tile] [DecidableEq Tile]
    (selected : Tile → Finset (RadialTileSlot k))
    (hnoDegreeOne : ∀ tile vertex,
      radialBlueLocalSelectedDegree k hk (selected tile) vertex ≠ 1)
    (hglobal :
      2 * (∑ tile : Tile, (selected tile).card) =
        Fintype.card Tile * Fintype.card (RadialTileSlot k)) :
    ∀ tile : Tile,
      (fun slot => decide (slot ∈ selected tile)) =
          radialTileBlueVertical ∨
        (fun slot => decide (slot ∈ selected tile)) =
          (fun slot => !radialTileBlueVertical slot) := by
  have hcover (tile : Tile) :=
    radialBlueLocalSelectedDegree_cover k hk (selected tile)
      (hnoDegreeOne tile)
  have hle (tile : Tile) :
      Fintype.card (RadialTileSlot k) ≤
        2 * (selected tile).card :=
    radialBlueCover_card_le_twice k hk (selected tile) (hcover tile)
  have hsum :
      (∑ _tile : Tile, Fintype.card (RadialTileSlot k)) =
        ∑ tile : Tile, 2 * (selected tile).card := by
    calc
      _ = Fintype.card Tile *
            Fintype.card (RadialTileSlot k) := by simp
      _ = 2 * (∑ tile : Tile, (selected tile).card) :=
        hglobal.symm
      _ = ∑ tile : Tile, 2 * (selected tile).card := by
        rw [Finset.mul_sum]
  have hhalf (tile : Tile) :
      2 * (selected tile).card =
        Fintype.card (RadialTileSlot k) := by
    by_contra hne
    have hstrict : Fintype.card (RadialTileSlot k) <
        2 * (selected tile).card := by
      have hbound := hle tile
      omega
    have hlt := Finset.sum_lt_sum
      (fun other _ => hle other)
      ⟨tile, Finset.mem_univ _, hstrict⟩
    exact (Nat.ne_of_lt hlt) hsum
  intro tile
  exact radialTileBlueHalf_vertical_or_horizontal
    k hk (selected tile) (hhalf tile) (hcover tile)

end Undec.Core.Holant.Problem
