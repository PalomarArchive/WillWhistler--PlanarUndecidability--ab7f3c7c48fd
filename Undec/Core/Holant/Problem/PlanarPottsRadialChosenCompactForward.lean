module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenCompactSelection

/-!
# Selected compact edges project to typed radial paths

This is the forward edge-incidence half of the compact selected
component comparison. Every selected red edge or chosen blue edge of
the actual joined map projects to one edge of the typed selected graph.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

theorem radialTileBlueVertical_prev_eq_iff_ne
    (k : ℕ) (hk : 0 < k)
    (vertical : Bool) (slot : RadialTileSlot k) :
    radialTileBlueVertical
      ((radialTileFinalPerm k hk).symm slot) = vertical ↔
        radialTileBlueVertical slot ≠ vertical := by
  have hflip := radialTileBlueVertical_final_flip k hk
    ((radialTileFinalPerm k hk).symm slot)
  rw [(radialTileFinalPerm k hk).apply_symm_apply] at hflip
  cases vertical <;>
    cases hcurrent : radialTileBlueVertical slot <;>
    cases hprevious : radialTileBlueVertical
      ((radialTileFinalPerm k hk).symm slot) <;>
    simp_all

/-- Every selected compact physical edge projects to an edge path in
the typed leaf graph. The selected set is the canonical phase set
whose red edges are all present. -/
theorem radialE5CompactSelectedPair_forward
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (dart : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hselected : dart ∈
      radialE5CompactSelectedDarts source k hk verticalTiles) :
    Relation.EqvGen
      (radialChosenLeafStep source.val source.property.1 k hk
        (radialE5CompactPhase source verticalTiles))
      (radialChosenCompactDartClass source.val source.property.1 k hk dart)
      (radialChosenCompactDartClass source.val source.property.1 k hk
        ((radialSourceJoinedMap source.val source.property.1 k hk).pairing dart)) := by
  let decode := radialJoinedTypedDartEquiv
    source.val source.property.1 k hk
  let typed := decode.symm dart
  have hencode : decode typed = dart := decode.apply_symm_apply dart
  rcases typed with ⟨tile, typedDart⟩
  cases typedDart with
  | inl pair =>
      rcases pair with ⟨label, mode⟩
      have hdart : dart = radialJoinedMainDart
          source.val source.property.1 k hk tile label mode := hencode.symm
      rw [hdart] at hselected ⊢
      have hlabel : (radialTileVertexLabelEquiv k hk).symm
          (radialTileVertexLabelSlot hk label) = label := by
        exact (radialTileVertexLabelEquiv k hk).symm_apply_apply label
      by_cases hzero : mode = (0 : Fin 3)
      · subst mode
        let slot := radialTileVertexLabelSlot hk label
        have hblue := (radialE5CompactSelectedDarts_blueOut_iff
          source k hk verticalTiles tile slot).mp (by
            simpa only [slot, radialJoinedBlueSlotDart, hlabel] using hselected)
        have hphase : radialTileBlueVertical slot =
            radialE5CompactPhase source verticalTiles
              ((radialRepresentativeNumbering
                source.val source.property.1).symm tile) := by
          simpa only [radialE5CompactPhase_numbered] using hblue
        simpa only [slot, radialJoinedBlueSlotDart, hlabel] using
          radialChosenCompactPair_blueOut
            source.val source.property.1 k hk
            (radialE5CompactPhase source verticalTiles)
            tile slot hphase
      · by_cases hone : mode = (1 : Fin 3)
        · subst mode
          let slot := radialTileVertexLabelSlot hk label
          have hblue := (radialE5CompactSelectedDarts_blueIn_iff
            source k hk verticalTiles tile slot).mp (by
              simpa only [slot, radialJoinedBlueSlotDart, hlabel] using hselected)
          have hphase : radialTileBlueVertical slot ≠
              radialE5CompactPhase source verticalTiles
                ((radialRepresentativeNumbering
                  source.val source.property.1).symm tile) := by
            rw [radialE5CompactPhase_numbered]
            exact (radialTileBlueVertical_prev_eq_iff_ne
              k hk (decide (tile ∈ verticalTiles)) slot).mp hblue
          simpa only [slot, radialJoinedBlueSlotDart, hlabel] using
            radialChosenCompactPair_blueIn
              source.val source.property.1 k hk
              (radialE5CompactPhase source verticalTiles)
              tile slot hphase
        · have htwo : mode = (2 : Fin 3) := by
            fin_cases mode <;> simp_all
          subst mode
          rcases label with port | ⟨site, side⟩
          · exact radialChosenCompactPair_redBoundary
              source.val source.property.1 k hk
              (radialE5CompactPhase source verticalTiles)
              tile port
          · exact radialChosenCompactPair_redInternal
              source.val source.property.1 k hk
              (radialE5CompactPhase source verticalTiles)
              tile site side
  | inr localPort =>
      let port : RadialChosenGlobalPort source.val k :=
        ((radialRepresentativeNumbering
          source.val source.property.1).symm tile, localPort)
      have hdart : dart = radialIndexedTilePortLeaf
          source.val source.property.1 k hk port := by
        simpa [decode, port, radialIndexedTilePortLeaf,
          radialLocalLeafDart] using hencode.symm
      rw [hdart]
      exact radialChosenCompactPair_redLeaf
        source.val source.property.1 k hk
        (radialE5CompactPhase source verticalTiles) port

end Undec.Core.Holant.Problem
