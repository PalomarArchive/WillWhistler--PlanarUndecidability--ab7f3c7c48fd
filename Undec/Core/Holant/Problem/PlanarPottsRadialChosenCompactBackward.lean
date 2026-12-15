module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenCompactForward

/-!
# Typed selected radial steps lift to compact physical paths

Every tile edge and joined leaf leg of the typed selected graph is
witnessed by a selected paired edge in the compact joined map.  The
boundary fixed points of the red slot involution lift by a reflexive
path, since their physical red edge is represented by the separate
joined-leaf leg.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

private theorem radialE5CompactBoundaryLeg_lift
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (port : RadialChosenGlobalPort source.val k)
    (site : RadialChosenLeafSite source.val k)
    (hsite : radialChosenLeafSiteOfPort
      source.val source.property.1 k port = site) :
    ∃ a b : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount,
      radialChosenCompactDartClass source.val source.property.1 k hk a =
        radialChosenLeafSlot source.val source.property.1 k hk port ∧
      radialChosenCompactDartClass source.val source.property.1 k hk b =
        .inr site ∧
      Relation.EqvGen
        (pottsSubsetStep (radialE5CompactInput source k hk)
          (radialE5CompactSelectedDarts source k hk verticalTiles)) a b := by
  let tile := radialRepresentativeNumbering
    source.val source.property.1 port.1
  let main := radialJoinedMainDart
    source.val source.property.1 k hk tile (.inl port.2) 2
  let leaf := radialIndexedTilePortLeaf
    source.val source.property.1 k hk port
  refine ⟨main, leaf, ?_, ?_, ?_⟩
  · rw [radialChosenCompactDartClass_main]
    simp [radialChosenLeafSlot, radialChosenGlobalPortEmbed, tile]
    rfl
  · rw [radialChosenCompactDartClass_leaf, hsite]
  · have hselected := radialE5CompactSelectedDarts_mainRed
      source k hk verticalTiles tile (.inl port.2)
    have hpair := radialSourceJoinedMap_pairing_red_boundary
      source.val source.property.1 k hk tile port.2
    have hleaf : leaf =
        radialRepeatedDart k hk source.val.edgeCount tile
          (radialLocalLeafDart k port.2) := by
      simp [leaf, radialIndexedTilePortLeaf, tile]
    rw [← hleaf] at hpair
    exact Relation.EqvGen.rel _ _
      (Or.inr ⟨hselected, hpair.symm⟩)

private theorem radialE5CompactLocalStep_lift
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (tileRep : RadialEdgeRepresentative source.val)
    (first second : RadialTileSlot k)
    (hlocal : radialTileChosenAdj k hk
      (radialE5CompactPhase source verticalTiles tileRep) first second) :
    ∃ a b : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount,
      radialChosenCompactDartClass source.val source.property.1 k hk a =
        .inl (tileRep, first) ∧
      radialChosenCompactDartClass source.val source.property.1 k hk b =
        .inl (tileRep, second) ∧
      Relation.EqvGen
        (pottsSubsetStep (radialE5CompactInput source k hk)
          (radialE5CompactSelectedDarts source k hk verticalTiles)) a b := by
  let tile := radialRepresentativeNumbering
    source.val source.property.1 tileRep
  have htile : (radialRepresentativeNumbering
      source.val source.property.1).symm tile = tileRep := by
    exact (radialRepresentativeNumbering
      source.val source.property.1).symm_apply_apply tileRep
  have hphase : radialE5CompactPhase source verticalTiles tileRep =
      decide (tile ∈ verticalTiles) := rfl
  rcases hlocal with hred | hblue
  · subst second
    let label := (radialTileVertexLabelEquiv k hk).symm first
    have hlabel : radialTileVertexLabelSlot hk label = first :=
      (radialTileVertexLabelEquiv k hk).apply_symm_apply first
    cases hcase : label with
    | inl port =>
        have hslotPort : radialTileVertexLabelSlot hk (.inl port) = first := by
          simpa [hcase] using hlabel
        have hfix : radialTileRedSlotPairing k hk first = first := by
          rw [← hslotPort]
          exact radialTileRedSlotPairing_boundary k hk port
        let main := radialJoinedMainDart
          source.val source.property.1 k hk tile (.inl port) 0
        refine ⟨main, main, ?_, ?_, Relation.EqvGen.refl _⟩
        · rw [radialChosenCompactDartClass_main, htile, hslotPort]
        · rw [radialChosenCompactDartClass_main, htile, hslotPort, hfix]
    | inr pair =>
        rcases pair with ⟨redSite, side⟩
        have hslotRed : radialTileVertexLabelSlot hk
            (.inr (redSite, side)) = first := by
          simpa [hcase] using hlabel
        let main := radialJoinedMainDart
          source.val source.property.1 k hk tile (.inr (redSite, side)) 2
        let mate := radialJoinedMainDart
          source.val source.property.1 k hk tile (.inr (redSite, !side)) 2
        have hpair : (radialSourceJoinedMap
            source.val source.property.1 k hk).pairing main = mate :=
          radialSourceJoinedMap_pairing_red_internal
            source.val source.property.1 k hk tile redSite side
        have htarget : radialTileRedSlotPairing k hk first =
            radialTileVertexLabelSlot hk (.inr (redSite, !side)) := by
          rw [← hslotRed]
          simpa [radialTileRedLabelMate] using
            radialTileRedSlotPairing_label k hk (.inr (redSite, side))
        refine ⟨main, mate, ?_, ?_, ?_⟩
        · rw [radialChosenCompactDartClass_main, htile, hslotRed]
        · rw [radialChosenCompactDartClass_main, htile, htarget]
        · exact Relation.EqvGen.rel _ _
            (Or.inr ⟨radialE5CompactSelectedDarts_mainRed
              source k hk verticalTiles tile (.inr (redSite, side)),
              hpair.symm⟩)
  · subst second
    by_cases hchosen : radialTileBlueVertical first =
        radialE5CompactPhase source verticalTiles tileRep
    · let out := radialJoinedBlueSlotDart
        source.val source.property.1 k hk tile first 0
      let mate := radialJoinedBlueSlotDart
        source.val source.property.1 k hk tile
          (radialTileChosenBlueMate k hk
            (radialE5CompactPhase source verticalTiles tileRep) first) 1
      have hselected : out ∈
          radialE5CompactSelectedDarts source k hk verticalTiles := by
        apply (radialE5CompactSelectedDarts_blueOut_iff
          source k hk verticalTiles tile first).mpr
        simpa only [← hphase] using hchosen
      have hpair : (radialSourceJoinedMap
          source.val source.property.1 k hk).pairing out = mate :=
        radialSourceJoinedMap_pairing_chosenBlue_out
          source.val source.property.1 k hk
          (radialE5CompactPhase source verticalTiles tileRep)
          tile first (by simpa [htile] using hchosen)
      refine ⟨out, mate, ?_, ?_, ?_⟩
      · rw [radialChosenCompactDartClass_blueSlot, htile]
      · rw [radialChosenCompactDartClass_blueSlot, htile]
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨hselected, hpair.symm⟩)
    · let incoming := radialJoinedBlueSlotDart
        source.val source.property.1 k hk tile first 1
      let mate := radialJoinedBlueSlotDart
        source.val source.property.1 k hk tile
          (radialTileChosenBlueMate k hk
            (radialE5CompactPhase source verticalTiles tileRep) first) 0
      have hselected : incoming ∈
          radialE5CompactSelectedDarts source k hk verticalTiles := by
        apply (radialE5CompactSelectedDarts_blueIn_iff
          source k hk verticalTiles tile first).mpr
        rw [← hphase]
        exact (radialTileBlueVertical_prev_eq_iff_ne
          k hk (radialE5CompactPhase source verticalTiles tileRep)
          first).mpr hchosen
      have hpair : (radialSourceJoinedMap
          source.val source.property.1 k hk).pairing incoming = mate :=
        radialSourceJoinedMap_pairing_chosenBlue_in
          source.val source.property.1 k hk
          (radialE5CompactPhase source verticalTiles tileRep)
          tile first (by simpa [htile] using hchosen)
      refine ⟨incoming, mate, ?_, ?_, ?_⟩
      · rw [radialChosenCompactDartClass_blueSlot, htile]
      · rw [radialChosenCompactDartClass_blueSlot, htile]
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨hselected, hpair.symm⟩)

/-- Every typed selected edge has a selected compact physical witness.
The two endpoints are allowed to be the same dart for a boundary red
fixed point, which contributes no physical edge in the typed graph. -/
theorem radialE5CompactSelectedStep_backward
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (first second : RadialChosenLeafVertex source.val k)
    (hstep : radialChosenLeafStep
      source.val source.property.1 k hk
      (radialE5CompactPhase source verticalTiles) first second) :
    ∃ a b : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount,
      radialChosenCompactDartClass source.val source.property.1 k hk a = first ∧
      radialChosenCompactDartClass source.val source.property.1 k hk b = second ∧
      Relation.EqvGen
        (pottsSubsetStep (radialE5CompactInput source k hk)
          (radialE5CompactSelectedDarts source k hk verticalTiles)) a b := by
  rcases hstep with ⟨a, b, hfirst, hsecond, htile, hlocal⟩ |
    ⟨site, (hleft | hright), hsecond⟩
  · subst first
    subst second
    rcases a with ⟨tileRep, slot⟩
    rcases b with ⟨otherTile, targetSlot⟩
    have hsame : otherTile = tileRep := htile.symm
    subst otherTile
    exact radialE5CompactLocalStep_lift
      source k hk verticalTiles tileRep slot targetSlot hlocal
  · subst first
    subst second
    exact radialE5CompactBoundaryLeg_lift source k hk verticalTiles
      (radialChosenLeafLeftPort source.val source.property.1 k site)
      site (radialChosenLeafSiteOfPort_left
        source.val source.property.1 k site)
  · subst first
    subst second
    exact radialE5CompactBoundaryLeg_lift source k hk verticalTiles
      (radialChosenLeafRightPort source.val source.property.1 k site)
      site (radialChosenLeafSiteOfPort_right
        source.val source.property.1 k site)

/-- Canonical selected compact components are exactly the typed
leaf-vertex components. No edge-incidence hypothesis remains. -/
noncomputable def radialE5CompactSelectedComponentEquiv
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    Quotient (pottsSubsetSetoid (radialE5CompactInput source k hk)
      (radialE5CompactSelectedDarts source k hk verticalTiles)) ≃
    FiniteRelation.ClosureQuotient
      (radialChosenLeafStep source.val source.property.1 k hk
        (radialE5CompactPhase source verticalTiles)) :=
  radialChosenCompactSelectedComponentEquiv source k hk
    (radialE5CompactSelectedDarts source k hk verticalTiles)
    (radialE5CompactPhase source verticalTiles)
    (radialE5CompactSelectedPair_forward source k hk verticalTiles)
    (radialE5CompactSelectedStep_backward source k hk verticalTiles)

end Undec.Core.Holant.Problem
