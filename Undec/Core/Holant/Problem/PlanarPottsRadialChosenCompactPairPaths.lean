module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenCompactSelectedQuotient

/-!
# Physical compact edges as typed selected paths

These lemmas translate one actual compact red or chosen blue edge
through the numeric-dart vertex classifier.  Selection membership is
kept separate so the results apply to any paired-dart presentation of
the same physical phase.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

theorem radialTileRedSlotPairing_label
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialTileRedSlotPairing k hk (radialTileVertexLabelSlot hk label) =
      radialTileVertexLabelSlot hk (radialTileRedLabelMate label) := by
  simp [radialTileRedSlotPairing, radialTileVertexLabelEquiv,
    radialTileRedLabelPairing]
  rfl

theorem radialChosenCompactPair_blueOut
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k)
    (hphase : radialTileBlueVertical slot =
      phase ((radialRepresentativeNumbering code hwell).symm tile)) :
    Relation.EqvGen
      (radialChosenLeafStep code hwell k hk phase)
      (radialChosenCompactDartClass code hwell k hk
        (radialJoinedBlueSlotDart code hwell k hk tile slot 0))
      (radialChosenCompactDartClass code hwell k hk
        ((radialSourceJoinedMap code hwell k hk).pairing
          (radialJoinedBlueSlotDart code hwell k hk tile slot 0))) := by
  rw [radialSourceJoinedMap_pairing_chosenBlue_out
    code hwell k hk (phase ((radialRepresentativeNumbering code hwell).symm tile))
      tile slot hphase]
  rw [radialChosenCompactDartClass_blueSlot,
    radialChosenCompactDartClass_blueSlot]
  exact Relation.EqvGen.rel _ _
    (Or.inl ⟨_, _, rfl, rfl, rfl, Or.inr rfl⟩)

theorem radialChosenCompactPair_blueIn
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k)
    (hphase : radialTileBlueVertical slot ≠
      phase ((radialRepresentativeNumbering code hwell).symm tile)) :
    Relation.EqvGen
      (radialChosenLeafStep code hwell k hk phase)
      (radialChosenCompactDartClass code hwell k hk
        (radialJoinedBlueSlotDart code hwell k hk tile slot 1))
      (radialChosenCompactDartClass code hwell k hk
        ((radialSourceJoinedMap code hwell k hk).pairing
          (radialJoinedBlueSlotDart code hwell k hk tile slot 1))) := by
  rw [radialSourceJoinedMap_pairing_chosenBlue_in
    code hwell k hk (phase ((radialRepresentativeNumbering code hwell).symm tile))
      tile slot hphase]
  rw [radialChosenCompactDartClass_blueSlot,
    radialChosenCompactDartClass_blueSlot]
  exact Relation.EqvGen.rel _ _
    (Or.inl ⟨_, _, rfl, rfl, rfl, Or.inr rfl⟩)

theorem radialChosenCompactPair_redInternal
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (tile : Fin code.edgeCount)
    (site : RadialRedSite k) (side : Bool) :
    Relation.EqvGen
      (radialChosenLeafStep code hwell k hk phase)
      (radialChosenCompactDartClass code hwell k hk
        (radialJoinedMainDart code hwell k hk tile (.inr (site, side)) 2))
      (radialChosenCompactDartClass code hwell k hk
        ((radialSourceJoinedMap code hwell k hk).pairing
          (radialJoinedMainDart code hwell k hk tile (.inr (site, side)) 2))) := by
  rw [radialSourceJoinedMap_pairing_red_internal,
    radialChosenCompactDartClass_main,
    radialChosenCompactDartClass_main]
  have hmate : radialTileRedSlotPairing k hk
      (radialTileVertexLabelSlot hk (.inr (site, side))) =
      radialTileVertexLabelSlot hk (.inr (site, !side)) := by
    simpa [radialTileRedLabelMate] using
      radialTileRedSlotPairing_label k hk (.inr (site, side))
  exact Relation.EqvGen.rel _ _
    (Or.inl ⟨_, _, rfl, rfl, rfl, Or.inl hmate.symm⟩)

theorem radialChosenCompactPair_redBoundary
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (tile : Fin code.edgeCount)
    (port : RadialBoundaryPort k) :
    Relation.EqvGen
      (radialChosenLeafStep code hwell k hk phase)
      (radialChosenCompactDartClass code hwell k hk
        (radialJoinedMainDart code hwell k hk tile (.inl port) 2))
      (radialChosenCompactDartClass code hwell k hk
        ((radialSourceJoinedMap code hwell k hk).pairing
          (radialJoinedMainDart code hwell k hk tile (.inl port) 2))) := by
  let tileRep := (radialRepresentativeNumbering code hwell).symm tile
  let physicalPort : RadialChosenGlobalPort code k := (tileRep, port)
  have hpair := radialSourceJoinedMap_pairing_red_boundary
    code hwell k hk tile port
  have hleaf : radialIndexedTilePortLeaf code hwell k hk physicalPort =
      radialRepeatedDart k hk code.edgeCount tile
        (radialLocalLeafDart k port) := by
    simp [radialIndexedTilePortLeaf, physicalPort, tileRep]
  rw [← hleaf] at hpair
  rw [hpair, radialChosenCompactDartClass_main,
    radialChosenCompactDartClass_leaf]
  obtain ⟨site, hleft | hright⟩ :=
    radialChosenLeafPort_cases code hwell k physicalPort
  · rw [hleft, radialChosenLeafSiteOfPort_left]
    exact Relation.EqvGen.rel _ _
      (Or.inr ⟨site, Or.inl (by
        change (tileRep, port) = radialChosenLeafLeftPort code hwell k site
          at hleft
        apply congrArg Sum.inl
        apply Prod.ext
        · exact congrArg
            (fun point : RadialChosenGlobalPort code k => point.1) hleft
        · exact congrArg
            (fun point : RadialChosenGlobalPort code k =>
              radialBoundaryPortSlot hk point.2) hleft), rfl⟩)
  · rw [hright, radialChosenLeafSiteOfPort_right]
    exact Relation.EqvGen.rel _ _
      (Or.inr ⟨site, Or.inr (by
        change (tileRep, port) = radialChosenLeafRightPort code hwell k site
          at hright
        apply congrArg Sum.inl
        apply Prod.ext
        · exact congrArg
            (fun point : RadialChosenGlobalPort code k => point.1) hright
        · exact congrArg
            (fun point : RadialChosenGlobalPort code k =>
              radialBoundaryPortSlot hk point.2) hright), rfl⟩)

theorem radialChosenCompactPair_redLeaf
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (port : RadialChosenGlobalPort code k) :
    Relation.EqvGen
      (radialChosenLeafStep code hwell k hk phase)
      (radialChosenCompactDartClass code hwell k hk
        (radialIndexedTilePortLeaf code hwell k hk port))
      (radialChosenCompactDartClass code hwell k hk
        ((radialSourceJoinedMap code hwell k hk).pairing
          (radialIndexedTilePortLeaf code hwell k hk port))) := by
  let tile := radialRepresentativeNumbering code hwell port.1
  let main := radialJoinedMainDart code hwell k hk tile (.inl port.2) 2
  let leaf := radialIndexedTilePortLeaf code hwell k hk port
  have hmainPair :
      (radialSourceJoinedMap code hwell k hk).pairing main = leaf := by
    simpa [tile, main, leaf, radialIndexedTilePortLeaf] using
      radialSourceJoinedMap_pairing_red_boundary
        code hwell k hk tile port.2
  have hleafPair :
      (radialSourceJoinedMap code hwell k hk).pairing leaf = main := by
    have h := (radialSourceJoinedMap_wellFormed code hwell k hk).2.1 main
    rw [hmainPair] at h
    exact h
  have hpath := radialChosenCompactPair_redBoundary
    code hwell k hk phase tile port.2
  change Relation.EqvGen _
    (radialChosenCompactDartClass code hwell k hk main)
    (radialChosenCompactDartClass code hwell k hk
      ((radialSourceJoinedMap code hwell k hk).pairing main)) at hpath
  rw [hmainPair] at hpath
  change Relation.EqvGen _
    (radialChosenCompactDartClass code hwell k hk leaf)
    (radialChosenCompactDartClass code hwell k hk
      ((radialSourceJoinedMap code hwell k hk).pairing leaf))
  rw [hleafPair]
  exact hpath.symm

end Undec.Core.Holant.Problem
