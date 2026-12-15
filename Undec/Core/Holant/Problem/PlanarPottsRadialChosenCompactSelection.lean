module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenCompactPairPaths
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SelectedDartIdentity

/-!
# Membership in the canonical compact radial selection

Every compact red dart is selected.  Among blue edges, the selected
ones are exactly the outgoing edges whose slot orientation matches the
chosen tile phase.  Both darts of each such physical edge have the
same membership, including when the source has loops or parallel
edge occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

noncomputable def radialE5CompactPhase
    (source : PlanarPottsInput)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (tile : RadialEdgeRepresentative source.val) : Bool :=
  decide (radialRepresentativeNumbering source.val source.property.1 tile ∈
    verticalTiles)

theorem radialE5CompactPhase_numbered
    (source : PlanarPottsInput)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (tile : Fin source.val.edgeCount) :
    radialE5CompactPhase source verticalTiles
      ((radialRepresentativeNumbering source.val source.property.1).symm tile) =
        decide (tile ∈ verticalTiles) := by
  simp [radialE5CompactPhase]

theorem radialE5CompactSelectedDarts_red
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (dart : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hred : radialSourceJoinedDartIsRed
      source.val source.property.1 k hk dart = true) :
    dart ∈ radialE5CompactSelectedDarts source k hk verticalTiles := by
  simp [radialE5CompactSelectedDarts, hred]

theorem radialE5CompactSelectedDarts_pairing_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (dart : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount) :
    (radialSourceJoinedMap source.val source.property.1 k hk).pairing dart ∈
        radialE5CompactSelectedDarts source k hk verticalTiles ↔
      dart ∈ radialE5CompactSelectedDarts source k hk verticalTiles := by
  let joined := radialSourceJoinedMap source.val source.property.1 k hk
  have hinvol := (radialSourceJoinedMap_wellFormed
    source.val source.property.1 k hk).2.1
  simp only [radialE5CompactSelectedDarts, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [radialSourceJoinedDartIsRed_pairing]
  constructor
  · rintro (hred | ⟨site, hsite, hcase⟩)
    · exact Or.inl hred
    · right
      refine ⟨site, hsite, ?_⟩
      rcases hcase with hfirst | hsecond
      · exact Or.inr (by
          have h := congrArg joined.pairing hfirst
          rw [hinvol dart] at h
          exact h)
      · exact Or.inl (by
          have h := congrArg joined.pairing hsecond
          rw [hinvol dart, hinvol] at h
          exact h)
  · rintro (hred | ⟨site, hsite, hcase⟩)
    · exact Or.inl hred
    · right
      refine ⟨site, hsite, ?_⟩
      rcases hcase with hfirst | hsecond
      · exact Or.inr (congrArg joined.pairing hfirst)
      · exact Or.inl (by
          have h := congrArg joined.pairing hsecond
          rw [hinvol] at h
          exact h)

theorem radialJoinedBlueEdgeRepresentative_min_out
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    min (radialJoinedBlueSlotDart code hwell k hk site.1 site.2 0)
      ((radialSourceJoinedMap code hwell k hk).pairing
        (radialJoinedBlueSlotDart code hwell k hk site.1 site.2 0)) =
      radialJoinedBlueEdgeRepresentative code hwell k hk site := by
  let out := radialJoinedBlueSlotDart code hwell k hk site.1 site.2 0
  let joined := radialSourceJoinedMap code hwell k hk
  by_cases hlt : out < joined.pairing out
  · simp [radialJoinedBlueEdgeRepresentative, out, joined,
      hlt, min_eq_left hlt.le]
  · have hle : joined.pairing out ≤ out := le_of_not_gt hlt
    simp [radialJoinedBlueEdgeRepresentative, out, joined,
      hlt, min_eq_right hle]

theorem radialE5CompactSelectedDarts_blue_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (dart : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hblue : radialSourceJoinedDartIsRed
      source.val source.property.1 k hk dart = false) :
    dart ∈ radialE5CompactSelectedDarts source k hk verticalTiles ↔
      ∃ site ∈ radialE5BlueSitesOfVerticalTiles source k verticalTiles,
        min dart ((radialSourceJoinedMap source.val source.property.1
          k hk).pairing dart) =
          radialJoinedBlueEdgeRepresentative
            source.val source.property.1 k hk site := by
  let joined := radialSourceJoinedMap source.val source.property.1 k hk
  have hinvol := (radialSourceJoinedMap_wellFormed
    source.val source.property.1 k hk).2.1
  constructor
  · intro hselected
    simp only [radialE5CompactSelectedDarts, Finset.mem_filter,
      Finset.mem_univ, true_and] at hselected
    rcases hselected with hred | ⟨site, hsite, hcase⟩
    · simp [hblue] at hred
    · refine ⟨site, hsite, ?_⟩
      let rep := radialJoinedBlueEdgeRepresentative
        source.val source.property.1 k hk site
      have hrep := radialJoinedBlueEdgeRepresentative_lt_pairing
        source.val source.property.1 k hk site
      rcases hcase with hfirst | hsecond
      · rw [hfirst]
        exact min_eq_left hrep.le
      · rw [hsecond, hinvol]
        exact min_eq_right hrep.le
  · rintro ⟨site, hsite, hmin⟩
    simp only [radialE5CompactSelectedDarts, Finset.mem_filter,
      Finset.mem_univ, true_and]
    right
    refine ⟨site, hsite, ?_⟩
    by_cases hle : dart ≤ joined.pairing dart
    · have hrep : dart = radialJoinedBlueEdgeRepresentative
          source.val source.property.1 k hk site := by
        rw [min_eq_left hle] at hmin
        exact hmin
      exact Or.inl hrep
    · have hle' : joined.pairing dart ≤ dart := le_of_not_ge hle
      have hrep : joined.pairing dart = radialJoinedBlueEdgeRepresentative
          source.val source.property.1 k hk site := by
        rw [min_eq_right hle'] at hmin
        exact hmin
      right
      have h := congrArg joined.pairing hrep
      rw [hinvol dart] at h
      exact h

theorem radialE5CompactSelectedDarts_blueOut_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k) :
    radialJoinedBlueSlotDart source.val source.property.1 k hk
        tile slot 0 ∈
      radialE5CompactSelectedDarts source k hk verticalTiles ↔
        radialTileBlueVertical slot = decide (tile ∈ verticalTiles) := by
  let out := radialJoinedBlueSlotDart
    source.val source.property.1 k hk tile slot 0
  have hblue : radialSourceJoinedDartIsRed
      source.val source.property.1 k hk out = false := by
    have hnot : radialSourceJoinedDartIsRed
        source.val source.property.1 k hk out ≠ true := by
      intro hred
      have hmode := (radialSourceJoinedMap_main_red_iff
        source.val source.property.1 k hk tile
        ((radialTileVertexLabelEquiv k hk).symm slot) 0).mp hred
      norm_num at hmode
    cases hcolour : radialSourceJoinedDartIsRed
      source.val source.property.1 k hk out
    · rfl
    · exact False.elim (hnot hcolour)
  rw [radialE5CompactSelectedDarts_blue_iff
    source k hk verticalTiles out hblue]
  dsimp only [out]
  have hmin := radialJoinedBlueEdgeRepresentative_min_out
    source.val source.property.1 k hk (tile, slot)
  rw [hmin]
  constructor
  · rintro ⟨site, hsite, heq⟩
    have hsiteEq : site = (tile, slot) :=
      (radialJoinedBlueEdgeRepresentative_injective
        source.val source.property.1 k hk) heq.symm
    subst site
    simpa [radialE5BlueSitesOfVerticalTiles] using hsite
  · intro hphase
    refine ⟨(tile, slot), ?_, rfl⟩
    simpa [radialE5BlueSitesOfVerticalTiles] using hphase

theorem radialE5CompactSelectedDarts_blueIn_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k) :
    radialJoinedBlueSlotDart source.val source.property.1 k hk
        tile slot 1 ∈
      radialE5CompactSelectedDarts source k hk verticalTiles ↔
        radialTileBlueVertical
          ((radialTileFinalPerm k hk).symm slot) =
            decide (tile ∈ verticalTiles) := by
  let prev := (radialTileFinalPerm k hk).symm slot
  have hpair := radialSourceJoinedMap_pairing_blue_out
    source.val source.property.1 k hk tile prev
  simp only [prev, (radialTileFinalPerm k hk).apply_symm_apply] at hpair
  rw [← hpair]
  exact (radialE5CompactSelectedDarts_pairing_iff
    source k hk verticalTiles
      (radialJoinedBlueSlotDart
        source.val source.property.1 k hk tile prev 0)).trans
    (radialE5CompactSelectedDarts_blueOut_iff
      source k hk verticalTiles tile prev)

theorem radialE5CompactSelectedDarts_mainRed
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (tile : Fin source.val.edgeCount)
    (label : RadialTileVertexLabel k) :
    radialJoinedMainDart source.val source.property.1 k hk
        tile label 2 ∈
      radialE5CompactSelectedDarts source k hk verticalTiles := by
  apply radialE5CompactSelectedDarts_red
  exact (radialSourceJoinedMap_main_red_iff
    source.val source.property.1 k hk tile label 2).mpr rfl

theorem radialE5CompactSelectedDarts_leafRed
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (port : RadialChosenGlobalPort source.val k) :
    radialIndexedTilePortLeaf source.val source.property.1 k hk port ∈
      radialE5CompactSelectedDarts source k hk verticalTiles := by
  apply radialE5CompactSelectedDarts_red
  change radialRepeatedNumericDartIsRed k hk source.val.edgeCount
    (radialRepeatedDart k hk source.val.edgeCount
      (radialRepresentativeNumbering source.val source.property.1 port.1)
      (radialLocalLeafDart k port.2)) = true
  rw [radialRepeatedNumericDartIsRed_repeatedDart]
  simp [radialTileNumericDartIsRed, radialLocalLeafDart,
    radialTileDartIsRed]

end Undec.Core.Holant.Problem
