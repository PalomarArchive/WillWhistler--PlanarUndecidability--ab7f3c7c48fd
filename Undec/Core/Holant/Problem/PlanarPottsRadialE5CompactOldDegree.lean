module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenCompactSelection
public import Undec.Core.Holant.Problem.PlanarPottsSortedSelectedHalfEdgeDegree
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5NewVertexDegree

/-!
# Selected degree at old radial vertices

The compact radial map has trivalent tile vertices and two-dart
joined boundary-leaf vertices. Each canonical phase chooses one blue
dart at every tile vertex, and every red dart is selected. The exact
selected degree is therefore two at every old vertex. Red-only
subdivision preserves these rotation orbits and their selected darts.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

private theorem radialJoinedBlueSlotDart_mode_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k) :
    Function.Injective (radialJoinedBlueSlotDart
      source.val source.property.1 k hk tile slot) := by
  intro first second heq
  let label := (radialTileVertexLabelEquiv k hk).symm slot
  have htyped :
      (tile, (Sum.inl (label, first) : RadialTileDart k)) =
        (tile, (Sum.inl (label, second) : RadialTileDart k)) := by
    apply (radialJoinedTypedDartEquiv
      source.val source.property.1 k hk).injective
    simpa [radialJoinedBlueSlotDart, radialJoinedMainDart,
      radialJoinedTypedDartEquiv_apply, label] using heq
  exact (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj htyped).2)).2

private theorem radialTileBlueVertical_prev_flip
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileBlueVertical ((radialTileFinalPerm k hk).symm slot) =
      !radialTileBlueVertical slot := by
  have hflip := radialTileBlueVertical_final_flip k hk
    ((radialTileFinalPerm k hk).symm slot)
  rw [(radialTileFinalPerm k hk).apply_symm_apply] at hflip
  cases hprev : radialTileBlueVertical
      ((radialTileFinalPerm k hk).symm slot) <;>
    cases hcur : radialTileBlueVertical slot <;>
    simp_all

/-- The compact joined-map rotation orbit of one tile slot is
exactly its three displayed mode darts. -/
theorem radialE5CompactMain_orbit_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k)
    (dart : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount) :
    canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1) dart =
      canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1)
        (radialJoinedBlueSlotDart source.val source.property.1
          k hk tile slot 0) ↔
      ∃ mode : Fin 3,
        dart = radialJoinedBlueSlotDart source.val source.property.1
          k hk tile slot mode := by
  let rotation := (radialE5CompactInput source k hk).val.rotationPermutation
    (radialE5CompactInput source k hk).property.1
  constructor
  · intro heq
    have hsame := (canonicalOrbitIndex_eq_iff_sameCycle rotation
      dart (radialJoinedBlueSlotDart source.val source.property.1
        k hk tile slot 0)).mp heq
    obtain ⟨mode, hmode⟩ := radialSourceJoinedMap_main_orbit_modes
      source.val source.property.1 k hk tile
      ((radialTileVertexLabelEquiv k hk).symm slot) dart hsame.symm
    exact ⟨mode, hmode⟩
  · rintro ⟨mode, rfl⟩
    have hclass : radialChosenCompactDartClass
        source.val source.property.1 k hk
        (radialJoinedBlueSlotDart source.val source.property.1
          k hk tile slot mode) =
      radialChosenCompactDartClass
        source.val source.property.1 k hk
        (radialJoinedBlueSlotDart source.val source.property.1
          k hk tile slot 0) := by
      rw [radialChosenCompactDartClass_blueSlot,
        radialChosenCompactDartClass_blueSlot]
    exact (canonicalOrbitIndex_eq_iff_sameCycle rotation _ _).mpr
      (radialChosenCompactDartClass_fibre_sameCycle
        source.val source.property.1 k hk _ _ hclass)

private theorem selectedThreeFiber_card_two
    {α : Type*} [DecidableEq α]
    (selected filtered : Finset α) (dart : Fin 3 → α)
    (predicate : α → Prop)
    (hfilter : ∀ point, point ∈ filtered ↔
      point ∈ selected ∧ predicate point)
    (horbit : ∀ point, predicate point ↔
      ∃ mode : Fin 3, point = dart mode)
    (hinj : Function.Injective dart)
    (hred : dart 2 ∈ selected)
    (hblue : dart 0 ∈ selected ↔ dart 1 ∉ selected) :
    filtered.card = 2 := by
  by_cases hzero : dart 0 ∈ selected
  · have hone : dart 1 ∉ selected := hblue.mp hzero
    have hset : filtered = {dart 0, dart 2} := by
      ext point
      rw [hfilter, Finset.mem_insert, Finset.mem_singleton,
        horbit]
      constructor
      · rintro ⟨hchosen, ⟨mode, rfl⟩⟩
        fin_cases mode
        · exact Or.inl rfl
        · exact False.elim (hone hchosen)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hzero, ⟨0, rfl⟩⟩
        · exact ⟨hred, ⟨2, rfl⟩⟩
    have hne : dart 0 ≠ dart 2 := by
      intro heq
      exact (by decide : (0 : Fin 3) ≠ 2) (hinj heq)
    rw [hset]
    simp [hne]
  · have hone : dart 1 ∈ selected := by
      by_contra hnot
      exact hzero (hblue.mpr hnot)
    have hset : filtered = {dart 1, dart 2} := by
      ext point
      rw [hfilter, Finset.mem_insert, Finset.mem_singleton,
        horbit]
      constructor
      · rintro ⟨hchosen, ⟨mode, rfl⟩⟩
        fin_cases mode
        · exact False.elim (hzero hchosen)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hone, ⟨1, rfl⟩⟩
        · exact ⟨hred, ⟨2, rfl⟩⟩
    have hne : dart 1 ≠ dart 2 := by
      intro heq
      exact (by decide : (1 : Fin 3) ≠ 2) (hinj heq)
    rw [hset]
    simp [hne]

/-- Each compact trivalent tile vertex has exactly its red leg and
one of the two phase-selected blue legs. -/
theorem radialE5CompactMain_selectedOrbit_card_two
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k) :
    ((radialE5CompactSelectedDarts source k hk verticalTiles).filter
      (fun dart => canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1) dart =
        canonicalOrbitIndex
          ((radialE5CompactInput source k hk).val.rotationPermutation
            (radialE5CompactInput source k hk).property.1)
          (radialJoinedBlueSlotDart source.val source.property.1
            k hk tile slot 0))).card = 2 := by
  let selected := radialE5CompactSelectedDarts
    source k hk verticalTiles
  let dart := radialJoinedBlueSlotDart
    source.val source.property.1 k hk tile slot
  let phase := decide (tile ∈ verticalTiles)
  have hred : dart 2 ∈ selected := by
    exact radialE5CompactSelectedDarts_mainRed source k hk
      verticalTiles tile ((radialTileVertexLabelEquiv k hk).symm slot)
  have hzero : dart 0 ∈ selected ↔
      radialTileBlueVertical slot = phase := by
    exact radialE5CompactSelectedDarts_blueOut_iff
      source k hk verticalTiles tile slot
  have hone : dart 1 ∈ selected ↔
      (!radialTileBlueVertical slot) = phase := by
    simpa only [phase, radialTileBlueVertical_prev_flip] using
      (radialE5CompactSelectedDarts_blueIn_iff
        source k hk verticalTiles tile slot)
  have hblue : dart 0 ∈ selected ↔ dart 1 ∉ selected := by
    rw [hzero, hone]
    cases hvertical : radialTileBlueVertical slot <;>
      cases hphase : phase <;> simp
  let predicate : Fin (radialSourceJoinedMap source.val
      source.property.1 k hk).dartCount → Prop := fun point =>
    canonicalOrbitIndex
      ((radialE5CompactInput source k hk).val.rotationPermutation
        (radialE5CompactInput source k hk).property.1) point =
    canonicalOrbitIndex
      ((radialE5CompactInput source k hk).val.rotationPermutation
        (radialE5CompactInput source k hk).property.1) (dart 0)
  letI : DecidablePred predicate := by
    intro point
    dsimp [predicate]
    infer_instance
  have horbit (point) : predicate point ↔
      ∃ mode : Fin 3, point = dart mode :=
    radialE5CompactMain_orbit_iff source k hk tile slot point
  change (selected.filter predicate).card = 2
  exact selectedThreeFiber_card_two selected
    (selected.filter predicate) dart predicate
    (by intro point; exact Finset.mem_filter) horbit
    (radialJoinedBlueSlotDart_mode_injective source k hk tile slot)
    hred hblue

private theorem planarPottsTwoCycle_orbit_iff
    (input : PlanarPottsInput)
    (first second dart : Fin input.val.dartCount)
    (hfirst : input.val.rotation first = second)
    (hsecond : input.val.rotation second = first) :
    canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) dart =
      canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) first ↔
      dart = first ∨ dart = second := by
  let rotation := input.val.rotationPermutation input.property.1
  have hfirst' : rotation first = second := hfirst
  have hsecond' : rotation second = first := hsecond
  have htwo : rotation (rotation first) = first := by
    rw [hfirst', hsecond']
  constructor
  · intro heq
    have hcycle := (canonicalOrbitIndex_eq_iff_sameCycle
      rotation dart first).mp heq
    obtain ⟨power, hpower⟩ := hcycle.symm
    rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self
      htwo power with h | h
    · exact Or.inl (hpower.symm.trans h)
    · exact Or.inr (hpower.symm.trans (h.trans hfirst'))
  · intro h
    rcases h with rfl | h
    · rfl
    · rw [h]
      apply (canonicalOrbitIndex_eq_iff_sameCycle
        rotation second first).mpr
      have hcycle : rotation.SameCycle first second :=
        ⟨1, by simpa using hfirst'⟩
      exact hcycle.symm

private theorem selectedTwoFiber_card_two
    {α : Type*} [DecidableEq α]
    (selected filtered : Finset α) (left right : α)
    (predicate : α → Prop)
    (hfilter : ∀ point, point ∈ filtered ↔
      point ∈ selected ∧ predicate point)
    (horbit : ∀ point, predicate point ↔
      point = left ∨ point = right)
    (hleft : left ∈ selected) (hright : right ∈ selected)
    (hne : left ≠ right) : filtered.card = 2 := by
  have hset : filtered = {left, right} := by
    ext point
    rw [hfilter, Finset.mem_insert, Finset.mem_singleton, horbit]
    constructor
    · exact And.right
    · rintro (rfl | rfl)
      · exact ⟨hleft, Or.inl rfl⟩
      · exact ⟨hright, Or.inr rfl⟩
  rw [hset]
  simp [hne]

/-- A joined source-leaf rotation vertex contains exactly the two
physical boundary-leaf darts of its source-rotation pair. -/
theorem radialE5CompactJoinedLeaf_orbit_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (site : RadialChosenLeafSite source.val k)
    (dart : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount) :
    canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1) dart =
      canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1)
        (radialIndexedTilePortLeaf source.val source.property.1
          k hk (radialChosenLeafLeftPort
            source.val source.property.1 k site)) ↔
      dart = radialIndexedTilePortLeaf source.val source.property.1
          k hk (radialChosenLeafLeftPort
            source.val source.property.1 k site) ∨
        dart = radialIndexedTilePortLeaf source.val source.property.1
          k hk (radialChosenLeafRightPort
            source.val source.property.1 k site) := by
  let left := radialIndexedTilePortLeaf source.val source.property.1
    k hk (radialChosenLeafLeftPort source.val source.property.1 k site)
  let right := radialIndexedTilePortLeaf source.val source.property.1
    k hk (radialChosenLeafRightPort source.val source.property.1 k site)
  have hleft : (radialE5CompactInput source k hk).val.rotation left =
      right := by
    have h := radialSourceJoinedMap_rotation_leafPort
      source.val source.property.1 k hk
      (radialChosenLeafLeftPort source.val source.property.1 k site)
    rw [radialChosenLeafPortPairing_left] at h
    exact h
  have hright : (radialE5CompactInput source k hk).val.rotation right =
      left := by
    have h := radialSourceJoinedMap_rotation_leafPort
      source.val source.property.1 k hk
      (radialChosenLeafRightPort source.val source.property.1 k site)
    rw [radialChosenLeafPortPairing_right] at h
    exact h
  exact planarPottsTwoCycle_orbit_iff
    (radialE5CompactInput source k hk) left right dart hleft hright

/-- Both selected red legs occupy the two-dart joined source-leaf
vertex, so its selected degree is exactly two. -/
theorem radialE5CompactJoinedLeaf_selectedOrbit_card_two
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (site : RadialChosenLeafSite source.val k) :
    ((radialE5CompactSelectedDarts source k hk verticalTiles).filter
      (fun dart => canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1) dart =
        canonicalOrbitIndex
          ((radialE5CompactInput source k hk).val.rotationPermutation
            (radialE5CompactInput source k hk).property.1)
          (radialIndexedTilePortLeaf source.val source.property.1
            k hk (radialChosenLeafLeftPort
              source.val source.property.1 k site)))).card = 2 := by
  let leftPort := radialChosenLeafLeftPort
    source.val source.property.1 k site
  let rightPort := radialChosenLeafRightPort
    source.val source.property.1 k site
  let left := radialIndexedTilePortLeaf source.val source.property.1
    k hk leftPort
  let right := radialIndexedTilePortLeaf source.val source.property.1
    k hk rightPort
  let selected := radialE5CompactSelectedDarts
    source k hk verticalTiles
  have hleft : left ∈ selected :=
    radialE5CompactSelectedDarts_leafRed
      source k hk verticalTiles leftPort
  have hright : right ∈ selected :=
    radialE5CompactSelectedDarts_leafRed
      source k hk verticalTiles rightPort
  have hne : left ≠ right := by
    intro heq
    have hport := (radialIndexedTilePortLeaf_injective
      source.val source.property.1 k hk) heq
    have hraw : (site, false) =
        ((source.val.rotation site.1, site.2), true) := by
      exact (radialIndexedTilePortEquiv
        source.val source.property.1 k).injective hport
    exact Bool.false_ne_true (congrArg Prod.snd hraw)
  let predicate : Fin (radialSourceJoinedMap source.val
      source.property.1 k hk).dartCount → Prop := fun dart =>
    canonicalOrbitIndex
      ((radialE5CompactInput source k hk).val.rotationPermutation
        (radialE5CompactInput source k hk).property.1) dart =
    canonicalOrbitIndex
      ((radialE5CompactInput source k hk).val.rotationPermutation
        (radialE5CompactInput source k hk).property.1) left
  letI : DecidablePred predicate := by
    intro point
    dsimp [predicate]
    infer_instance
  have horbit (point) : predicate point ↔
      point = left ∨ point = right :=
    radialE5CompactJoinedLeaf_orbit_iff source k hk site point
  change (selected.filter predicate).card = 2
  exact selectedTwoFiber_card_two selected
    (selected.filter predicate) left right predicate
    (by intro point; exact Finset.mem_filter) horbit hleft hright hne

end Undec.Core.Holant.Problem
