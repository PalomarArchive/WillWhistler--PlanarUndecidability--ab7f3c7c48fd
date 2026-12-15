module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueEdgePairing
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeIndex

/-!
# Blue edge representatives of the joined radial map

Every physical blue edge is indexed by the tile and the slot of its
outgoing mode-zero dart. Its smaller numbered dart is the representative
used by the sorted Potts occurrence graph.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- A blue dart of the joined map is a mode-zero or mode-one main dart
of exactly one tile slot. Boundary leaves and mode-two darts are red. -/
theorem radialSourceJoined_blueDart_cases
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hblue : radialSourceJoinedDartIsRed code hwell k hk dart = false) :
    ∃ tile : Fin code.edgeCount, ∃ slot : RadialTileSlot k,
      dart = radialJoinedBlueSlotDart code hwell k hk tile slot 0 ∨
        dart = radialJoinedBlueSlotDart code hwell k hk tile slot 1 := by
  obtain ⟨tile, number, hnumber⟩ :=
    radialRepeatedDart_surjective k hk code.edgeCount dart
  obtain ⟨typed, rfl⟩ := (radialTileDartNumberEquiv k).surjective number
  rw [← hnumber] at hblue ⊢
  change radialRepeatedNumericDartIsRed k hk code.edgeCount
    (radialRepeatedDart k hk code.edgeCount tile
      (radialTileDartNumberEquiv k typed)) = false at hblue
  rw [radialRepeatedNumericDartIsRed_repeatedDart] at hblue
  rw [radialTileNumericDartIsRed, Equiv.symm_apply_apply] at hblue
  rcases typed with ⟨label, mode⟩ | port
  · fin_cases mode
    · refine ⟨tile, radialTileVertexLabelEquiv k hk label, Or.inl ?_⟩
      simp [radialJoinedBlueSlotDart, radialJoinedMainDart]
      rfl
    · refine ⟨tile, radialTileVertexLabelEquiv k hk label, Or.inr ?_⟩
      simp [radialJoinedBlueSlotDart, radialJoinedMainDart]
      rfl
    · simp [radialTileDartIsRed] at hblue
  · simp [radialTileDartIsRed] at hblue

/-- A fixed mode names distinct darts at distinct tile slots. -/
theorem radialJoinedBlueSlotDart_injective
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (mode : Fin 3) :
    Function.Injective
      (fun site : Fin code.edgeCount × RadialTileSlot k =>
        radialJoinedBlueSlotDart code hwell k hk site.1 site.2 mode) := by
  intro first second heq
  change radialRepeatedDart k hk code.edgeCount first.1
      (radialTileDartNumberEquiv k
        (.inl ((radialTileVertexLabelEquiv k hk).symm first.2, mode))) =
    radialRepeatedDart k hk code.edgeCount second.1
      (radialTileDartNumberEquiv k
        (.inl ((radialTileVertexLabelEquiv k hk).symm second.2, mode))) at heq
  have hpair :
      (first.1, radialTileDartNumberEquiv k
          (.inl ((radialTileVertexLabelEquiv k hk).symm first.2, mode))) =
        (second.1, radialTileDartNumberEquiv k
          (.inl ((radialTileVertexLabelEquiv k hk).symm second.2, mode))) := by
    apply radialRepeatedDart_injective k hk code.edgeCount
    exact heq
  have htile : first.1 = second.1 := (Prod.mk.inj hpair).1
  have hnumber :
      radialTileDartNumberEquiv k
          (.inl ((radialTileVertexLabelEquiv k hk).symm first.2, mode)) =
        radialTileDartNumberEquiv k
          (.inl ((radialTileVertexLabelEquiv k hk).symm second.2, mode)) :=
    (Prod.mk.inj hpair).2
  have htyped := (radialTileDartNumberEquiv k).injective hnumber
  have hlabel := (Prod.mk.inj (Sum.inl.inj htyped)).1
  have hslot : first.2 = second.2 := by
    have := congrArg (radialTileVertexLabelEquiv k hk) hlabel
    simpa using this
  exact Prod.ext htile hslot

/-- No mode-zero dart is the mode-one dart of any tile slot. -/
theorem radialJoinedBlueSlotDart_out_ne_in
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (first second : Fin code.edgeCount × RadialTileSlot k) :
    radialJoinedBlueSlotDart code hwell k hk first.1 first.2 0 ≠
      radialJoinedBlueSlotDart code hwell k hk second.1 second.2 1 := by
  intro heq
  change radialRepeatedDart k hk code.edgeCount first.1
      (radialTileDartNumberEquiv k
        (.inl ((radialTileVertexLabelEquiv k hk).symm first.2, 0))) =
    radialRepeatedDart k hk code.edgeCount second.1
      (radialTileDartNumberEquiv k
        (.inl ((radialTileVertexLabelEquiv k hk).symm second.2, 1))) at heq
  have hpair :
      (first.1, radialTileDartNumberEquiv k
          (.inl ((radialTileVertexLabelEquiv k hk).symm first.2, 0))) =
        (second.1, radialTileDartNumberEquiv k
          (.inl ((radialTileVertexLabelEquiv k hk).symm second.2, 1))) := by
    apply radialRepeatedDart_injective k hk code.edgeCount
    exact heq
  have htyped := (radialTileDartNumberEquiv k).injective
    (Prod.mk.inj hpair).2
  have hmode := (Prod.mk.inj (Sum.inl.inj htyped)).2
  exact Fin.zero_ne_one hmode

/-- The lower-numbered dart of the blue edge leaving a tile slot. -/
noncomputable def radialJoinedBlueEdgeRepresentative
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    Fin (radialSourceJoinedMap code hwell k hk).dartCount :=
  let outgoing := radialJoinedBlueSlotDart
    code hwell k hk site.1 site.2 0
  if outgoing < (radialSourceJoinedMap code hwell k hk).pairing outgoing then
    outgoing
  else
    (radialSourceJoinedMap code hwell k hk).pairing outgoing

/-- The chosen dart is an actual smaller-numbered edge representative. -/
theorem radialJoinedBlueEdgeRepresentative_lt_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    radialJoinedBlueEdgeRepresentative code hwell k hk site <
      (radialSourceJoinedMap code hwell k hk).pairing
        (radialJoinedBlueEdgeRepresentative code hwell k hk site) := by
  let joined := radialSourceJoinedMap code hwell k hk
  let outgoing := radialJoinedBlueSlotDart code hwell k hk site.1 site.2 0
  have hne : joined.pairing outgoing ≠ outgoing :=
    (radialSourceJoinedMap_wellFormed code hwell k hk).2.2 outgoing
  have hinvol : joined.pairing (joined.pairing outgoing) = outgoing :=
    (radialSourceJoinedMap_wellFormed code hwell k hk).2.1 outgoing
  by_cases hlt : outgoing < joined.pairing outgoing
  · simp [radialJoinedBlueEdgeRepresentative, joined, outgoing, hlt]
  · have hreverse : joined.pairing outgoing < outgoing := by
      have hneval : (joined.pairing outgoing).val ≠ outgoing.val := by
        intro heq
        exact hne (Fin.ext heq)
      have hnot : ¬ outgoing.val < (joined.pairing outgoing).val := by
        exact hlt ∘ Fin.lt_def.mpr
      exact Fin.lt_def.mpr (by omega)
    simpa [radialJoinedBlueEdgeRepresentative, joined, outgoing,
      hlt, hinvol] using hreverse

/-- The selected representative remains blue. -/
theorem radialJoinedBlueEdgeRepresentative_blue
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    radialSourceJoinedDartIsRed code hwell k hk
      (radialJoinedBlueEdgeRepresentative code hwell k hk site) = false := by
  let outgoing := radialJoinedBlueSlotDart code hwell k hk site.1 site.2 0
  have hout : radialSourceJoinedDartIsRed code hwell k hk outgoing = false := by
    have hnot : radialSourceJoinedDartIsRed code hwell k hk outgoing ≠ true := by
      intro hred
      have hmode := (radialSourceJoinedMap_main_red_iff
        code hwell k hk site.1
        ((radialTileVertexLabelEquiv k hk).symm site.2) 0).mp hred
      norm_num at hmode
    cases h : radialSourceJoinedDartIsRed code hwell k hk outgoing
    · rfl
    · exact False.elim (hnot h)
  by_cases hlt : outgoing <
      (radialSourceJoinedMap code hwell k hk).pairing outgoing
  · simpa [radialJoinedBlueEdgeRepresentative, outgoing, hlt] using hout
  · simpa [radialJoinedBlueEdgeRepresentative, outgoing, hlt,
      radialSourceJoinedDartIsRed_pairing] using hout

/-- Sorted edge membership is exactly the lower-dart condition. -/
theorem radialSourceJoined_sortedRepresentative_mem_iff
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount) :
    dart ∈ planarPottsSortedEdgeRepresentatives
        (radialSourceJoinedMap code hwell k hk) ↔
      dart < (radialSourceJoinedMap code hwell k hk).pairing dart := by
  rw [planarPottsSortedEdgeRepresentatives, Finset.mem_sort]
  simp [planarPottsEdgeRepresentatives]

/-- Two different tile slots never name the same physical blue edge. -/
theorem radialJoinedBlueEdgeRepresentative_injective
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Function.Injective
      (radialJoinedBlueEdgeRepresentative code hwell k hk) := by
  intro first second heq
  let joined := radialSourceJoinedMap code hwell k hk
  let outFirst := radialJoinedBlueSlotDart
    code hwell k hk first.1 first.2 0
  let outSecond := radialJoinedBlueSlotDart
    code hwell k hk second.1 second.2 0
  have hfirstPair : joined.pairing outFirst =
      radialJoinedBlueSlotDart code hwell k hk first.1
        (radialTileFinalPerm k hk first.2) 1 :=
    radialSourceJoinedMap_pairing_blue_out
      code hwell k hk first.1 first.2
  have hsecondPair : joined.pairing outSecond =
      radialJoinedBlueSlotDart code hwell k hk second.1
        (radialTileFinalPerm k hk second.2) 1 :=
    radialSourceJoinedMap_pairing_blue_out
      code hwell k hk second.1 second.2
  have hfirstTwice : joined.pairing (joined.pairing outFirst) = outFirst :=
    (radialSourceJoinedMap_wellFormed code hwell k hk).2.1 outFirst
  have hsecondTwice : joined.pairing (joined.pairing outSecond) = outSecond :=
    (radialSourceJoinedMap_wellFormed code hwell k hk).2.1 outSecond
  change (if outFirst < joined.pairing outFirst then outFirst
      else joined.pairing outFirst) =
    (if outSecond < joined.pairing outSecond then outSecond
      else joined.pairing outSecond) at heq
  by_cases hf : outFirst < joined.pairing outFirst
  · by_cases hs : outSecond < joined.pairing outSecond
    · simp only [hf, hs, ↓reduceIte] at heq
      exact radialJoinedBlueSlotDart_injective code hwell k hk 0 heq
    · simp only [hf, hs, ↓reduceIte] at heq
      rw [hsecondPair] at heq
      exact False.elim
        (radialJoinedBlueSlotDart_out_ne_in
          code hwell k hk first
          (second.1, radialTileFinalPerm k hk second.2) heq)
  · by_cases hs : outSecond < joined.pairing outSecond
    · simp only [hf, hs, ↓reduceIte] at heq
      rw [hfirstPair] at heq
      exact False.elim
        (radialJoinedBlueSlotDart_out_ne_in
          code hwell k hk second
          (first.1, radialTileFinalPerm k hk first.2) heq.symm)
    · simp only [hf, hs, ↓reduceIte] at heq
      have hout := congrArg joined.pairing heq
      rw [hfirstTwice, hsecondTwice] at hout
      exact radialJoinedBlueSlotDart_injective code hwell k hk 0 hout

/-- Every blue member of the public sorted edge list is the
representative of a tile-slot blue edge. -/
theorem radialJoinedBlueEdgeRepresentative_covers
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hsorted : dart ∈ planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedMap code hwell k hk))
    (hblue : radialSourceJoinedDartIsRed code hwell k hk dart = false) :
    ∃ site : Fin code.edgeCount × RadialTileSlot k,
      radialJoinedBlueEdgeRepresentative code hwell k hk site = dart := by
  have hlower :=
    (radialSourceJoined_sortedRepresentative_mem_iff
      code hwell k hk dart).mp hsorted
  obtain ⟨tile, slot, hout | hin⟩ :=
    radialSourceJoined_blueDart_cases code hwell k hk dart hblue
  · subst dart
    refine ⟨(tile, slot), ?_⟩
    simp [radialJoinedBlueEdgeRepresentative, hlower]
  · subst dart
    let previous := (radialTileFinalPerm k hk).symm slot
    let incoming := radialJoinedBlueSlotDart code hwell k hk tile slot 1
    let outgoing := radialJoinedBlueSlotDart
      code hwell k hk tile previous 0
    let joined := radialSourceJoinedMap code hwell k hk
    have hpair : joined.pairing outgoing = incoming := by
      simpa [previous, incoming, outgoing, joined] using
        radialSourceJoinedMap_pairing_blue_out
          code hwell k hk tile previous
    have hback : joined.pairing incoming = outgoing := by
      simpa [previous, incoming, outgoing, joined] using
        radialSourceJoinedMap_pairing_blue_in
          code hwell k hk tile slot
    have hreverse : incoming < outgoing := by
      simpa [incoming, outgoing, joined, hback] using hlower
    have hnot : ¬ outgoing < joined.pairing outgoing := by
      rw [hpair]
      exact not_lt.mpr (le_of_lt hreverse)
    refine ⟨(tile, previous), ?_⟩
    change (if outgoing < joined.pairing outgoing then outgoing
      else joined.pairing outgoing) = incoming
    rw [ite_eq_right hnot, hpair]

/-- Blue edge representatives in the same sorted list used by the
public occurrence graph. -/
abbrev RadialJoinedSortedBlueRepresentative
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :=
  { dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount //
    dart ∈ planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedMap code hwell k hk) ∧
    radialSourceJoinedDartIsRed code hwell k hk dart = false }

/-- Tile slots and public sorted blue-edge representatives are in
one-to-one correspondence, with no orientation convention on the
numeric order of the two darts. -/
noncomputable def radialJoinedSortedBlueRepresentativeEquiv
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (Fin code.edgeCount × RadialTileSlot k) ≃
      RadialJoinedSortedBlueRepresentative code hwell k hk :=
  Equiv.ofBijective
    (fun site =>
      ⟨radialJoinedBlueEdgeRepresentative code hwell k hk site,
        ⟨(radialSourceJoined_sortedRepresentative_mem_iff
            code hwell k hk _).mpr
            (radialJoinedBlueEdgeRepresentative_lt_pairing
              code hwell k hk site),
          radialJoinedBlueEdgeRepresentative_blue
            code hwell k hk site⟩⟩)
    ⟨(fun first second heq =>
        radialJoinedBlueEdgeRepresentative_injective code hwell k hk
          (congrArg Subtype.val heq)),
      (fun target => by
        obtain ⟨site, hsite⟩ :=
          radialJoinedBlueEdgeRepresentative_covers
            code hwell k hk target.1 target.2.1 target.2.2
        refine ⟨site, ?_⟩
        exact Subtype.ext hsite)⟩

/-- Position of the physical blue edge in the public sorted edge list. -/
noncomputable def radialJoinedBlueSortedIndex
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedMap code hwell k hk)).length :=
  ⟨(planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedMap code hwell k hk)).idxOf
        (radialJoinedBlueEdgeRepresentative code hwell k hk site),
    List.idxOf_lt_length_iff.mpr
      ((radialSourceJoined_sortedRepresentative_mem_iff
        code hwell k hk _).mpr
        (radialJoinedBlueEdgeRepresentative_lt_pairing
          code hwell k hk site))⟩

/-- Reading the public sorted list at this index recovers the
lower-numbered dart of the physical blue edge. -/
theorem radialJoinedBlueSortedIndex_getElem
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    (planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedMap code hwell k hk))[
        radialJoinedBlueSortedIndex code hwell k hk site] =
      radialJoinedBlueEdgeRepresentative code hwell k hk site := by
  exact List.getElem_idxOf
    ((List.idxOf_lt_length_iff).mpr
      ((radialSourceJoined_sortedRepresentative_mem_iff
        code hwell k hk _).mpr
        (radialJoinedBlueEdgeRepresentative_lt_pairing
          code hwell k hk site)))

/-- Positions in the sorted list occupied by blue edges. -/
abbrev RadialJoinedSortedBlueIndex
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :=
  { index : Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedMap code hwell k hk)).length //
    radialSourceJoinedDartIsRed code hwell k hk
      ((planarPottsSortedEdgeRepresentatives
        (radialSourceJoinedMap code hwell k hk))[index]) = false }

/-- The tile-slot blue edges are exactly the blue edge positions of
the sorted occurrence graph. -/
noncomputable def radialJoinedSortedBlueIndexEquiv
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (Fin code.edgeCount × RadialTileSlot k) ≃
      RadialJoinedSortedBlueIndex code hwell k hk :=
  Equiv.ofBijective
    (fun site =>
      ⟨radialJoinedBlueSortedIndex code hwell k hk site,
        by rw [radialJoinedBlueSortedIndex_getElem];
           exact radialJoinedBlueEdgeRepresentative_blue
             code hwell k hk site⟩)
    ⟨(fun first second heq => by
        have hvalues := congrArg
          (fun index : RadialJoinedSortedBlueIndex code hwell k hk =>
            (planarPottsSortedEdgeRepresentatives
              (radialSourceJoinedMap code hwell k hk))[index.1]) heq
        rw [radialJoinedBlueSortedIndex_getElem,
          radialJoinedBlueSortedIndex_getElem] at hvalues
        exact radialJoinedBlueEdgeRepresentative_injective
          code hwell k hk hvalues),
      (fun target => by
        let dart := (planarPottsSortedEdgeRepresentatives
          (radialSourceJoinedMap code hwell k hk))[target.1]
        have hmem : dart ∈ planarPottsSortedEdgeRepresentatives
            (radialSourceJoinedMap code hwell k hk) :=
          List.getElem_mem target.1.isLt
        obtain ⟨site, hsite⟩ :=
          radialJoinedBlueEdgeRepresentative_covers
            code hwell k hk dart hmem target.2
        refine ⟨site, ?_⟩
        apply Subtype.ext
        apply Fin.ext
        change (planarPottsSortedEdgeRepresentatives
          (radialSourceJoinedMap code hwell k hk)).idxOf
            (radialJoinedBlueEdgeRepresentative code hwell k hk site) =
          target.1.val
        rw [hsite]
        exact (Finset.sort_nodup
          (planarPottsEdgeRepresentatives
            (radialSourceJoinedMap code hwell k hk)) (· ≤ ·)).idxOf_getElem
              target.1.val target.1.isLt)⟩

/-- Transport a chosen set of tile-slot blue edges to the blue members
of the public sorted representative list. -/
noncomputable def radialJoinedSelectedBlueRepresentatives
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k)) :
    Finset (RadialJoinedSortedBlueRepresentative code hwell k hk) :=
  selected.image (radialJoinedSortedBlueRepresentativeEquiv code hwell k hk)

/-- Public representative selection is exactly tile-slot selection. -/
theorem radialJoinedSelectedBlueRepresentatives_mem_iff
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k))
    (site : Fin code.edgeCount × RadialTileSlot k) :
    radialJoinedSortedBlueRepresentativeEquiv code hwell k hk site ∈
      radialJoinedSelectedBlueRepresentatives code hwell k hk selected ↔
        site ∈ selected := by
  constructor
  · intro hmem
    obtain ⟨other, hother, heq⟩ := Finset.mem_image.mp hmem
    have hsite : other = site :=
      (radialJoinedSortedBlueRepresentativeEquiv
        code hwell k hk).injective heq
    simpa only [hsite] using hother
  · intro hmem
    exact Finset.mem_image.mpr ⟨site, hmem, rfl⟩

/-- The public blue-edge count of any selection is its tile-slot
count, including selections on joined boundary ports. -/
theorem radialJoinedSelectedBlueRepresentatives_card
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k)) :
    (radialJoinedSelectedBlueRepresentatives
      code hwell k hk selected).card = selected.card := by
  exact Finset.card_image_of_injective selected
    (radialJoinedSortedBlueRepresentativeEquiv code hwell k hk).injective

/-- Selected blue edges as positions in the actual sorted occurrence
graph edge list. -/
noncomputable def radialJoinedSelectedBlueSortedIndices
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k)) :
    Finset (Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedMap code hwell k hk)).length) :=
  selected.image (radialJoinedBlueSortedIndex code hwell k hk)

/-- Membership in the public sorted edge index set is exactly
membership of the corresponding physical blue edge. -/
theorem radialJoinedSelectedBlueSortedIndices_mem_iff
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k))
    (site : Fin code.edgeCount × RadialTileSlot k) :
    radialJoinedBlueSortedIndex code hwell k hk site ∈
      radialJoinedSelectedBlueSortedIndices code hwell k hk selected ↔
        site ∈ selected := by
  have hinjective : Function.Injective
      (radialJoinedBlueSortedIndex code hwell k hk) := by
    intro first second heq
    apply (radialJoinedSortedBlueIndexEquiv code hwell k hk).injective
    exact Subtype.ext heq
  constructor
  · intro hmem
    obtain ⟨other, hother, heq⟩ := Finset.mem_image.mp hmem
    have hsite : other = site := hinjective heq
    simpa only [hsite] using hother
  · intro hmem
    exact Finset.mem_image.mpr ⟨site, hmem, rfl⟩

/-- The public sorted-edge selection has exactly the number of
chosen tile-slot blue edges. -/
theorem radialJoinedSelectedBlueSortedIndices_card
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k)) :
    (radialJoinedSelectedBlueSortedIndices
      code hwell k hk selected).card = selected.card := by
  apply Finset.card_image_of_injective selected
  intro first second heq
  apply (radialJoinedSortedBlueIndexEquiv code hwell k hk).injective
  exact Subtype.ext heq

/-- Restrict a selected set of blue edges to one radial tile. -/
noncomputable def radialJoinedSelectedBlueAtTile
    (code : MapCode) (k : ℕ)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k))
    (tile : Fin code.edgeCount) : Finset (RadialTileSlot k) :=
  Finset.univ.filter (fun slot => (tile, slot) ∈ selected)

/-- The one-red-plus-two-blue local degree is the selected incidence
count of the actual public blue edge representatives. -/
theorem radialJoinedBlueLocalSelectedDegree_eq_publicIncidences
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k))
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k) :
    radialBlueLocalSelectedDegree k hk
        (radialJoinedSelectedBlueAtTile code k selected tile) slot =
      1 +
        (if radialJoinedSortedBlueRepresentativeEquiv
            code hwell k hk (tile, slot) ∈
              radialJoinedSelectedBlueRepresentatives
                code hwell k hk selected then 1 else 0) +
        (if radialJoinedSortedBlueRepresentativeEquiv
            code hwell k hk
              (tile, (radialTileFinalPerm k hk).symm slot) ∈
              radialJoinedSelectedBlueRepresentatives
                code hwell k hk selected then 1 else 0) := by
  simp only [radialBlueLocalSelectedDegree,
    radialJoinedSelectedBlueRepresentatives_mem_iff]
  simp [radialJoinedSelectedBlueAtTile]

/-- The same incidence equation with the public occurrence graph's
numeric sorted-edge indices. -/
theorem radialJoinedBlueLocalSelectedDegree_eq_sortedIndices
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k))
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k) :
    radialBlueLocalSelectedDegree k hk
        (radialJoinedSelectedBlueAtTile code k selected tile) slot =
      1 +
        (if radialJoinedBlueSortedIndex code hwell k hk (tile, slot) ∈
              radialJoinedSelectedBlueSortedIndices
                code hwell k hk selected then 1 else 0) +
        (if radialJoinedBlueSortedIndex code hwell k hk
              (tile, (radialTileFinalPerm k hk).symm slot) ∈
              radialJoinedSelectedBlueSortedIndices
                code hwell k hk selected then 1 else 0) := by
  simp only [radialBlueLocalSelectedDegree,
    radialJoinedSelectedBlueSortedIndices_mem_iff]
  simp [radialJoinedSelectedBlueAtTile]

end Undec.Core.Holant.Problem
