module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueRepresentativeIndex
public import Undec.Core.Holant.Problem.PlanarPottsRadialRedSubdivisionBlue
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5Input

/-!
# Blue representative transport through red-only E5 subdivision

Selective series subdivision appends darts and keeps the original dart
numbers. A compact blue edge keeps its pairing, so its smaller-numbered
representative remains a representative in the red-subdivided map. Its
position in the sorted edge list may change when red edges are split.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- The retained dart of a compact blue-edge representative in the
red-subdivided public map. -/
noncomputable def radialStretchedBlueRepresentative
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    Fin (radialSourceJoinedRedSubdivisionInput
      code hwell k hk hplane extra).val.dartCount :=
  (radialSourceJoinedRedSubdivisionState
    code hwell k hk hplane extra).oldDart
      (radialJoinedBlueEdgeRepresentative code hwell k hk site)

/-- Red-only subdivision preserves the physical pairing of this blue
edge in the public map. -/
theorem radialStretchedBlueRepresentative_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    let state := radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra
    state.input.val.pairing
        (radialStretchedBlueRepresentative
          code hwell k hk hplane extra site) =
      state.oldDart ((radialSourceJoinedMap code hwell k hk).pairing
        (radialJoinedBlueEdgeRepresentative code hwell k hk site)) := by
  have hblue := radialJoinedBlueEdgeRepresentative_blue
    code hwell k hk site
  exact radialSourceJoinedRedSubdivision_pairing_blue
    code hwell k hk hplane extra
    (radialJoinedBlueEdgeRepresentative code hwell k hk site) hblue

/-- The original numeric label of the blue representative is retained. -/
theorem radialStretchedBlueRepresentative_val
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    (radialStretchedBlueRepresentative
      code hwell k hk hplane extra site).val =
      (radialJoinedBlueEdgeRepresentative code hwell k hk site).val := by
  exact (radialSourceJoinedRedSubdivisionState
    code hwell k hk hplane extra).oldDart_val _

/-- A retained compact blue representative is still the lower dart
of the same edge after every red-only subdivision. -/
theorem radialStretchedBlueRepresentative_lt_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    radialStretchedBlueRepresentative code hwell k hk hplane extra site <
      (radialSourceJoinedRedSubdivisionInput
        code hwell k hk hplane extra).val.pairing
          (radialStretchedBlueRepresentative
            code hwell k hk hplane extra site) := by
  let state := radialSourceJoinedRedSubdivisionState
    code hwell k hk hplane extra
  have hcompact := radialJoinedBlueEdgeRepresentative_lt_pairing
    code hwell k hk site
  have hvalue :
      (state.oldDart
        (radialJoinedBlueEdgeRepresentative code hwell k hk site)).val <
      (state.oldDart
        ((radialSourceJoinedMap code hwell k hk).pairing
          (radialJoinedBlueEdgeRepresentative code hwell k hk site))).val := by
    simpa only [state.oldDart_val] using (Fin.lt_def.mp hcompact)
  change state.oldDart
      (radialJoinedBlueEdgeRepresentative code hwell k hk site) <
    state.input.val.pairing
      (state.oldDart
        (radialJoinedBlueEdgeRepresentative code hwell k hk site))
  have hpair := radialStretchedBlueRepresentative_pairing
    code hwell k hk hplane extra site
  change state.input.val.pairing
      (state.oldDart
        (radialJoinedBlueEdgeRepresentative code hwell k hk site)) =
    state.oldDart ((radialSourceJoinedMap code hwell k hk).pairing
      (radialJoinedBlueEdgeRepresentative code hwell k hk site)) at hpair
  rw [hpair]
  exact Fin.lt_def.mpr hvalue

/-- Each compact blue edge stays in the final public sorted edge
representative list. -/
theorem radialStretchedBlueRepresentative_mem_sorted
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    radialStretchedBlueRepresentative code hwell k hk hplane extra site ∈
      planarPottsSortedEdgeRepresentatives
        (radialSourceJoinedRedSubdivisionInput
          code hwell k hk hplane extra).val := by
  rw [planarPottsSortedEdgeRepresentatives, Finset.mem_sort]
  simp [planarPottsEdgeRepresentatives,
    radialStretchedBlueRepresentative_lt_pairing]

/-- Distinct compact blue edges remain distinct after red-only
subdivision. -/
theorem radialStretchedBlueRepresentative_injective
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ) :
    Function.Injective
      (radialStretchedBlueRepresentative
        code hwell k hk hplane extra) := by
  intro first second heq
  change (radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra).oldDart
        (radialJoinedBlueEdgeRepresentative code hwell k hk first) =
    (radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra).oldDart
        (radialJoinedBlueEdgeRepresentative code hwell k hk second) at heq
  have hold :=
    (radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra).oldDart_injective heq
  exact radialJoinedBlueEdgeRepresentative_injective
    code hwell k hk hold

/-- Position of one retained blue edge in the final public sorted
edge list. The rank is recomputed after the red subdivisions. -/
noncomputable def radialStretchedBlueSortedIndex
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedRedSubdivisionInput
        code hwell k hk hplane extra).val).length :=
  ⟨(planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedRedSubdivisionInput
        code hwell k hk hplane extra).val).idxOf
        (radialStretchedBlueRepresentative
          code hwell k hk hplane extra site),
    List.idxOf_lt_length_iff.mpr
      (radialStretchedBlueRepresentative_mem_sorted
        code hwell k hk hplane extra site)⟩

/-- Looking up the final sorted position recovers the retained blue
edge's representative dart. -/
theorem radialStretchedBlueSortedIndex_getElem
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    (planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedRedSubdivisionInput
        code hwell k hk hplane extra).val)[
        radialStretchedBlueSortedIndex
          code hwell k hk hplane extra site] =
      radialStretchedBlueRepresentative
        code hwell k hk hplane extra site := by
  exact List.getElem_idxOf
    ((List.idxOf_lt_length_iff).mpr
      (radialStretchedBlueRepresentative_mem_sorted
        code hwell k hk hplane extra site))

/-- Red subdivisions preserve distinctness of the final public
sorted positions of blue edges. -/
theorem radialStretchedBlueSortedIndex_injective
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ) :
    Function.Injective
      (radialStretchedBlueSortedIndex
        code hwell k hk hplane extra) := by
  intro first second heq
  have hvalues := congrArg
    (fun index =>
      (planarPottsSortedEdgeRepresentatives
        (radialSourceJoinedRedSubdivisionInput
          code hwell k hk hplane extra).val)[index]) heq
  rw [radialStretchedBlueSortedIndex_getElem,
    radialStretchedBlueSortedIndex_getElem] at hvalues
  exact radialStretchedBlueRepresentative_injective
    code hwell k hk hplane extra hvalues

/-- A selection of physical blue edges has the same count when
addressed by final public sorted edge indices. -/
theorem radialStretchedBlueSortedIndex_selected_card
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k)) :
    (selected.image (radialStretchedBlueSortedIndex
      code hwell k hk hplane extra)).card = selected.card :=
  Finset.card_image_of_injective selected
    (radialStretchedBlueSortedIndex_injective
      code hwell k hk hplane extra)

/-- Final sorted positions whose dart is the retained copy of a
compact blue representative. -/
abbrev RadialStretchedRetainedBlueIndex
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ) :=
  { index : Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedRedSubdivisionInput
        code hwell k hk hplane extra).val).length //
    ∃ compactDart : Fin (radialSourceJoinedMap code hwell k hk).dartCount,
      compactDart ∈ planarPottsSortedEdgeRepresentatives
        (radialSourceJoinedMap code hwell k hk) ∧
      radialSourceJoinedDartIsRed code hwell k hk compactDart = false ∧
      (planarPottsSortedEdgeRepresentatives
        (radialSourceJoinedRedSubdivisionInput
          code hwell k hk hplane extra).val)[index] =
        (radialSourceJoinedRedSubdivisionState
          code hwell k hk hplane extra).oldDart compactDart }

/-- Every retained compact blue representative, and only such a
representative, occupies one final sorted edge position. -/
noncomputable def radialStretchedRetainedBlueIndexEquiv
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ) :
    (Fin code.edgeCount × RadialTileSlot k) ≃
      RadialStretchedRetainedBlueIndex
        code hwell k hk hplane extra :=
  Equiv.ofBijective
    (fun site =>
      ⟨radialStretchedBlueSortedIndex
        code hwell k hk hplane extra site,
        ⟨radialJoinedBlueEdgeRepresentative code hwell k hk site,
          (radialSourceJoined_sortedRepresentative_mem_iff
            code hwell k hk _).mpr
              (radialJoinedBlueEdgeRepresentative_lt_pairing
                code hwell k hk site),
          radialJoinedBlueEdgeRepresentative_blue
            code hwell k hk site,
          by rw [radialStretchedBlueSortedIndex_getElem]; rfl⟩⟩)
    ⟨(fun first second heq =>
        radialStretchedBlueSortedIndex_injective
          code hwell k hk hplane extra
          (congrArg Subtype.val heq)),
      (fun target => by
        obtain ⟨compactDart, hsorted, hblue, htarget⟩ := target.2
        obtain ⟨site, hsite⟩ :=
          radialJoinedBlueEdgeRepresentative_covers
            code hwell k hk compactDart hsorted hblue
        refine ⟨site, ?_⟩
        apply Subtype.ext
        apply Fin.ext
        change (planarPottsSortedEdgeRepresentatives
          (radialSourceJoinedRedSubdivisionInput
            code hwell k hk hplane extra).val).idxOf
              (radialStretchedBlueRepresentative
                code hwell k hk hplane extra site) = target.1.val
        have hvalue : radialStretchedBlueRepresentative
            code hwell k hk hplane extra site =
              (planarPottsSortedEdgeRepresentatives
                (radialSourceJoinedRedSubdivisionInput
                  code hwell k hk hplane extra).val)[target.1] := by
          change (radialSourceJoinedRedSubdivisionState
              code hwell k hk hplane extra).oldDart
                (radialJoinedBlueEdgeRepresentative code hwell k hk site) = _
          rw [hsite]
          exact htarget.symm
        rw [hvalue]
        exact (Finset.sort_nodup
          (planarPottsEdgeRepresentatives
            (radialSourceJoinedRedSubdivisionInput
              code hwell k hk hplane extra).val) (· ≤ ·)).idxOf_getElem
                target.1.val target.1.isLt)⟩

/-- Selected physical blue edges, addressed by final sorted edge
indices after all red subdivisions. -/
noncomputable def radialStretchedSelectedBlueSortedIndices
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k)) :
    Finset (Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedRedSubdivisionInput
        code hwell k hk hplane extra).val).length) :=
  selected.image (radialStretchedBlueSortedIndex
    code hwell k hk hplane extra)

/-- Selection by final sorted index agrees with selection by tile
slot. -/
theorem radialStretchedSelectedBlueSortedIndices_mem_iff
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k))
    (site : Fin code.edgeCount × RadialTileSlot k) :
    radialStretchedBlueSortedIndex code hwell k hk hplane extra site ∈
      radialStretchedSelectedBlueSortedIndices
        code hwell k hk hplane extra selected ↔
      site ∈ selected := by
  constructor
  · intro hmem
    obtain ⟨other, hother, heq⟩ := Finset.mem_image.mp hmem
    have hsite : other = site :=
      radialStretchedBlueSortedIndex_injective
        code hwell k hk hplane extra heq
    simpa only [hsite] using hother
  · intro hmem
    exact Finset.mem_image.mpr ⟨site, hmem, rfl⟩

/-- The selected blue-edge incidence count at an old trivalent
vertex, expressed with final E5 sorted edge indices. -/
theorem radialStretchedBlueLocalSelectedDegree_eq_sortedIndices
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (selected : Finset (Fin code.edgeCount × RadialTileSlot k))
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k) :
    radialBlueLocalSelectedDegree k hk
        (radialJoinedSelectedBlueAtTile code k selected tile) slot =
      1 +
        (if radialStretchedBlueSortedIndex code hwell k hk hplane extra
              (tile, slot) ∈
              radialStretchedSelectedBlueSortedIndices
                code hwell k hk hplane extra selected then 1 else 0) +
        (if radialStretchedBlueSortedIndex code hwell k hk hplane extra
              (tile, (radialTileFinalPerm k hk).symm slot) ∈
              radialStretchedSelectedBlueSortedIndices
                code hwell k hk hplane extra selected then 1 else 0) := by
  simp only [radialBlueLocalSelectedDegree,
    radialStretchedSelectedBlueSortedIndices_mem_iff]
  simp [radialJoinedSelectedBlueAtTile]

/-- The E5 input uses this exact red-only subdivision, so each
compact blue edge appears at a final sorted edge position. -/
theorem radialE5BlueRepresentative_mem_sorted
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (site : Fin source.val.edgeCount × RadialTileSlot k) :
    radialStretchedBlueRepresentative source.val source.property.1 k hk
        (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk)
        (pottsE5RedPathLength k source.val.edgeCount - 1) site ∈
      planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val := by
  exact radialStretchedBlueRepresentative_mem_sorted
    source.val source.property.1 k hk
    (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk)
    (pottsE5RedPathLength k source.val.edgeCount - 1) site

end Undec.Core.Holant.Problem
