module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5BlueRepresentativeTransport
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedPathClassifier

/-!
# Blue and red origins of final E5 edge representatives

Every final sorted representative is either the retained copy of a
compact blue representative, an old compact red dart, or a dart on a
named appended red-path block. The last two cases record red origin;
the pairing table for their path edges is separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- A final dart originates on a compact red edge or on a named
appended red-path block. -/
def RadialE5RedRepresentativeOrigin
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount) : Prop :=
  (∃ old : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount,
    radialSourceJoinedDartIsRed source.val source.property.1 k hk old = true ∧
      dart.val = old.val) ∨
  (∃ redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))),
    ∃ step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1),
      dart = radialE5RedBlockRoot source k hk redSite step ∨
        dart = radialE5RedBlockLeaf source k hk redSite step)

/-- The final red-only writer creates no fourth kind of sorted edge
representative. The blue case is identified by the physical tile slot. -/
theorem radialE5SortedRepresentative_blue_or_redOrigin
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount)
    (hsorted : dart ∈ planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val) :
    (∃ site : Fin source.val.edgeCount × RadialTileSlot k,
      dart = radialStretchedBlueRepresentative source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk)
        (pottsE5RedPathLength k source.val.edgeCount - 1) site) ∨
      RadialE5RedRepresentativeOrigin source k hk dart := by
  let hplane := radialSourceJoinedMap_isPlane_of_source
    source.val source.property k hk
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  let state := radialSourceJoinedRedSubdivisionState source.val
    source.property.1 k hk hplane extra
  have hlower : dart < (radialSourceE5Input source k hk).val.pairing dart := by
    rw [planarPottsSortedEdgeRepresentatives, Finset.mem_sort] at hsorted
    simpa [planarPottsEdgeRepresentatives] using hsorted
  rcases radialE5OutputDart_cases source k hk dart with
    ⟨old, hold⟩ | ⟨redSite, step, hroot | hleaf⟩
  · cases hcolour : radialSourceJoinedDartIsRed
      source.val source.property.1 k hk old
    · have hdart : dart = state.oldDart old := by
        apply Fin.ext
        simpa only [state.oldDart_val] using hold
      have hpair := radialSourceJoinedRedSubdivision_pairing_blue
        source.val source.property.1 k hk hplane extra old hcolour
      change state.input.val.pairing (state.oldDart old) =
        state.oldDart
          ((radialSourceJoinedMap source.val source.property.1 k hk).pairing old)
        at hpair
      rw [hdart] at hlower
      change state.oldDart old <
        state.input.val.pairing (state.oldDart old) at hlower
      have hcompactLower :
          old < (radialSourceJoinedMap source.val source.property.1 k hk).pairing old := by
        rw [hpair] at hlower
        apply Fin.lt_def.mpr
        simpa only [state.oldDart_val] using (Fin.lt_def.mp hlower)
      obtain ⟨site, hsite⟩ :=
        radialJoinedBlueEdgeRepresentative_covers
          source.val source.property.1 k hk old
          ((radialSourceJoined_sortedRepresentative_mem_iff
            source.val source.property.1 k hk old).mpr hcompactLower)
          hcolour
      left
      refine ⟨site, ?_⟩
      apply Fin.ext
      rw [radialStretchedBlueRepresentative_val, hsite]
      exact hold
    · exact Or.inr (Or.inl ⟨old, hcolour, hold⟩)
  · exact Or.inr (Or.inr ⟨redSite, step, Or.inl hroot⟩)
  · exact Or.inr (Or.inr ⟨redSite, step, Or.inr hleaf⟩)

/-- A retained compact blue representative cannot be an old red dart
or a newly appended red-path dart. -/
theorem radialE5BlueRepresentative_not_redOrigin
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (site : Fin source.val.edgeCount × RadialTileSlot k) :
    ¬ RadialE5RedRepresentativeOrigin source k hk
      (radialStretchedBlueRepresentative source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk)
        (pottsE5RedPathLength k source.val.edgeCount - 1) site) := by
  intro horigin
  let blue := radialStretchedBlueRepresentative
    source.val source.property.1 k hk
    (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk)
    (pottsE5RedPathLength k source.val.edgeCount - 1) site
  have hblueVal : blue.val =
      (radialJoinedBlueEdgeRepresentative
        source.val source.property.1 k hk site).val :=
    radialStretchedBlueRepresentative_val source.val source.property.1
      k hk (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk)
      (pottsE5RedPathLength k source.val.edgeCount - 1) site
  rcases horigin with ⟨old, hred, hold⟩ |
    ⟨redSite, step, hroot | hleaf⟩
  · have heq : radialJoinedBlueEdgeRepresentative
        source.val source.property.1 k hk site = old :=
      Fin.ext (hblueVal.symm.trans hold)
    have hblue := radialJoinedBlueEdgeRepresentative_blue
      source.val source.property.1 k hk site
    rw [heq, hred] at hblue
    cases hblue
  · have hsmall :=
      (radialJoinedBlueEdgeRepresentative
        source.val source.property.1 k hk site).isLt
    have hrootVal := congrArg Fin.val hroot
    rw [radialE5RedBlockRoot_val] at hrootVal
    omega
  · have hsmall :=
      (radialJoinedBlueEdgeRepresentative
        source.val source.property.1 k hk site).isLt
    have hleafVal := congrArg Fin.val hleaf
    rw [radialE5RedBlockLeaf_val] at hleafVal
    omega

/-- On the actual final sorted list, retained blue and red origin
form a disjoint exhaustive partition. -/
theorem radialE5SortedRepresentative_blue_iff_not_redOrigin
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount)
    (hsorted : dart ∈ planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val) :
    (∃ site : Fin source.val.edgeCount × RadialTileSlot k,
      dart = radialStretchedBlueRepresentative source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk)
        (pottsE5RedPathLength k source.val.edgeCount - 1) site) ↔
      ¬ RadialE5RedRepresentativeOrigin source k hk dart := by
  constructor
  · rintro ⟨site, rfl⟩
    exact radialE5BlueRepresentative_not_redOrigin source k hk site
  · intro hnot
    rcases radialE5SortedRepresentative_blue_or_redOrigin
      source k hk dart hsorted with hblue | hred
    · exact hblue
    · exact False.elim (hnot hred)

end Undec.Core.Holant.Problem
