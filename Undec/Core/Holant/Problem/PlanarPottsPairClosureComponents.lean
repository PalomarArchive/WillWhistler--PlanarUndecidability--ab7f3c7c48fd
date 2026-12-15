module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SelectedPath
public import Undec.Core.Holant.Problem.PlanarPottsSubsetGraphicRank

/-!
# Pairing closure does not change selected components

The public Potts relation selects one smaller-numbered dart per edge
occurrence. Its equivalence closure already traverses that edge in
both directions. Adding the paired dart to the selected set therefore
does not change the component quotient or the graphic rank. This
works for loops and parallel edge occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Pairing-closed selection of lower edge representatives induces
exactly the same dart component relation as the representatives. -/
theorem pottsSubsetSetoid_pairedDartSelection_eq
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (hlower : selected ⊆ planarPottsEdgeRepresentatives input.val) :
    pottsSubsetSetoid input (pairedDartSelection input selected) =
      pottsSubsetSetoid input selected := by
  apply Setoid.ext
  intro first second
  change Relation.EqvGen
      (pottsSubsetStep input (pairedDartSelection input selected))
      first second ↔
    Relation.EqvGen (pottsSubsetStep input selected) first second
  constructor
  · intro h
    have hstep : Subrelation
        (pottsSubsetStep input (pairedDartSelection input selected))
        (Relation.EqvGen (pottsSubsetStep input selected)) := by
      intro a b hab
      rcases hab with hrotation | ⟨hchosen, hpair⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl hrotation)
      · subst b
        have hmin : min a (input.val.pairing a) ∈ selected := by
          simpa [pairedDartSelection] using hchosen
        by_cases hle : a ≤ input.val.pairing a
        · have ha : a ∈ selected := by
            simpa only [min_eq_left hle] using hmin
          exact Relation.EqvGen.rel _ _
            (Or.inr ⟨ha, rfl⟩)
        · have hmate : input.val.pairing a ∈ selected := by
            simpa only [min_eq_right (le_of_not_ge hle)] using hmin
          apply Relation.EqvGen.symm
          exact Relation.EqvGen.rel _ _
            (Or.inr ⟨hmate, (input.property.1.2.1 a).symm⟩)
    induction h with
    | rel a b hab => exact hstep hab
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    have hstep : Subrelation (pottsSubsetStep input selected)
        (pottsSubsetStep input (pairedDartSelection input selected)) := by
      intro a b hab
      rcases hab with hrotation | ⟨hchosen, hpair⟩
      · exact Or.inl hrotation
      · have hlowerA : a < input.val.pairing a := by
          simpa [planarPottsEdgeRepresentatives] using hlower hchosen
        have hclosure : a ∈ pairedDartSelection input selected := by
          simp [pairedDartSelection, min_eq_left hlowerA.le, hchosen]
        exact Or.inr ⟨hclosure, hpair⟩
    exact Relation.EqvGen.eqvGen_mono
      (fun _ _ hab => hstep hab) _ _ h

/-- The exact number of selected Potts components is unchanged by
selecting both physical darts of every selected edge occurrence. -/
theorem planarPottsSubsetComponentCount_pairedDartSelection_eq
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (hlower : selected ⊆ planarPottsEdgeRepresentatives input.val) :
    planarPottsSubsetComponentCount input
        (pairedDartSelection input selected) =
      planarPottsSubsetComponentCount input selected := by
  unfold planarPottsSubsetComponentCount
  rw [pottsSubsetSetoid_pairedDartSelection_eq input selected hlower]

/-- The intrinsic selected graphic rank has the same pairing-closure
invariance. -/
theorem planarPottsSubsetGraphicRank_pairedDartSelection_eq
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (hlower : selected ⊆ planarPottsEdgeRepresentatives input.val) :
    planarPottsSubsetGraphicRank input
        (pairedDartSelection input selected) =
      planarPottsSubsetGraphicRank input selected := by
  unfold planarPottsSubsetGraphicRank
  rw [planarPottsSubsetComponentCount_pairedDartSelection_eq
    input selected hlower]

/-- The representatives selected by public sorted edge positions
are all canonical lower darts. -/
theorem planarPottsSortedSelectedDarts_subset_representatives
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    planarPottsSortedSelectedDarts input selected ⊆
      planarPottsEdgeRepresentatives input.val := by
  intro dart hselected
  obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp hselected
  exact (Finset.mem_sort (· ≤ ·)).mp
    (List.getElem_mem index.isLt)

/-- The closure invariance is ready to apply directly to an official
sorted public edge subset. -/
theorem planarPottsSubsetComponentCount_sortedPairClosure_eq
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    planarPottsSubsetComponentCount input
        (pairedDartSelection input
          (planarPottsSortedSelectedDarts input selected)) =
      planarPottsSubsetComponentCount input
        (planarPottsSortedSelectedDarts input selected) :=
  planarPottsSubsetComponentCount_pairedDartSelection_eq input _
    (planarPottsSortedSelectedDarts_subset_representatives input selected)

theorem planarPottsSubsetGraphicRank_sortedPairClosure_eq
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    planarPottsSubsetGraphicRank input
        (pairedDartSelection input
          (planarPottsSortedSelectedDarts input selected)) =
      planarPottsSubsetGraphicRank input
        (planarPottsSortedSelectedDarts input selected) :=
  planarPottsSubsetGraphicRank_pairedDartSelection_eq input _
    (planarPottsSortedSelectedDarts_subset_representatives input selected)

end Undec.Core.Holant.Problem
