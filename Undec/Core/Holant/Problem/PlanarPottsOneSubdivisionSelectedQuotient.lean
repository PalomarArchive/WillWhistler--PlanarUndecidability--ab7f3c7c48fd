module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideOrbits
public import Undec.Core.Holant.Problem.PlanarPottsSubsetComponents
public import Undec.Core.Holant.Source.FiniteRelationSurjectiveQuotient
public import Mathlib.Tactic

/-!
# Selected components under one series subdivision

When the subdivided edge is selected, its two new edges and the new
two-dart vertex contract to the old selected edge. This one-step
quotient is the local construction used for selective red subdivision.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Select the old darts and both new darts after splitting a
selected edge. -/
def oneSubdivisionSelectedDarts
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount)) :
    Finset (Fin (seriesSubdividePlanarPottsInput input site).val.dartCount) :=
  selected.image (pendantOldDart input.val) ∪
    {pendantRootDart input.val, pendantLeafDart input.val}

/-- Contract the appended two-dart vertex to the old site dart. -/
def oneSubdivisionContractDart
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (dart : Fin (seriesSubdividePlanarPottsInput input site).val.dartCount) :
    Fin input.val.dartCount :=
  if h : dart.val < input.val.dartCount then ⟨dart.val, h⟩ else site

@[simp] theorem oneSubdivisionContractDart_old
    (input : PlanarPottsInput) (site dart : Fin input.val.dartCount) :
    oneSubdivisionContractDart input site
      (pendantOldDart input.val dart) = dart := by
  simp [oneSubdivisionContractDart, pendantOldDart]

@[simp] theorem oneSubdivisionContractDart_root
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    oneSubdivisionContractDart input site
      (pendantRootDart input.val) = site := by
  simp [oneSubdivisionContractDart, pendantRootDart]

@[simp] theorem oneSubdivisionContractDart_leaf
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    oneSubdivisionContractDart input site
      (pendantLeafDart input.val) = site := by
  simp [oneSubdivisionContractDart, pendantLeafDart]

theorem oneSubdivisionContractDart_surjective
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    Function.Surjective (oneSubdivisionContractDart input site) := by
  intro dart
  exact ⟨pendantOldDart input.val dart, by simp⟩

@[simp] theorem oneSubdivisionSelectedDarts_old
    (input : PlanarPottsInput) (site dart : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount)) :
    pendantOldDart input.val dart ∈
      oneSubdivisionSelectedDarts input site selected ↔
        dart ∈ selected := by
  change pendantOldDart input.val dart ∈
      selected.image (pendantOldDart input.val) ∪
        {pendantRootDart input.val, pendantLeafDart input.val} ↔ _
  have hroot : pendantOldDart input.val dart ≠
      pendantRootDart input.val := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [pendantOldDart, pendantRootDart] at hval
    omega
  have hleaf : pendantOldDart input.val dart ≠
      pendantLeafDart input.val := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [pendantOldDart, pendantLeafDart] at hval
    omega
  have himage : pendantOldDart input.val dart ∈
      selected.image (pendantOldDart input.val) ↔
        dart ∈ selected := by
    simp [Finset.mem_image, pendantOldDart]
  rw [Finset.mem_union, himage]
  simp [hroot, hleaf]

@[simp] theorem oneSubdivisionSelectedDarts_root
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount)) :
    pendantRootDart input.val ∈
      oneSubdivisionSelectedDarts input site selected := by
  change pendantRootDart input.val ∈
    selected.image (pendantOldDart input.val) ∪
      {pendantRootDart input.val, pendantLeafDart input.val}
  simp

@[simp] theorem oneSubdivisionSelectedDarts_leaf
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount)) :
    pendantLeafDart input.val ∈
      oneSubdivisionSelectedDarts input site selected := by
  change pendantLeafDart input.val ∈
    selected.image (pendantOldDart input.val) ∪
      {pendantRootDart input.val, pendantLeafDart input.val}
  simp

/-- Every selected edge or rotation step in the split map contracts
to a path in the old selected map. -/
theorem oneSubdivisionSelectedStep_forward
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount))
    (hsite : site ∈ selected)
    (a b : Fin (seriesSubdividePlanarPottsInput input site).val.dartCount)
    (hstep : pottsSubsetStep
      (seriesSubdividePlanarPottsInput input site)
      (oneSubdivisionSelectedDarts input site selected) a b) :
    Relation.EqvGen (pottsSubsetStep input selected)
      (oneSubdivisionContractDart input site a)
      (oneSubdivisionContractDart input site b) := by
  rcases hstep with hrotation | ⟨hselected, hpair⟩
  · subst b
    rcases pendantDart_cases input.val a with ⟨old, rfl⟩ | rfl | rfl
    · simp only [seriesSubdividePlanarPottsInput,
        seriesSubdivideMapCode, seriesSubdivideRotation_old,
        oneSubdivisionContractDart_old]
      exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · rw [oneSubdivisionContractDart_root]
      change Relation.EqvGen (pottsSubsetStep input selected) site
        (oneSubdivisionContractDart input site
          (seriesSubdivideRotation input.val
            (pendantRootDart input.val)))
      rw [seriesSubdivideRotation_root, oneSubdivisionContractDart_leaf]
      exact Relation.EqvGen.refl _
    · rw [oneSubdivisionContractDart_leaf]
      change Relation.EqvGen (pottsSubsetStep input selected) site
        (oneSubdivisionContractDart input site
          (seriesSubdivideRotation input.val
            (pendantLeafDart input.val)))
      rw [seriesSubdivideRotation_leaf, oneSubdivisionContractDart_root]
      exact Relation.EqvGen.refl _
  · subst b
    rcases pendantDart_cases input.val a with ⟨old, rfl⟩ | rfl | rfl
    · have hold : old ∈ selected :=
        (oneSubdivisionSelectedDarts_old input site old selected).mp hselected
      rw [oneSubdivisionContractDart_old]
      by_cases hsiteOld : old = site
      · subst old
        change Relation.EqvGen (pottsSubsetStep input selected) site
          (oneSubdivisionContractDart input site
            (seriesSubdividePairing input.val site
              (pendantOldDart input.val site)))
        rw [seriesSubdividePairing_site input.val input.property.1 site,
          oneSubdivisionContractDart_root]
        exact Relation.EqvGen.refl _
      · by_cases hpartner : old = input.val.pairing site
        · subst old
          change Relation.EqvGen (pottsSubsetStep input selected)
            (input.val.pairing site)
            (oneSubdivisionContractDart input site
              (seriesSubdividePairing input.val site
                (pendantOldDart input.val (input.val.pairing site))))
          rw [seriesSubdividePairing_partner,
            oneSubdivisionContractDart_leaf]
          exact Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ (Or.inr ⟨hsite, rfl⟩))
        · change Relation.EqvGen (pottsSubsetStep input selected) old
            (oneSubdivisionContractDart input site
              (seriesSubdividePairing input.val site
                (pendantOldDart input.val old)))
          rw [seriesSubdividePairing_old_other input.val
            input.property.1 site old hsiteOld hpartner,
            oneSubdivisionContractDart_old]
          exact Relation.EqvGen.rel _ _ (Or.inr ⟨hold, rfl⟩)
    · rw [oneSubdivisionContractDart_root]
      change Relation.EqvGen (pottsSubsetStep input selected) site
        (oneSubdivisionContractDart input site
          (seriesSubdividePairing input.val site
            (pendantRootDart input.val)))
      rw [seriesSubdividePairing_root input.val input.property.1 site,
        oneSubdivisionContractDart_old]
      exact Relation.EqvGen.refl _
    · rw [oneSubdivisionContractDart_leaf]
      change Relation.EqvGen (pottsSubsetStep input selected) site
        (oneSubdivisionContractDart input site
          (seriesSubdividePairing input.val site
            (pendantLeafDart input.val)))
      rw [seriesSubdividePairing_leaf, oneSubdivisionContractDart_old]
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨hsite, rfl⟩)

/-- The selected old edge lifts to the three-step path through the
new two-dart vertex. -/
theorem oneSubdivisionSplitEdge_connected
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount))
    (hsite : site ∈ selected) :
    Relation.EqvGen
      (pottsSubsetStep (seriesSubdividePlanarPottsInput input site)
        (oneSubdivisionSelectedDarts input site selected))
      (pendantOldDart input.val site)
      (pendantOldDart input.val (input.val.pairing site)) := by
  let output := seriesSubdividePlanarPottsInput input site
  let chosen := oneSubdivisionSelectedDarts input site selected
  have hfirst : Relation.EqvGen (pottsSubsetStep output chosen)
      (pendantOldDart input.val site)
      (pendantRootDart input.val) := by
    apply Relation.EqvGen.rel
    right
    refine ⟨(oneSubdivisionSelectedDarts_old input site site selected).mpr
      hsite, ?_⟩
    change pendantRootDart input.val =
      seriesSubdividePairing input.val site (pendantOldDart input.val site)
    exact (seriesSubdividePairing_site input.val input.property.1 site).symm
  have hmiddle : Relation.EqvGen (pottsSubsetStep output chosen)
      (pendantRootDart input.val)
      (pendantLeafDart input.val) := by
    apply Relation.EqvGen.rel
    left
    change pendantLeafDart input.val =
      seriesSubdivideRotation input.val (pendantRootDart input.val)
    exact (seriesSubdivideRotation_root input.val).symm
  have hlast : Relation.EqvGen (pottsSubsetStep output chosen)
      (pendantLeafDart input.val)
      (pendantOldDart input.val (input.val.pairing site)) := by
    apply Relation.EqvGen.rel
    right
    refine ⟨oneSubdivisionSelectedDarts_leaf input site selected, ?_⟩
    change pendantOldDart input.val (input.val.pairing site) =
      seriesSubdividePairing input.val site (pendantLeafDart input.val)
    exact (seriesSubdividePairing_leaf input.val site).symm
  exact Relation.EqvGen.trans _ _ _ hfirst
    (Relation.EqvGen.trans _ _ _ hmiddle hlast)

/-- Every generator of the old selected relation lifts to a path
between its old dart copies in the split map. -/
theorem oneSubdivisionSelectedStep_backward
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount))
    (hsite : site ∈ selected)
    (x y : Fin input.val.dartCount)
    (hstep : pottsSubsetStep input selected x y) :
    Relation.EqvGen
      (pottsSubsetStep (seriesSubdividePlanarPottsInput input site)
        (oneSubdivisionSelectedDarts input site selected))
      (pendantOldDart input.val x)
      (pendantOldDart input.val y) := by
  rcases hstep with hrotation | ⟨hselected, hpair⟩
  · subst y
    apply Relation.EqvGen.rel
    left
    change pendantOldDart input.val (input.val.rotation x) =
      seriesSubdivideRotation input.val (pendantOldDart input.val x)
    exact (seriesSubdivideRotation_old input.val x).symm
  · subst y
    by_cases hxsite : x = site
    · subst x
      exact oneSubdivisionSplitEdge_connected input site selected hsite
    · by_cases hxpartner : x = input.val.pairing site
      · subst x
        rw [input.property.1.2.1 site]
        exact Relation.EqvGen.symm _ _
          (oneSubdivisionSplitEdge_connected input site selected hsite)
      · apply Relation.EqvGen.rel
        right
        refine ⟨(oneSubdivisionSelectedDarts_old input site x selected).mpr
          hselected, ?_⟩
        change pendantOldDart input.val (input.val.pairing x) =
          seriesSubdividePairing input.val site (pendantOldDart input.val x)
        exact (seriesSubdividePairing_old_other input.val input.property.1
          site x hxsite hxpartner).symm

/-- Each dart is connected to the old dart representing its
contraction fibre. -/
theorem oneSubdivisionFibre_connected_to_old
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount))
    (hsite : site ∈ selected)
    (dart : Fin (seriesSubdividePlanarPottsInput input site).val.dartCount) :
    Relation.EqvGen
      (pottsSubsetStep (seriesSubdividePlanarPottsInput input site)
        (oneSubdivisionSelectedDarts input site selected))
      dart
      (pendantOldDart input.val
        (oneSubdivisionContractDart input site dart)) := by
  rcases pendantDart_cases input.val dart with ⟨old, rfl⟩ | rfl | rfl
  · simp only [oneSubdivisionContractDart_old]
    exact Relation.EqvGen.refl _
  · simp only [oneSubdivisionContractDart_root]
    apply Relation.EqvGen.symm
    apply Relation.EqvGen.rel
    right
    refine ⟨(oneSubdivisionSelectedDarts_old input site site selected).mpr
      hsite, ?_⟩
    change pendantRootDart input.val =
      seriesSubdividePairing input.val site (pendantOldDart input.val site)
    exact (seriesSubdividePairing_site input.val input.property.1 site).symm
  · simp only [oneSubdivisionContractDart_leaf]
    have hfirst : Relation.EqvGen
        (pottsSubsetStep (seriesSubdividePlanarPottsInput input site)
          (oneSubdivisionSelectedDarts input site selected))
        (pendantLeafDart input.val) (pendantRootDart input.val) := by
      apply Relation.EqvGen.symm
      apply Relation.EqvGen.rel
      left
      change pendantLeafDart input.val =
        seriesSubdivideRotation input.val (pendantRootDart input.val)
      exact (seriesSubdivideRotation_root input.val).symm
    have hsecond : Relation.EqvGen
        (pottsSubsetStep (seriesSubdividePlanarPottsInput input site)
          (oneSubdivisionSelectedDarts input site selected))
        (pendantRootDart input.val) (pendantOldDart input.val site) := by
      apply Relation.EqvGen.symm
      apply Relation.EqvGen.rel
      right
      refine ⟨(oneSubdivisionSelectedDarts_old input site site selected).mpr
        hsite, ?_⟩
      change pendantRootDart input.val =
        seriesSubdividePairing input.val site (pendantOldDart input.val site)
      exact (seriesSubdividePairing_site input.val input.property.1 site).symm
    exact Relation.EqvGen.trans _ _ _ hfirst hsecond

theorem oneSubdivisionFibre_connected
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount))
    (hsite : site ∈ selected)
    (a b : Fin (seriesSubdividePlanarPottsInput input site).val.dartCount)
    (heq : oneSubdivisionContractDart input site a =
      oneSubdivisionContractDart input site b) :
    Relation.EqvGen
      (pottsSubsetStep (seriesSubdividePlanarPottsInput input site)
        (oneSubdivisionSelectedDarts input site selected)) a b := by
  have ha := oneSubdivisionFibre_connected_to_old input site selected hsite a
  have hb := oneSubdivisionFibre_connected_to_old input site selected hsite b
  exact Relation.EqvGen.trans _ _ _ ha
    (by simpa only [heq] using (Relation.EqvGen.symm _ _ hb))

/-- Subdividing a selected edge preserves the exact component
quotient of the selected public-map relation. This also applies to
loops, parallel occurrences, bridges, and disconnected selections. -/
noncomputable def oneSubdivisionSelectedComponentEquiv
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount))
    (hsite : site ∈ selected) :
    Quotient (pottsSubsetSetoid
      (seriesSubdividePlanarPottsInput input site)
      (oneSubdivisionSelectedDarts input site selected)) ≃
    Quotient (pottsSubsetSetoid input selected) :=
  FiniteRelation.closureQuotientEquivOfSurjective
    (pottsSubsetStep (seriesSubdividePlanarPottsInput input site)
      (oneSubdivisionSelectedDarts input site selected))
    (pottsSubsetStep input selected)
    (oneSubdivisionContractDart input site)
    (oneSubdivisionContractDart_surjective input site)
    (oneSubdivisionSelectedStep_forward input site selected hsite)
    (by
      intro x y hstep
      exact ⟨pendantOldDart input.val x,
        pendantOldDart input.val y,
        oneSubdivisionContractDart_old input site x,
        oneSubdivisionContractDart_old input site y,
        oneSubdivisionSelectedStep_backward input site selected
          hsite x y hstep⟩)
    (oneSubdivisionFibre_connected input site selected hsite)

theorem oneSubdivisionSelectedComponentCount_eq
    (input : PlanarPottsInput) (site : Fin input.val.dartCount)
    (selected : Finset (Fin input.val.dartCount))
    (hsite : site ∈ selected) :
    planarPottsSubsetComponentCount
      (seriesSubdividePlanarPottsInput input site)
      (oneSubdivisionSelectedDarts input site selected) =
    planarPottsSubsetComponentCount input selected := by
  classical
  exact Fintype.card_congr
    (oneSubdivisionSelectedComponentEquiv input site selected hsite)

end Undec.Core.Holant.Problem
