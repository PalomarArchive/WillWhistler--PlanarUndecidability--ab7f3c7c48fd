module

public import Undec.Core.Holant.Problem.PlanarPottsTriangleAtEdgeCode
public import Undec.Core.Holant.Problem.PlanarThreeColouringTriangleExtension

/-!
# Exact colour semantics of completing a pendant edge to a triangle

The original edge forces its endpoints to differ. The pendant leaf has
two colours available, and the second same-face edge excludes one of
them. Its remaining colour is the unique third colour. Thus every old
proper colouring extends exactly once; this file proves the actual
numbered-map bijection, including cases with no proper colourings.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Proper colouring of the old edge forces the selected site's colour
to differ from the colour at the predecessor of the other endpoint. -/
theorem oldSite_ne_predecessorColour (code : MapCode)
    (site predecessor : Fin code.dartCount)
    (hpredecessor : code.rotation predecessor = code.pairing site)
    (old : Fin code.dartCount → Fin 3)
    (hproper : ProperThreeColouring code old) :
    old site ≠ old predecessor := by
  have hrotation := hproper.1 predecessor
  rw [hpredecessor] at hrotation
  have hedge := hproper.2 site
  rw [hrotation] at hedge
  exact hedge.symm

/-- Restrict a colouring of the two-stage map twice to the original
darts. -/
def triangleAtEdgeRestrict (code : MapCode)
    (site predecessor : Fin code.dartCount)
    (colour : Fin (triangleAtEdgeMapCode code site predecessor).dartCount →
      Fin 3) :
    Fin code.dartCount → Fin 3 :=
  restrictPendantColour code
    (restrictPendantColour (pendantMapCode code site) colour)

/-- A proper colouring of the completed triangle restricts to a proper
colouring of the old map. -/
theorem triangleAtEdgeRestrict_proper (code : MapCode)
    (hwell : code.WellFormed)
    (site predecessor : Fin code.dartCount)
    (colour : Fin (triangleAtEdgeMapCode code site predecessor).dartCount →
      Fin 3)
    (hfull : ProperThreeColouring
      (triangleAtEdgeMapCode code site predecessor) colour) :
    ProperThreeColouring code
      (triangleAtEdgeRestrict code site predecessor colour) := by
  have htwo := (properThreeColouring_twoCornerEdge_iff
    (pendantMapCode code site)
    (pendantMapCode_wellFormed code hwell site)
    (pendantLeafDart code) (pendantOldDart code predecessor)
    (triangleAtEdge_distinctCorners code site predecessor) colour).mp hfull
  exact ((properThreeColouring_pendant_iff code hwell site
    (restrictPendantColour (pendantMapCode code site) colour)).mp
      htwo.1).1

/-- In any proper completed triangle, the original pendant leaf has the
unique third colour relative to the two endpoints of the old edge. -/
theorem triangleAtEdge_leaf_forced (code : MapCode)
    (hwell : code.WellFormed)
    (site predecessor : Fin code.dartCount)
    (hpredecessor : code.rotation predecessor = code.pairing site)
    (colour : Fin (triangleAtEdgeMapCode code site predecessor).dartCount →
      Fin 3)
    (hfull : ProperThreeColouring
      (triangleAtEdgeMapCode code site predecessor) colour) :
    (restrictPendantColour (pendantMapCode code site) colour)
        (pendantLeafDart code) =
      thirdColour (triangleAtEdgeRestrict code site predecessor colour site)
        (triangleAtEdgeRestrict code site predecessor colour predecessor) := by
  let mid := restrictPendantColour (pendantMapCode code site) colour
  let old := restrictPendantColour code mid
  have htwo := (properThreeColouring_twoCornerEdge_iff
    (pendantMapCode code site)
    (pendantMapCode_wellFormed code hwell site)
    (pendantLeafDart code) (pendantOldDart code predecessor)
    (triangleAtEdge_distinctCorners code site predecessor) colour).mp hfull
  have hpend := (properThreeColouring_pendant_iff
    code hwell site mid).mp htwo.1
  have hsitePredecessor : old site ≠ old predecessor :=
    oldSite_ne_predecessorColour code site predecessor
      hpredecessor old hpend.1
  have hleafSite : mid (pendantLeafDart code) ≠ old site := by
    change mid (pendantLeafDart code) ≠
      mid (pendantOldDart code site)
    rw [← hpend.2.1]
    exact hpend.2.2
  have hleafPredecessor : mid (pendantLeafDart code) ≠
      old predecessor := by
    have hne : mid (pendantLeafDart code) ≠
        mid (pendantOldDart code predecessor) := by
      intro heq
      apply htwo.2.2.2
      rw [htwo.2.1, htwo.2.2.1]
      exact heq
    exact hne
  exact thirdColour_unique (old site) (old predecessor)
    (mid (pendantLeafDart code)) hsitePredecessor
      hleafSite hleafPredecessor

/-- Extend an old colouring by the forced third colour at the new vertex,
then copy the two incident endpoint colours onto the final edge darts. -/
def triangleAtEdgeExtend (code : MapCode)
    (site predecessor : Fin code.dartCount)
    (old : Fin code.dartCount → Fin 3) :
    Fin (triangleAtEdgeMapCode code site predecessor).dartCount → Fin 3 :=
  let mid := extendPendantColour code site old
    (thirdColour (old site) (old predecessor))
  extendPendantColour (pendantMapCode code site)
    (pendantLeafDart code) mid
    (mid (pendantOldDart code predecessor))

private theorem restrict_extend (code : MapCode)
    (site : Fin code.dartCount)
    (old : Fin code.dartCount → Fin 3) (leaf : Fin 3) :
    restrictPendantColour code
      (extendPendantColour code site old leaf) = old := by
  funext dart
  exact extendPendantColour_old code site old leaf dart

@[simp]
theorem triangleAtEdgeRestrict_extend (code : MapCode)
    (site predecessor : Fin code.dartCount)
    (old : Fin code.dartCount → Fin 3) :
    triangleAtEdgeRestrict code site predecessor
      (triangleAtEdgeExtend code site predecessor old) = old := by
  let mid := extendPendantColour code site old
    (thirdColour (old site) (old predecessor))
  have houter : restrictPendantColour (pendantMapCode code site)
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor))) = mid :=
    restrict_extend (pendantMapCode code site)
      (pendantLeafDart code) mid
      (mid (pendantOldDart code predecessor))
  have hinner : restrictPendantColour code mid = old :=
    restrict_extend code site old
      (thirdColour (old site) (old predecessor))
  change restrictPendantColour code
    (restrictPendantColour (pendantMapCode code site)
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor)))) = old
  rw [houter]
  exact hinner

/-- Every old proper colouring extends to a proper colouring of the
two-stage map. -/
theorem triangleAtEdgeExtend_proper (code : MapCode)
    (hwell : code.WellFormed)
    (site predecessor : Fin code.dartCount)
    (hpredecessor : code.rotation predecessor = code.pairing site)
    (old : Fin code.dartCount → Fin 3)
    (hproper : ProperThreeColouring code old) :
    ProperThreeColouring (triangleAtEdgeMapCode code site predecessor)
      (triangleAtEdgeExtend code site predecessor old) := by
  let leaf := thirdColour (old site) (old predecessor)
  let mid := extendPendantColour code site old leaf
  have hsitePredecessor : old site ≠ old predecessor :=
    oldSite_ne_predecessorColour code site predecessor
      hpredecessor old hproper
  have hleafSite : leaf ≠ old site :=
    thirdColour_ne_first _ _ hsitePredecessor
  have hleafPredecessor : leaf ≠ old predecessor :=
    thirdColour_ne_second _ _ hsitePredecessor
  have hmid : ProperThreeColouring (pendantMapCode code site) mid := by
    apply (properThreeColouring_pendant_iff code hwell site mid).mpr
    refine ⟨?_, ?_, ?_⟩
    · change ProperThreeColouring code
        (restrictPendantColour code
          (extendPendantColour code site old leaf))
      rw [restrict_extend]
      exact hproper
    · simp [mid]
    · simpa [mid] using hleafSite
  have houter : restrictPendantColour (pendantMapCode code site)
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor))) = mid :=
    restrict_extend (pendantMapCode code site)
      (pendantLeafDart code) mid
      (mid (pendantOldDart code predecessor))
  have hroot := extendPendantColour_root
    (pendantMapCode code site) (pendantLeafDart code) mid
    (mid (pendantOldDart code predecessor))
  have hleaf := extendPendantColour_leaf
    (pendantMapCode code site) (pendantLeafDart code) mid
    (mid (pendantOldDart code predecessor))
  have holdFirst := extendPendantColour_old
    (pendantMapCode code site) (pendantLeafDart code) mid
    (mid (pendantOldDart code predecessor))
    (pendantLeafDart code)
  have holdSecond := extendPendantColour_old
    (pendantMapCode code site) (pendantLeafDart code) mid
    (mid (pendantOldDart code predecessor))
    (pendantOldDart code predecessor)
  apply (properThreeColouring_twoCornerEdge_iff
    (pendantMapCode code site)
    (pendantMapCode_wellFormed code hwell site)
    (pendantLeafDart code) (pendantOldDart code predecessor)
    (triangleAtEdge_distinctCorners code site predecessor)
    (triangleAtEdgeExtend code site predecessor old)).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ProperThreeColouring (pendantMapCode code site)
      (restrictPendantColour (pendantMapCode code site)
        (extendPendantColour (pendantMapCode code site)
          (pendantLeafDart code) mid
          (mid (pendantOldDart code predecessor))))
    rw [houter]
    exact hmid
  · change
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor)))
          (pendantRootDart (pendantMapCode code site)) =
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor)))
          (pendantOldDart (pendantMapCode code site)
            (pendantLeafDart code))
    exact hroot.trans holdFirst.symm
  · change
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor)))
          (pendantLeafDart (pendantMapCode code site)) =
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor)))
          (pendantOldDart (pendantMapCode code site)
            (pendantOldDart code predecessor))
    exact hleaf.trans holdSecond.symm
  · change
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor)))
          (pendantRootDart (pendantMapCode code site)) ≠
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor)))
          (pendantLeafDart (pendantMapCode code site))
    rw [hroot, hleaf]
    simpa [mid, leaf] using hleafPredecessor

/-- The forced extension recovers every proper colouring of the
completed triangle. -/
theorem triangleAtEdgeExtend_restrict (code : MapCode)
    (hwell : code.WellFormed)
    (site predecessor : Fin code.dartCount)
    (hpredecessor : code.rotation predecessor = code.pairing site)
    (colour : Fin (triangleAtEdgeMapCode code site predecessor).dartCount →
      Fin 3)
    (hfull : ProperThreeColouring
      (triangleAtEdgeMapCode code site predecessor) colour) :
    triangleAtEdgeExtend code site predecessor
      (triangleAtEdgeRestrict code site predecessor colour) = colour := by
  let mid := restrictPendantColour (pendantMapCode code site) colour
  let old := triangleAtEdgeRestrict code site predecessor colour
  have htwo := (properThreeColouring_twoCornerEdge_iff
    (pendantMapCode code site)
    (pendantMapCode_wellFormed code hwell site)
    (pendantLeafDart code) (pendantOldDart code predecessor)
    (triangleAtEdge_distinctCorners code site predecessor) colour).mp hfull
  have hpend := (properThreeColouring_pendant_iff
    code hwell site mid).mp htwo.1
  have hforced := triangleAtEdge_leaf_forced code hwell
    site predecessor hpredecessor colour hfull
  have hmidEq : mid = extendPendantColour code site old
      (thirdColour (old site) (old predecessor)) := by
    apply colour_eq_of_old_root_leaf code
    · intro dart
      rw [extendPendantColour_old]
      rfl
    · calc
        mid (pendantRootDart code) =
            mid (pendantOldDart code site) := hpend.2.1
        _ = old site := rfl
        _ = extendPendantColour code site old
              (thirdColour (old site) (old predecessor))
              (pendantRootDart code) :=
          (extendPendantColour_root code site old
            (thirdColour (old site) (old predecessor))).symm
    · calc
        mid (pendantLeafDart code) =
            thirdColour (old site) (old predecessor) := hforced
        _ = extendPendantColour code site old
              (thirdColour (old site) (old predecessor))
              (pendantLeafDart code) :=
          (extendPendantColour_leaf ..).symm
  have hfullEq : colour =
      extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor)) := by
    apply colour_eq_of_old_root_leaf (pendantMapCode code site)
    · intro dart
      calc
        colour (pendantOldDart (pendantMapCode code site) dart) =
            mid dart := rfl
        _ = extendPendantColour (pendantMapCode code site)
              (pendantLeafDart code) mid
              (mid (pendantOldDart code predecessor))
              (pendantOldDart (pendantMapCode code site) dart) :=
          (extendPendantColour_old ..).symm
    · calc
        colour (pendantRootDart (pendantMapCode code site)) =
            colour (pendantOldDart (pendantMapCode code site)
              (pendantLeafDart code)) := htwo.2.1
        _ = mid (pendantLeafDart code) := rfl
        _ = extendPendantColour (pendantMapCode code site)
              (pendantLeafDart code) mid
              (mid (pendantOldDart code predecessor))
              (pendantRootDart (pendantMapCode code site)) :=
          (extendPendantColour_root (pendantMapCode code site)
            (pendantLeafDart code) mid
            (mid (pendantOldDart code predecessor))).symm
    · calc
        colour (pendantLeafDart (pendantMapCode code site)) =
            colour (pendantOldDart (pendantMapCode code site)
              (pendantOldDart code predecessor)) := htwo.2.2.1
        _ = mid (pendantOldDart code predecessor) := rfl
        _ = extendPendantColour (pendantMapCode code site)
              (pendantLeafDart code) mid
              (mid (pendantOldDart code predecessor))
              (pendantLeafDart (pendantMapCode code site)) :=
          (extendPendantColour_leaf ..).symm
  have hconstruct :
      triangleAtEdgeExtend code site predecessor old =
        extendPendantColour (pendantMapCode code site)
          (pendantLeafDart code) mid
          (mid (pendantOldDart code predecessor)) := by
    unfold triangleAtEdgeExtend
    rw [← hmidEq]
  exact hconstruct.trans hfullEq.symm

/-- Proper colourings of the certified triangle completion are in exact
bijection with proper colourings of the original map. -/
def triangleAtEdgeProperColouringEquiv (code : MapCode)
    (hwell : code.WellFormed)
    (site predecessor : Fin code.dartCount)
    (hpredecessor : code.rotation predecessor = code.pairing site) :
    {colour : Fin (triangleAtEdgeMapCode code site predecessor).dartCount →
        Fin 3 //
      ProperThreeColouring (triangleAtEdgeMapCode code site predecessor)
        colour} ≃
      {old : Fin code.dartCount → Fin 3 //
        ProperThreeColouring code old} where
  toFun coloured :=
    ⟨triangleAtEdgeRestrict code site predecessor coloured.val,
      triangleAtEdgeRestrict_proper code hwell site predecessor
        coloured.val coloured.property⟩
  invFun old :=
    ⟨triangleAtEdgeExtend code site predecessor old.val,
      triangleAtEdgeExtend_proper code hwell site predecessor
        hpredecessor old.val old.property⟩
  left_inv coloured := by
    apply Subtype.ext
    exact triangleAtEdgeExtend_restrict code hwell site predecessor
      hpredecessor coloured.val coloured.property
  right_inv old := by
    apply Subtype.ext
    exact triangleAtEdgeRestrict_extend code site predecessor old.val

/-- Exact factor one for the raw well-formed-map triangle completion. -/
theorem count_triangleAtEdge (code : MapCode)
    (hwell : code.WellFormed)
    (site predecessor : Fin code.dartCount)
    (hpredecessor : code.rotation predecessor = code.pairing site) :
    (∑ colour : Fin (triangleAtEdgeMapCode code site predecessor).dartCount →
        Fin 3,
      if ProperThreeColouring (triangleAtEdgeMapCode code site predecessor)
          colour then 1 else 0) =
      ∑ old : Fin code.dartCount → Fin 3,
        if ProperThreeColouring code old then 1 else 0 := by
  classical
  letI : Fintype
      {colour : Fin (triangleAtEdgeMapCode code site predecessor).dartCount →
          Fin 3 //
        ProperThreeColouring (triangleAtEdgeMapCode code site predecessor)
          colour} :=
    Subtype.fintype (ProperThreeColouring
      (triangleAtEdgeMapCode code site predecessor))
  letI : Fintype {old : Fin code.dartCount → Fin 3 //
      ProperThreeColouring code old} :=
    Subtype.fintype (ProperThreeColouring code)
  calc
    _ = Fintype.card
        {colour : Fin (triangleAtEdgeMapCode code site predecessor).dartCount →
            Fin 3 //
          ProperThreeColouring (triangleAtEdgeMapCode code site predecessor)
            colour} := by
      rw [Fintype.card_subtype, Finset.card_filter]
    _ = Fintype.card {old : Fin code.dartCount → Fin 3 //
          ProperThreeColouring code old} :=
      Fintype.card_congr
        (triangleAtEdgeProperColouringEquiv code hwell site predecessor
          hpredecessor)
    _ = _ := by
      rw [Fintype.card_subtype, Finset.card_filter]

/-- The actual official planar three-colouring count is preserved by
completing the pendant leaf to a triangle along an old edge. -/
theorem planarThreeColouringCount_triangleAtEdge
    (input : PlanarPottsInput)
    (site predecessor : Fin input.val.dartCount)
    (hpredecessor :
      input.val.rotation predecessor = input.val.pairing site)
    (hother : predecessor ≠ site) :
    planarThreeColouringCount
        (triangleAtEdgePlanarPottsInput input site predecessor
          hpredecessor hother) =
      planarThreeColouringCount input := by
  classical
  unfold planarThreeColouringCount
  convert count_triangleAtEdge input.val input.property.1
    site predecessor hpredecessor using 1
  apply Finset.sum_congr rfl
  intro colour _
  rfl

end Undec.Core.Holant.Problem
