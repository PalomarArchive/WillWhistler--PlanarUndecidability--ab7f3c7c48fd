module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeInput

/-!
# Connectedness of a same-corner edge insertion

When a loop's paired darts are consecutive, the parallel-edge
insertion asks the two-corner writer to use the same old corner twice.
The existing connectedness theorem assumes distinct corners. The
fresh pair still lies on the old vertex, and the old rotation step
through that corner lifts through both new darts.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

private theorem sameCorner_step_site_root
    (code : MapCode) (site : Fin code.dartCount) :
    (twoCornerEdgeMapCode code site site).ComponentStep
      (pendantOldDart code site) (pendantRootDart code) := by
  left
  exact twoCornerEdgeRotation_first code site site

private theorem sameCorner_step_root_leaf
    (code : MapCode) (site : Fin code.dartCount) :
    (twoCornerEdgeMapCode code site site).ComponentStep
      (pendantRootDart code) (pendantLeafDart code) := by
  right
  exact appendedPairing_root code

private theorem sameCorner_step_leaf_successor
    (code : MapCode) (site : Fin code.dartCount) :
    (twoCornerEdgeMapCode code site site).ComponentStep
      (pendantLeafDart code)
      (pendantOldDart code (code.rotation site)) := by
  left
  exact twoCornerEdgeRotation_leaf code site site

private theorem sameCorner_liftComponentStep
    (code : MapCode) (hwell : code.WellFormed)
    (site source target : Fin code.dartCount)
    (hstep : code.ComponentStep source target) :
    Relation.EqvGen
      (twoCornerEdgeMapCode code site site).ComponentStep
      (pendantOldDart code source) (pendantOldDart code target) := by
  rcases hstep with hrotation | hpairing
  · subst target
    by_cases hsite : source = site
    · subst source
      have hfirst := Relation.EqvGen.rel _ _
        (sameCorner_step_site_root code site)
      have hsecond := Relation.EqvGen.rel _ _
        (sameCorner_step_root_leaf code site)
      have hthird := Relation.EqvGen.rel _ _
        (sameCorner_step_leaf_successor code site)
      exact Relation.EqvGen.trans _ _ _ hfirst
        (Relation.EqvGen.trans _ _ _ hsecond hthird)
    · exact Relation.EqvGen.rel _ _ (Or.inl (by
        exact twoCornerEdgeRotation_old_other code hwell site site
          source hsite hsite))
  · subst target
    exact Relation.EqvGen.rel _ _ (Or.inr (by
      exact appendedPairing_old code source))

private theorem sameCorner_existsOldRepresentative
    (code : MapCode) (site : Fin code.dartCount)
    (dart : Fin (code.dartCount + 2)) :
    ∃ old : Fin code.dartCount,
      Relation.EqvGen
        (twoCornerEdgeMapCode code site site).ComponentStep
        dart (pendantOldDart code old) := by
  rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
  · exact ⟨old, Relation.EqvGen.refl _⟩
  · exact ⟨site, (Relation.EqvGen.rel _ _
      (sameCorner_step_site_root code site)).symm⟩
  · exact ⟨site, Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _
          (sameCorner_step_root_leaf code site)))
      (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _
          (sameCorner_step_site_root code site)))⟩

/-- Inserting both fresh darts into the same old rotation gap
preserves connectedness. In particular, a consecutive-dart loop can
be thickened without removing it from the public plane-map domain. -/
theorem twoCornerEdgeMapCode_connected_same
    (code : MapCode) (hwell : code.WellFormed)
    (hconnected : code.Connected) (site : Fin code.dartCount) :
    (twoCornerEdgeMapCode code site site).Connected := by
  intro start target
  let enlarged := twoCornerEdgeMapCode code site site
  have hnew := twoCornerEdgeMapCode_wellFormed code hwell site site
  apply (enlarged.mem_reachableFrom_iff_eqvGen hnew start target).mpr
  obtain ⟨oldStart, hstart⟩ :=
    sameCorner_existsOldRepresentative code site start
  obtain ⟨oldTarget, htarget⟩ :=
    sameCorner_existsOldRepresentative code site target
  have hold : Relation.EqvGen code.ComponentStep oldStart oldTarget :=
    (code.mem_reachableFrom_iff_eqvGen hwell oldStart oldTarget).mp
      (hconnected oldStart oldTarget)
  exact Relation.EqvGen.trans _ _ _ hstart
    (Relation.EqvGen.trans _ _ _
      (Permutation.eqvGen_map_of_rel (pendantOldDart code)
        (sameCorner_liftComponentStep code hwell site) hold)
      (Relation.EqvGen.symm _ _ htarget))

end Undec.Core.Holant.Problem
