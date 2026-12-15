module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideCode
public import Undec.Core.Holant.Source.MapComponentReachability
public import Undec.Core.Holant.Source.PermutationWalk

/-!
# Connectedness under one numbered series subdivision

Old rotation steps remain literal. The one removed pairing step lifts
through the two new paired edges and the new two-cycle vertex. This
works when the old edge is a loop and when it is a bridge.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

private theorem seriesStep_old_rotation (code : MapCode)
    (site dart : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).ComponentStep
      (pendantOldDart code dart)
      (pendantOldDart code (code.rotation dart)) := by
  left
  simp [seriesSubdivideMapCode]

private theorem seriesStep_old_pairing_other (code : MapCode)
    (hwell : code.WellFormed) (site dart : Fin code.dartCount)
    (hsite : dart ≠ site)
    (hpartner : dart ≠ code.pairing site) :
    (seriesSubdivideMapCode code site).ComponentStep
      (pendantOldDart code dart)
      (pendantOldDart code (code.pairing dart)) := by
  right
  exact seriesSubdividePairing_old_other code hwell site dart
    hsite hpartner

private theorem seriesStep_site_root (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).ComponentStep
      (pendantOldDart code site) (pendantRootDart code) := by
  right
  exact seriesSubdividePairing_site code hwell site

private theorem seriesStep_root_leaf (code : MapCode)
    (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).ComponentStep
      (pendantRootDart code) (pendantLeafDart code) := by
  left
  exact seriesSubdivideRotation_root code

private theorem seriesStep_leaf_partner (code : MapCode)
    (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).ComponentStep
      (pendantLeafDart code)
      (pendantOldDart code (code.pairing site)) := by
  right
  exact seriesSubdividePairing_leaf code site

/-- The old selected edge step lifts through the new two-edge path. -/
theorem seriesSubdivide_liftOldPairing (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    Relation.EqvGen (seriesSubdivideMapCode code site).ComponentStep
      (pendantOldDart code site)
      (pendantOldDart code (code.pairing site)) := by
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ (seriesStep_site_root code hwell site))
    (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (seriesStep_root_leaf code site))
      (Relation.EqvGen.rel _ _ (seriesStep_leaf_partner code site)))

/-- Each old generating step lifts to the subdivided component relation. -/
theorem seriesSubdivide_liftComponentStep (code : MapCode)
    (hwell : code.WellFormed)
    (site first second : Fin code.dartCount)
    (hstep : code.ComponentStep first second) :
    Relation.EqvGen (seriesSubdivideMapCode code site).ComponentStep
      (pendantOldDart code first) (pendantOldDart code second) := by
  rcases hstep with hrotation | hpairing
  · subst second
    exact Relation.EqvGen.rel _ _
      (seriesStep_old_rotation code site first)
  · subst second
    by_cases hsite : first = site
    · subst first
      exact seriesSubdivide_liftOldPairing code hwell site
    · by_cases hpartner : first = code.pairing site
      · subst first
        rw [hwell.2.1 site]
        exact (seriesSubdivide_liftOldPairing code hwell site).symm
      · exact Relation.EqvGen.rel _ _
          (seriesStep_old_pairing_other code hwell site first
            hsite hpartner)

/-- Every old connected-component walk survives subdivision. -/
theorem seriesSubdivide_liftComponentWalk (code : MapCode)
    (hwell : code.WellFormed)
    (site first second : Fin code.dartCount)
    (hwalk : Relation.EqvGen code.ComponentStep first second) :
    Relation.EqvGen (seriesSubdivideMapCode code site).ComponentStep
      (pendantOldDart code first) (pendantOldDart code second) :=
  Undec.Core.Holant.Source.Permutation.eqvGen_map_of_rel
    (pendantOldDart code)
    (seriesSubdivide_liftComponentStep code hwell site) hwalk

/-- Every new dart is connected to an old dart. -/
theorem seriesSubdivide_existsOldRepresentative (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount)
    (dart : Fin (code.dartCount + 2)) :
    ∃ old : Fin code.dartCount,
      Relation.EqvGen (seriesSubdivideMapCode code site).ComponentStep
        dart (pendantOldDart code old) := by
  rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
  · exact ⟨old, Relation.EqvGen.refl _⟩
  · exact ⟨site, (Relation.EqvGen.rel _ _
      (seriesStep_site_root code hwell site)).symm⟩
  · exact ⟨site, Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _
        (seriesStep_root_leaf code site)).symm
      (Relation.EqvGen.rel _ _
        (seriesStep_site_root code hwell site)).symm⟩

/-- One series subdivision preserves connectedness for loops and bridges. -/
theorem seriesSubdivideMapCode_connected (code : MapCode)
    (hwell : code.WellFormed) (hconnected : code.Connected)
    (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).Connected := by
  intro start target
  let enlarged := seriesSubdivideMapCode code site
  have hnew := seriesSubdivideMapCode_wellFormed code hwell site
  apply (enlarged.mem_reachableFrom_iff_eqvGen hnew start target).mpr
  obtain ⟨oldStart, hstart⟩ :=
    seriesSubdivide_existsOldRepresentative code hwell site start
  obtain ⟨oldTarget, htarget⟩ :=
    seriesSubdivide_existsOldRepresentative code hwell site target
  have hold : Relation.EqvGen code.ComponentStep
      oldStart oldTarget :=
    (code.mem_reachableFrom_iff_eqvGen hwell oldStart oldTarget).mp
      (hconnected oldStart oldTarget)
  exact Relation.EqvGen.trans _ _ _ hstart
    (Relation.EqvGen.trans _ _ _
      (seriesSubdivide_liftComponentWalk code hwell site
        oldStart oldTarget hold) htarget.symm)

end Undec.Core.Holant.Problem
