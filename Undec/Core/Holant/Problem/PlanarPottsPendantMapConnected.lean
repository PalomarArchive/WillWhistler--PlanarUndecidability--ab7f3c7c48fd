module

public import Undec.Core.Holant.Problem.PlanarPottsPendantMapOrbits
public import Undec.Core.Holant.Source.MapComponentReachability
public import Mathlib.Tactic

/-!
# Connectedness of the numbered pendant map

The old rotation arrow at the selected dart becomes two arrows through
the new root dart. The new leaf is paired to that root. Thus every old
component walk lifts and both fresh darts lie in the old component.
The proof uses the established equivalence between bounded executable
reachability and the generated component relation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

private theorem pendantStep_old_pairing (code : MapCode)
    (site dart : Fin code.dartCount) :
    (pendantMapCode code site).ComponentStep
      (pendantOldDart code dart)
      (pendantOldDart code (code.pairing dart)) := by
  right
  simp

private theorem pendantStep_old_rotation_other (code : MapCode)
    (hwell : code.WellFormed)
    (site dart : Fin code.dartCount) (hother : dart ≠ site) :
    (pendantMapCode code site).ComponentStep
      (pendantOldDart code dart)
      (pendantOldDart code (code.rotation dart)) := by
  left
  simp [pendantRotation_old_other code hwell site dart hother]

private theorem pendantStep_site_root (code : MapCode)
    (site : Fin code.dartCount) :
    (pendantMapCode code site).ComponentStep
      (pendantOldDart code site) (pendantRootDart code) := by
  left
  simp

private theorem pendantStep_root_successor (code : MapCode)
    (site : Fin code.dartCount) :
    (pendantMapCode code site).ComponentStep
      (pendantRootDart code)
      (pendantOldDart code (code.rotation site)) := by
  left
  simp

private theorem pendantStep_root_leaf (code : MapCode)
    (site : Fin code.dartCount) :
    (pendantMapCode code site).ComponentStep
      (pendantRootDart code) (pendantLeafDart code) := by
  right
  simp

/-- One old rotation or pairing step lifts to a path in the enlarged
map's generated component relation. -/
theorem pendantMapCode_liftComponentStep (code : MapCode)
    (hwell : code.WellFormed) (site first second : Fin code.dartCount)
    (hstep : code.ComponentStep first second) :
    Relation.EqvGen (pendantMapCode code site).ComponentStep
      (pendantOldDart code first) (pendantOldDart code second) := by
  rcases hstep with hrotation | hpairing
  · subst second
    by_cases hsite : first = site
    · subst first
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _
          (pendantStep_site_root code site))
        (Relation.EqvGen.rel _ _
          (pendantStep_root_successor code site))
    · exact Relation.EqvGen.rel _ _
        (pendantStep_old_rotation_other code hwell site first hsite)
  · subst second
    exact Relation.EqvGen.rel _ _
      (pendantStep_old_pairing code site first)

/-- Any old connected-component walk lifts to the enlarged map. -/
theorem pendantMapCode_liftComponentWalk (code : MapCode)
    (hwell : code.WellFormed) (site first second : Fin code.dartCount)
    (hwalk : Relation.EqvGen code.ComponentStep first second) :
    Relation.EqvGen (pendantMapCode code site).ComponentStep
      (pendantOldDart code first) (pendantOldDart code second) :=
  Permutation.eqvGen_map_of_rel (pendantOldDart code)
    (pendantMapCode_liftComponentStep code hwell site) hwalk

/-- Every enlarged dart belongs to the component of an old dart. -/
theorem pendantMapCode_existsOldRepresentative (code : MapCode)
    (site : Fin code.dartCount)
    (dart : Fin (code.dartCount + 2)) :
    ∃ old : Fin code.dartCount,
      Relation.EqvGen (pendantMapCode code site).ComponentStep
        dart (pendantOldDart code old) := by
  rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
  · exact ⟨old, Relation.EqvGen.refl _⟩
  · exact ⟨site, (Relation.EqvGen.rel _ _
      (pendantStep_site_root code site)).symm⟩
  · exact ⟨site, Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _
        (pendantStep_root_leaf code site)).symm
      (Relation.EqvGen.rel _ _
        (pendantStep_site_root code site)).symm⟩

/-- Inserting a pendant edge into a connected well-formed map yields a
connected enlarged map. -/
theorem pendantMapCode_connected (code : MapCode)
    (hwell : code.WellFormed) (hconnected : code.Connected)
    (site : Fin code.dartCount) :
    (pendantMapCode code site).Connected := by
  intro start target
  let enlarged := pendantMapCode code site
  have hnew := pendantMapCode_wellFormed code hwell site
  apply (enlarged.mem_reachableFrom_iff_eqvGen hnew start target).mpr
  obtain ⟨oldStart, hstart⟩ :=
    pendantMapCode_existsOldRepresentative code site start
  obtain ⟨oldTarget, htarget⟩ :=
    pendantMapCode_existsOldRepresentative code site target
  have hold : Relation.EqvGen code.ComponentStep
      oldStart oldTarget :=
    (code.mem_reachableFrom_iff_eqvGen hwell oldStart oldTarget).mp
      (hconnected oldStart oldTarget)
  exact Relation.EqvGen.trans _ _ _ hstart
    (Relation.EqvGen.trans _ _ _
      (pendantMapCode_liftComponentWalk code hwell site
        oldStart oldTarget hold) htarget.symm)

end Undec.Core.Holant.Problem
