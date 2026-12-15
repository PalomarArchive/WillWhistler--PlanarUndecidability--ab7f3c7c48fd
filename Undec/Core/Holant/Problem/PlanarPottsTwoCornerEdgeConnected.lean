module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeOrbits
public import Undec.Core.Holant.Source.MapComponentReachability

/-!
# Connectedness under a two-corner edge insertion

Each old rotation arrow is retained directly or replaced by a two-step
path through a fresh dart. Both fresh darts meet old darts. Therefore
the insertion preserves connectedness when the selected old corners are
distinct. The same-face condition is independent and is used only for
planarity.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

private theorem edgeStep_old_pairing (code : MapCode)
    (first second dart : Fin code.dartCount) :
    (twoCornerEdgeMapCode code first second).ComponentStep
      (pendantOldDart code dart)
      (pendantOldDart code (code.pairing dart)) := by
  right
  simp

private theorem edgeStep_old_rotation_other (code : MapCode)
    (hwell : code.WellFormed)
    (first second dart : Fin code.dartCount)
    (hfirst : dart ≠ first) (hsecond : dart ≠ second) :
    (twoCornerEdgeMapCode code first second).ComponentStep
      (pendantOldDart code dart)
      (pendantOldDart code (code.rotation dart)) := by
  left
  simp [twoCornerEdgeRotation_old_other code hwell first second dart
    hfirst hsecond]

private theorem edgeStep_first_root (code : MapCode)
    (first second : Fin code.dartCount) :
    (twoCornerEdgeMapCode code first second).ComponentStep
      (pendantOldDart code first) (pendantRootDart code) := by
  left
  simp

private theorem edgeStep_root_successor (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second) :
    (twoCornerEdgeMapCode code first second).ComponentStep
      (pendantRootDart code)
      (pendantOldDart code (code.rotation first)) := by
  left
  simp [twoCornerEdgeRotation_root code hwell first second hdistinct]

private theorem edgeStep_second_leaf (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second) :
    (twoCornerEdgeMapCode code first second).ComponentStep
      (pendantOldDart code second) (pendantLeafDart code) := by
  left
  simp [twoCornerEdgeRotation_second code hwell first second hdistinct]

private theorem edgeStep_leaf_successor (code : MapCode)
    (first second : Fin code.dartCount) :
    (twoCornerEdgeMapCode code first second).ComponentStep
      (pendantLeafDart code)
      (pendantOldDart code (code.rotation second)) := by
  left
  simp

/-- One old rotation or pairing step lifts to a path in the enlarged map. -/
theorem twoCornerEdge_liftComponentStep (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second)
    (source target : Fin code.dartCount)
    (hstep : code.ComponentStep source target) :
    Relation.EqvGen (twoCornerEdgeMapCode code first second).ComponentStep
      (pendantOldDart code source) (pendantOldDart code target) := by
  rcases hstep with hrotation | hpairing
  · subst target
    by_cases hfirst : source = first
    · subst source
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (edgeStep_first_root code first second))
        (Relation.EqvGen.rel _ _
          (edgeStep_root_successor code hwell first second hdistinct))
    · by_cases hsecond : source = second
      · subst source
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _
            (edgeStep_second_leaf code hwell first second hdistinct))
          (Relation.EqvGen.rel _ _
            (edgeStep_leaf_successor code first second))
      · exact Relation.EqvGen.rel _ _
          (edgeStep_old_rotation_other code hwell first second source
            hfirst hsecond)
  · subst target
    exact Relation.EqvGen.rel _ _
      (edgeStep_old_pairing code first second source)

/-- An old component walk lifts along the old-dart inclusion. -/
theorem twoCornerEdge_liftComponentWalk (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second)
    (source target : Fin code.dartCount)
    (hwalk : Relation.EqvGen code.ComponentStep source target) :
    Relation.EqvGen (twoCornerEdgeMapCode code first second).ComponentStep
      (pendantOldDart code source) (pendantOldDart code target) :=
  Permutation.eqvGen_map_of_rel (pendantOldDart code)
    (twoCornerEdge_liftComponentStep code hwell first second hdistinct)
    hwalk

/-- Every enlarged dart has an old representative in its connected
component. -/
theorem twoCornerEdge_existsOldRepresentative (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second)
    (dart : Fin (code.dartCount + 2)) :
    ∃ old : Fin code.dartCount,
      Relation.EqvGen (twoCornerEdgeMapCode code first second).ComponentStep
        dart (pendantOldDart code old) := by
  rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
  · exact ⟨old, Relation.EqvGen.refl _⟩
  · exact ⟨first, (Relation.EqvGen.rel _ _
      (edgeStep_first_root code first second)).symm⟩
  · exact ⟨second, (Relation.EqvGen.rel _ _
      (edgeStep_second_leaf code hwell first second hdistinct)).symm⟩

/-- Joining two corners of one connected map preserves connectedness. -/
theorem twoCornerEdgeMapCode_connected (code : MapCode)
    (hwell : code.WellFormed) (hconnected : code.Connected)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second) :
    (twoCornerEdgeMapCode code first second).Connected := by
  intro start target
  let enlarged := twoCornerEdgeMapCode code first second
  have hnew := twoCornerEdgeMapCode_wellFormed code hwell first second
  apply (enlarged.mem_reachableFrom_iff_eqvGen hnew start target).mpr
  obtain ⟨oldStart, hstart⟩ :=
    twoCornerEdge_existsOldRepresentative code hwell first second
      hdistinct start
  obtain ⟨oldTarget, htarget⟩ :=
    twoCornerEdge_existsOldRepresentative code hwell first second
      hdistinct target
  have hold : Relation.EqvGen code.ComponentStep
      oldStart oldTarget :=
    (code.mem_reachableFrom_iff_eqvGen hwell oldStart oldTarget).mp
      (hconnected oldStart oldTarget)
  exact Relation.EqvGen.trans _ _ _ hstart
    (Relation.EqvGen.trans _ _ _
      (twoCornerEdge_liftComponentWalk code hwell first second hdistinct
        oldStart oldTarget hold) htarget.symm)

end Undec.Core.Holant.Problem
