module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinSafeWalk
public import Undec.Core.Holant.Source.MapVertexCornerFaceMerge

/-!
# Face preservation through cross-component corner joins

Each join of two distinct graph components merges two face cycles
and leaves every old same-face relation intact. This packages the
finite induction on the fixed numbered dart carrier.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace FixedDartMap

/-- The exact evolving cross-component resource for a finite corner
join list. The selected points are the rotation successors actually
swapped at each step. -/
def CrossComponentJoinSchedule {n : ℕ}
    (state : FixedDartMap n) (hwell : state.val.WellFormed) :
    List (Fin n × Fin n) → Prop
  | [] => True
  | site :: rest =>
      ¬(state.val.componentPermutationSystem hwell).Connected
          (state.val.rotation (Fin.cast state.property.symm site.1))
          (state.val.rotation (Fin.cast state.property.symm site.2)) ∧
        CrossComponentJoinSchedule (state.join site)
          (state.join_wellFormed hwell site) rest

/-- A face relation present before a finite schedule of
cross-component joins remains present after every join. -/
theorem joinFold_sameFace_of_each_crossComponent
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n))
    (hcross : state.CrossComponentJoinSchedule hwell sites)
    (left right : Fin n)
    (hsame : (state.val.facePermutation hwell).SameCycle
      (Fin.cast state.property.symm left)
      (Fin.cast state.property.symm right)) :
    let final := state.joinFold sites
    (final.val.facePermutation (state.joinFold_wellFormed hwell sites)).SameCycle
      (Fin.cast final.property.symm left)
      (Fin.cast final.property.symm right) := by
  induction sites generalizing state with
  | nil =>
      simpa only [joinFold, List.foldl_nil] using hsame
  | cons site rest ih =>
      have hseparate := hcross.1
      have hrest := hcross.2
      have hstep := state.val.joinVertexCorners_sameFace_of_crossComponent_preserve
        hwell
        (Fin.cast state.property.symm site.1)
        (Fin.cast state.property.symm site.2)
        (Fin.cast state.property.symm left)
        (Fin.cast state.property.symm right)
        hseparate hsame
      have hnext :
          ((state.join site).val.facePermutation
            (state.join_wellFormed hwell site)).SameCycle
              (Fin.cast (state.join site).property.symm left)
              (Fin.cast (state.join site).property.symm right) := by
        simpa [join] using hstep
      change (((state.join site).joinFold rest).val.facePermutation
          ((state.join site).joinFold_wellFormed
            (state.join_wellFormed hwell site) rest)).SameCycle
          (Fin.cast ((state.join site).joinFold rest).property.symm left)
          (Fin.cast ((state.join site).joinFold rest).property.symm right)
      exact ih _ (state.join_wellFormed hwell site) hrest hnext

end FixedDartMap

end Undec.Core.Holant.Source
