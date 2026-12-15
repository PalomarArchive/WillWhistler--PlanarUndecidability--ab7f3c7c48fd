module

public import Undec.Core.Holant.Source.MapFixedDartJoinConnectivity
public import Undec.Core.Holant.Source.MapVertexJoinSelectedConnectivity
public import Mathlib.Tactic

/-!
# Connectivity through a list of distinct-vertex corner joins

A corner join between distinct current vertex cycles preserves every
old graph-component path and connects its two selected corners. The
recursive resource below records exactly this current-map condition at
each stage, without making a planarity or same-face assertion.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace MapCode

theorem componentConnected_corners_after_join
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hseparate :
      ¬(code.rotationPermutation hwell).SameCycle first second) :
    ((code.joinVertexCorners first second).componentPermutationSystem
      (code.joinVertexCorners_wellFormed hwell first second)).Connected
        first second := by
  let joined := code.joinVertexCorners first second
  let system := joined.componentPermutationSystem
    (code.joinVertexCorners_wellFormed hwell first second)
  have hfirstRotation : joined.rotation first = code.rotation second := by
    change Equiv.swap (code.rotation first) (code.rotation second)
      (code.rotation first) = code.rotation second
    exact Equiv.swap_apply_left _ _
  have hsecondRotation : joined.rotation second = code.rotation first := by
    change Equiv.swap (code.rotation first) (code.rotation second)
      (code.rotation second) = code.rotation first
    exact Equiv.swap_apply_right _ _
  have hfirst : system.Connected first (code.rotation second) := by
    have hstep : system.Connected first (joined.rotation first) :=
      system.connected_of_left_sameCycle
        ((Equiv.Perm.sameCycle_apply_right).mpr
          (Equiv.Perm.SameCycle.refl system.left first))
    rwa [hfirstRotation] at hstep
  have hsecond : system.Connected second (code.rotation first) := by
    have hstep : system.Connected second (joined.rotation second) :=
      system.connected_of_left_sameCycle
        ((Equiv.Perm.sameCycle_apply_right).mpr
          (Equiv.Perm.SameCycle.refl system.left second))
    rwa [hsecondRotation] at hstep
  have htargets : system.Connected
      (code.rotation first) (code.rotation second) :=
    code.componentConnected_selected_after_join hwell
      first second hseparate
  change Relation.EqvGen system.Step first second
  exact Relation.EqvGen.trans first (code.rotation second) second
    hfirst
    (Relation.EqvGen.trans (code.rotation second)
      (code.rotation first) second htargets.symm hsecond.symm)

end MapCode

namespace FixedDartMap

/-- At each scheduled step, the two selected corners lie in distinct
current vertex cycles. This predicate says nothing about faces. -/
def DistinctVertexJoinSchedule {n : ℕ}
    (state : FixedDartMap n)
    (hwell : state.val.WellFormed) :
    List (Fin n × Fin n) → Prop
  | [] => True
  | site :: rest =>
      ¬(state.val.rotationPermutation hwell).SameCycle
        (Fin.cast state.property.symm site.1)
        (Fin.cast state.property.symm site.2) ∧
      DistinctVertexJoinSchedule (state.join site)
        (state.join_wellFormed hwell site) rest

/-- Old component paths persist through all joins in a schedule of
distinct current vertex cycles. -/
theorem joinFold_connected_of_connected
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n))
    (hseparate : state.DistinctVertexJoinSchedule hwell sites)
    (left right : Fin n)
    (hconnected :
      (state.val.componentPermutationSystem hwell).Connected
        (Fin.cast state.property.symm left)
        (Fin.cast state.property.symm right)) :
    ((state.joinFold sites).val.componentPermutationSystem
      (state.joinFold_wellFormed hwell sites)).Connected
        (Fin.cast (state.joinFold sites).property.symm left)
        (Fin.cast (state.joinFold sites).property.symm right) := by
  induction sites generalizing state with
  | nil => simpa [joinFold] using hconnected
  | cons site rest ih =>
      rcases hseparate with ⟨hhead, htail⟩
      have hstep := state.join_connected_of_connected hwell
        site left right hhead hconnected
      change (((state.join site).joinFold rest).val.componentPermutationSystem
        ((state.join site).joinFold_wellFormed
          (state.join_wellFormed hwell site) rest)).Connected
          (Fin.cast ((state.join site).joinFold rest).property.symm left)
          (Fin.cast ((state.join site).joinFold rest).property.symm right)
      exact ih (state.join site)
        (state.join_wellFormed hwell site) htail hstep

/-- The two corners of every scheduled join are connected in the
final map, including after all later distinct-vertex joins. -/
theorem joinFold_connected_of_site
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n))
    (hseparate : state.DistinctVertexJoinSchedule hwell sites)
    (site : Fin n × Fin n)
    (hmem : site ∈ sites) :
    ((state.joinFold sites).val.componentPermutationSystem
      (state.joinFold_wellFormed hwell sites)).Connected
        (Fin.cast (state.joinFold sites).property.symm site.1)
        (Fin.cast (state.joinFold sites).property.symm site.2) := by
  induction sites generalizing state with
  | nil => simp at hmem
  | cons first rest ih =>
      rcases hseparate with ⟨hhead, htail⟩
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hjoined :
          ((state.join site).val.componentPermutationSystem
            (state.join_wellFormed hwell site)).Connected
              (Fin.cast (state.join site).property.symm site.1)
              (Fin.cast (state.join site).property.symm site.2) := by
            rcases state with ⟨code, hcount⟩
            cases hcount
            exact code.componentConnected_corners_after_join
              hwell site.1 site.2 hhead
        change (((state.join site).joinFold rest).val.componentPermutationSystem
          ((state.join site).joinFold_wellFormed
            (state.join_wellFormed hwell site) rest)).Connected
            (Fin.cast ((state.join site).joinFold rest).property.symm site.1)
            (Fin.cast ((state.join site).joinFold rest).property.symm site.2)
        exact (state.join site).joinFold_connected_of_connected
          (state.join_wellFormed hwell site) rest htail
          site.1 site.2 hjoined
      · change (((state.join first).joinFold rest).val.componentPermutationSystem
          ((state.join first).joinFold_wellFormed
            (state.join_wellFormed hwell first) rest)).Connected
            (Fin.cast ((state.join first).joinFold rest).property.symm site.1)
            (Fin.cast ((state.join first).joinFold rest).property.symm site.2)
        exact ih (state.join first)
          (state.join_wellFormed hwell first) htail hrest

end FixedDartMap

end Undec.Core.Holant.Source
