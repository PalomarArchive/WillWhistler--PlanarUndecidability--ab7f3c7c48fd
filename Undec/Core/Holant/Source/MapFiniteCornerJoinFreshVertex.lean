module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinDistinctVertexConnectivity
public import Undec.Core.Holant.Source.PermutationSwapOrbitSeparation
public import Mathlib.Tactic

/-!
# Fresh corner sites stay in distinct vertices

A list of joins can use each old vertex at most once. If all selected
corners occupy pairwise distinct initial vertex cycles, then each pair
is still separate at its scheduled join. This fact is independent of
the face order and applies to arbitrary fixed-carrier map surgery.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Source.Permutation

namespace MapCode

private theorem pairwiseVertexSeparated_after_join
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (tail : List (Fin code.dartCount))
    (hnodup : (first :: second :: tail).Nodup)
    (hseparate : ∀ left ∈ first :: second :: tail,
      ∀ right ∈ first :: second :: tail,
        left ≠ right →
          ¬(code.rotationPermutation hwell).SameCycle left right) :
    tail.Nodup ∧
      (∀ left ∈ tail, ∀ right ∈ tail, left ≠ right →
        ¬((code.joinVertexCorners first second).rotationPermutation
          (code.joinVertexCorners_wellFormed hwell first second)).SameCycle
            left right) := by
  let rotation := code.rotationPermutation hwell
  have hfirstSecond : first ≠ second := by
    intro heq
    exact (List.nodup_cons.mp hnodup).1 (by simp [heq])
  have hselected : ¬ rotation.SameCycle first second :=
    hseparate first (by simp) second (by simp) hfirstSecond
  have hselectedTargets :
      ¬ rotation.SameCycle (rotation first) (rotation second) := by
    intro hsame
    have hfirst : rotation.SameCycle first (rotation first) :=
      (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl rotation first)
    have hsecond : rotation.SameCycle second (rotation second) :=
      (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl rotation second)
    exact hselected (hfirst.trans (hsame.trans hsecond.symm))
  have htail : tail.Nodup := (List.nodup_cons.mp
    (List.nodup_cons.mp hnodup).2).2
  refine ⟨htail, ?_⟩
  intro left hleft right hright hne
  have hleftNeSecond : left ≠ second := by
    intro heq
    exact (List.nodup_cons.mp
      (List.nodup_cons.mp hnodup).2).1 (heq ▸ hleft)
  have hrightNeSecond : right ≠ second := by
    intro heq
    exact (List.nodup_cons.mp
      (List.nodup_cons.mp hnodup).2).1 (heq ▸ hright)
  have hleftAvoids : ¬ rotation.SameCycle left (rotation second) := by
    intro hsame
    have hsecond : rotation.SameCycle second (rotation second) :=
      (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl rotation second)
    exact hseparate left (by simp [hleft]) second (by simp)
      hleftNeSecond (hsame.trans hsecond.symm)
  have hrightAvoids : ¬ rotation.SameCycle right (rotation second) := by
    intro hsame
    have hsecond : rotation.SameCycle second (rotation second) :=
      (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl rotation second)
    exact hseparate right (by simp [hright]) second (by simp)
      hrightNeSecond (hsame.trans hsecond.symm)
  rw [code.joinVertexCorners_rotationPermutation hwell first second]
  exact not_sameCycle_swap_mul_of_avoids_second rotation
    (rotation first) (rotation second) left right
    hselectedTargets hleftAvoids hrightAvoids
    (hseparate left (by simp [hleft]) right (by simp [hright]) hne)

end MapCode

namespace FixedDartMap

def joinEndpoints {n : ℕ}
    (sites : List (Fin n × Fin n)) : List (Fin n) :=
  sites.flatMap fun site => [site.1, site.2]

def PairwiseVertexSeparated {n : ℕ}
    (state : FixedDartMap n) (hwell : state.val.WellFormed)
    (ports : List (Fin n)) : Prop :=
  ports.Nodup ∧
    ∀ left ∈ ports, ∀ right ∈ ports, left ≠ right →
      ¬(state.val.rotationPermutation hwell).SameCycle
        (Fin.cast state.property.symm left)
        (Fin.cast state.property.symm right)

/-- Pairwise separated initial corner ports certify every current
distinct-vertex obligation in the exact sequential join fold. -/
theorem distinctVertexJoinSchedule_of_pairwiseVertexSeparated
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n))
    (hports : state.PairwiseVertexSeparated hwell
      (joinEndpoints sites)) :
    state.DistinctVertexJoinSchedule hwell sites := by
  induction sites generalizing state with
  | nil => trivial
  | cons site rest ih =>
      rcases state with ⟨code, hcount⟩
      cases hcount
      change ([site.1, site.2] ++ joinEndpoints rest).Nodup ∧
        (∀ left ∈ [site.1, site.2] ++ joinEndpoints rest,
          ∀ right ∈ [site.1, site.2] ++ joinEndpoints rest,
            left ≠ right →
              ¬(code.rotationPermutation hwell).SameCycle left right) at hports
      have hstep := code.pairwiseVertexSeparated_after_join
        hwell site.1 site.2 (joinEndpoints rest)
        hports.1 hports.2
      have hhead :
          ¬(code.rotationPermutation hwell).SameCycle site.1 site.2 := by
        have hne : site.1 ≠ site.2 := by
          intro heq
          exact (List.nodup_cons.mp hports.1).1 (by simp [heq])
        exact hports.2 site.1 (by simp) site.2 (by simp) hne
      refine ⟨hhead, ?_⟩
      exact ih (⟨code.joinVertexCorners site.1 site.2, rfl⟩)
        (code.joinVertexCorners_wellFormed hwell site.1 site.2)
        hstep

end FixedDartMap

end Undec.Core.Holant.Source
