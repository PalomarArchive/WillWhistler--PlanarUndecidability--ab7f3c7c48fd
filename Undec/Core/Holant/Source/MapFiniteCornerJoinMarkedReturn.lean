module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinFreshTarget
public import Undec.Core.Holant.Source.MapFiniteCornerJoinFreshVertex
public import Undec.Core.Holant.Source.PermutationMarkedSegmentSwap
public import Undec.Core.Holant.Source.PermutationFreshSwapFold
public import Undec.Core.Holant.Source.MapDisjointSumMarkedFirstReturn

/-!
# Marked face returns through finite corner joins

When every current rotation target belongs to a fixed marked set,
each physical corner join swaps exactly those two targets in both the
ambient face permutation and its marked first-return permutation.
The statement retains the actual evolving targets; no planarity or
face-validity hypothesis is needed.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Source.Permutation
open Equiv Equiv.Perm

namespace FixedDartMap

/-- Face permutation on the fixed numbered carrier. -/
noncomputable def fixedFacePermutation {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed) : Equiv.Perm (Fin n) :=
  transportPerm (finCongr state.property)
    (state.val.facePermutation hwell)

theorem fixedFacePermutation_apply {n : ℕ}
    (state : FixedDartMap n) (hwell : state.val.WellFormed)
    (dart : Fin n) :
    state.fixedFacePermutation hwell dart = state.faceStep dart := by
  apply Fin.ext
  rfl

theorem join_fixedFacePermutation {n : ℕ}
    (state : FixedDartMap n) (hwell : state.val.WellFormed)
    (site : Fin n × Fin n) :
    (state.join site).fixedFacePermutation
        (state.join_wellFormed hwell site) =
      swap (state.rotationTarget site.1)
        (state.rotationTarget site.2) *
          state.fixedFacePermutation hwell := by
  ext dart
  rw [mul_apply, state.fixedFacePermutation_apply,
    (state.join site).fixedFacePermutation_apply,
    state.join_faceStep]

/-- The actual target list, read against each evolving physical map,
is a valid marked-target list for the initial first-return certificate. -/
def MarkedJoinSchedule {n : ℕ} (state : FixedDartMap n)
    (marked : Set (Fin n)) :
    List (Fin n × Fin n) → Prop
  | [] => True
  | site :: rest =>
      state.rotationTarget site.1 ∈ marked ∧
      state.rotationTarget site.2 ∈ marked ∧
      MarkedJoinSchedule (state.join site) marked rest

/-- Distinct scheduled corners retain their initial rotation targets.
It suffices to check marked membership once, in the initial map. -/
theorem markedJoinSchedule_of_fresh {n : ℕ}
    (state : FixedDartMap n) (hwell : state.val.WellFormed)
    (marked : Set (Fin n)) (sites : List (Fin n × Fin n))
    (hports : (joinEndpoints sites).Nodup)
    (hinitial : ∀ site ∈ sites,
      state.rotationTarget site.1 ∈ marked ∧
      state.rotationTarget site.2 ∈ marked) :
    MarkedJoinSchedule state marked sites := by
  induction sites generalizing state with
  | nil => trivial
  | cons site rest ih =>
      have hhead := hinitial site (by simp)
      have htail : ∀ item ∈ rest,
          (state.join site).rotationTarget item.1 ∈ marked ∧
          (state.join site).rotationTarget item.2 ∈ marked := by
        intro item hitem
        have hold := hinitial item (by simp [hitem])
        have hmemFirst : item.1 ∈ joinEndpoints rest := by
          exact List.mem_flatMap.mpr ⟨item, hitem, by simp⟩
        have hmemSecond : item.2 ∈ joinEndpoints rest := by
          exact List.mem_flatMap.mpr ⟨item, hitem, by simp⟩
        change (site.1 :: site.2 :: joinEndpoints rest).Nodup at hports
        have hnotFirst := (List.nodup_cons.mp hports).1
        have htailNodup := (List.nodup_cons.mp hports).2
        have hnotSecond := (List.nodup_cons.mp htailNodup).1
        constructor
        · rw [state.join_rotationTarget_of_fresh hwell site item.1
            (Ne.symm (fun heq => hnotFirst (heq ▸ by simp [hmemFirst])))
            (Ne.symm (fun heq => hnotSecond (heq ▸ hmemFirst)))]
          exact hold.1
        · rw [state.join_rotationTarget_of_fresh hwell site item.2
            (Ne.symm (fun heq => hnotFirst (heq ▸ by simp [hmemSecond])))
            (Ne.symm (fun heq => hnotSecond (heq ▸ hmemSecond)))]
          exact hold.2
      change state.rotationTarget site.1 ∈ marked ∧
        state.rotationTarget site.2 ∈ marked ∧
        MarkedJoinSchedule (state.join site) marked rest
      have hrestPorts : (joinEndpoints rest).Nodup := by
        change (site.1 :: site.2 :: joinEndpoints rest).Nodup at hports
        exact (List.nodup_cons.mp
          (List.nodup_cons.mp hports).2).2
      exact ⟨hhead.1, hhead.2,
        ih (state.join site) (state.join_wellFormed hwell site)
          hrestPorts htail⟩

/-- The marked first-return permutation is updated by exactly the
same sequence of output swaps as the full face permutation. -/
theorem joinFold_firstReturnOnMarked {n : ℕ}
    (state : FixedDartMap n) (hwell : state.val.WellFormed)
    (marked : Set (Fin n)) (next : Equiv.Perm (Fin n))
    (hreturn : FirstReturnOnMarked
      (state.fixedFacePermutation hwell) marked next)
    (sites : List (Fin n × Fin n))
    (hsites : MarkedJoinSchedule state marked sites) :
    FirstReturnOnMarked
      ((state.joinFold sites).fixedFacePermutation
        (state.joinFold_wellFormed hwell sites))
      marked (swapFoldFrom next (state.joinTargets sites)) := by
  induction sites generalizing state next with
  | nil => simpa [joinFold, joinTargets, swapFoldFrom] using hreturn
  | cons site rest ih =>
      rcases hsites with ⟨hfirst, hsecond, hrest⟩
      have hnew : FirstReturnOnMarked
          ((state.join site).fixedFacePermutation
            (state.join_wellFormed hwell site))
          marked
          (swap (state.rotationTarget site.1)
            (state.rotationTarget site.2) * next) := by
        rw [state.join_fixedFacePermutation hwell site]
        exact hreturn.swap _ marked next _ _ hfirst hsecond
      change FirstReturnOnMarked
        (((state.join site).joinFold rest).fixedFacePermutation
          ((state.join site).joinFold_wellFormed
            (state.join_wellFormed hwell site) rest))
        marked
        (swapFoldFrom
          (swap (state.rotationTarget site.1)
            (state.rotationTarget site.2) * next)
          ((state.join site).joinTargets rest))
      exact ih (state.join site)
        (state.join_wellFormed hwell site)
        (swap (state.rotationTarget site.1)
          (state.rotationTarget site.2) * next)
        hnew hrest

end FixedDartMap
end Undec.Core.Holant.Source
