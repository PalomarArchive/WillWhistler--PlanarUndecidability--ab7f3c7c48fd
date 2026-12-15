module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinMarkedReturn
public import Undec.Core.Holant.Source.PermutationMarkedOrbitCountSwap

/-!
# Ambient face-count balance for a marked corner-join schedule

The face permutation and marked first-return permutation undergo the
same target-swap packet. Their orbit-count difference is therefore
unchanged by any finite physical corner-join fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

open Undec.Core.Holant.Source.Permutation
open Equiv Equiv.Perm

/-- Transport to a fixed numbered dart carrier preserves the face
orbit count of the original `MapCode`. -/
theorem fixedFacePermutation_orbitCount_eq_faceCount
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed) :
    orbitCount (state.fixedFacePermutation hwell) =
      state.val.faceCount := by
  have hconj := orbitCount_conj_equiv
    (finCongr state.property)
    (first := state.val.facePermutation hwell)
    (second := state.fixedFacePermutation hwell)
    (fun point =>
      (transportPerm_apply (finCongr state.property)
        (state.val.facePermutation hwell) point).symm)
  exact hconj.symm.trans
    (state.val.faceCount_eq_orbitCount hwell).symm

/-- With pairwise unused physical corners, the entire list of
evolving rotation targets can be read once in the initial map. -/
theorem joinTargets_eq_initial_of_fresh
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n))
    (hports : (joinEndpoints sites).Nodup) :
    state.joinTargets sites =
      sites.map fun site =>
        (state.rotationTarget site.1,
         state.rotationTarget site.2) := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      change (site.1 :: site.2 :: joinEndpoints rest).Nodup at hports
      have hfirst := (List.nodup_cons.mp hports).1
      have htail := (List.nodup_cons.mp hports).2
      have hsecond := (List.nodup_cons.mp htail).1
      have hrest := (List.nodup_cons.mp htail).2
      have hfirstFresh (item : Fin n × Fin n)
          (hitem : item ∈ rest) :
          item.1 ≠ site.1 ∧ item.1 ≠ site.2 := by
        have hmem : item.1 ∈ joinEndpoints rest :=
          List.mem_flatMap.mpr ⟨item, hitem, by simp⟩
        exact ⟨Ne.symm (fun heq => hfirst (heq ▸ by simp [hmem])),
          Ne.symm (fun heq => hsecond (heq ▸ hmem))⟩
      have hsecondFresh (item : Fin n × Fin n)
          (hitem : item ∈ rest) :
          item.2 ≠ site.1 ∧ item.2 ≠ site.2 := by
        have hmem : item.2 ∈ joinEndpoints rest :=
          List.mem_flatMap.mpr ⟨item, hitem, by simp⟩
        exact ⟨Ne.symm (fun heq => hfirst (heq ▸ by simp [hmem])),
          Ne.symm (fun heq => hsecond (heq ▸ hmem))⟩
      change
        (state.rotationTarget site.1, state.rotationTarget site.2) ::
          (state.join site).joinTargets rest =
        (state.rotationTarget site.1, state.rotationTarget site.2) ::
          rest.map (fun item =>
            (state.rotationTarget item.1,
             state.rotationTarget item.2))
      congr 1
      rw [ih (state.join site) (state.join_wellFormed hwell site) hrest]
      apply List.map_congr_left
      intro item hitem
      have hf := hfirstFresh item hitem
      have hs := hsecondFresh item hitem
      rw [state.join_rotationTarget_of_fresh hwell site item.1
          hf.1 hf.2,
        state.join_rotationTarget_of_fresh hwell site item.2
          hs.1 hs.2]

theorem joinFold_fixedFacePermutation
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n)) :
    (state.joinFold sites).fixedFacePermutation
        (state.joinFold_wellFormed hwell sites) =
      swapFoldFrom (state.fixedFacePermutation hwell)
        (state.joinTargets sites) := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      change
        ((state.join site).joinFold rest).fixedFacePermutation
          ((state.join site).joinFold_wellFormed
            (state.join_wellFormed hwell site) rest) =
          swapFoldFrom
            (swap (state.rotationTarget site.1)
              (state.rotationTarget site.2) *
                state.fixedFacePermutation hwell)
            ((state.join site).joinTargets rest)
      rw [← state.join_fixedFacePermutation hwell site]
      exact ih (state.join site)
        (state.join_wellFormed hwell site)

theorem joinTargets_marked_of_schedule
    {n : ℕ} (state : FixedDartMap n)
    (marked : Set (Fin n))
    (sites : List (Fin n × Fin n))
    (hsites : MarkedJoinSchedule state marked sites) :
    ∀ target ∈ state.joinTargets sites,
      target.1 ∈ marked ∧ target.2 ∈ marked := by
  induction sites generalizing state with
  | nil => simp [joinTargets]
  | cons site rest ih =>
      rcases hsites with ⟨hfirst, hsecond, hrest⟩
      intro target htarget
      rcases List.mem_cons.mp htarget with hhead | htail
      · subst target
        exact ⟨hfirst, hsecond⟩
      · exact ih (state.join site) hrest target htail

/-- Exact global face-count change is measured by the much smaller
marked-return permutation. -/
theorem joinFold_orbitCount_balance
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (marked : Set (Fin n)) (next : Equiv.Perm (Fin n))
    (hreturn : FirstReturnOnMarked
      (state.fixedFacePermutation hwell) marked next)
    (hclosed : ∀ point ∈ marked, next point ∈ marked)
    (sites : List (Fin n × Fin n))
    (hsites : MarkedJoinSchedule state marked sites) :
    orbitCount
        ((state.joinFold sites).fixedFacePermutation
          (state.joinFold_wellFormed hwell sites)) +
      orbitCount next =
    orbitCount (state.fixedFacePermutation hwell) +
      orbitCount (swapFoldFrom next (state.joinTargets sites)) := by
  rw [state.joinFold_fixedFacePermutation hwell sites]
  exact orbitCount_swapFold_balance
    (state.fixedFacePermutation hwell) next marked
    (state.joinTargets sites) hreturn hclosed
    (state.joinTargets_marked_of_schedule marked sites hsites)

end Undec.Core.Holant.Source.FixedDartMap
