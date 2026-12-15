module

public import Undec.Core.Holant.Source.PermutationMarkedOrbitReflect
public import Undec.Core.Holant.Source.PermutationFreshSwapFold
public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# Orbit-count balance under marked output swaps

A swap at two marked targets merges or splits an ambient face exactly
when it merges or splits the marked first-return cycle. Thus the
difference between the ambient and marked-return orbit counts is
invariant under any finite packet of such swaps. This includes all
unmarked internal faces without explicitly listing them.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem marked_closed_swap
    (next : Equiv.Perm α) (marked : Set α)
    (a b : α) (ha : a ∈ marked) (hb : b ∈ marked)
    (hclosed : ∀ point ∈ marked, next point ∈ marked) :
    ∀ point ∈ marked,
      (swap a b * next) point ∈ marked := by
  intro point hpoint
  rw [mul_apply]
  have hnext := hclosed point hpoint
  by_cases hfirst : next point = a
  · rw [hfirst, Equiv.swap_apply_left]
    exact hb
  by_cases hsecond : next point = b
  · rw [hsecond, Equiv.swap_apply_right]
    exact ha
  · rw [Equiv.swap_apply_of_ne_of_ne hfirst hsecond]
    exact hnext

/-- One marked target swap changes the two orbit counts by the same
amount, whether it joins two cycles or splits one. -/
theorem orbitCount_swap_balance
    (permutation next : Equiv.Perm α) (marked : Set α)
    (a b : α) (ha : a ∈ marked) (hb : b ∈ marked)
    (hreturn : FirstReturnOnMarked permutation marked next)
    (hclosed : ∀ point ∈ marked, next point ∈ marked) :
    orbitCount (swap a b * permutation) + orbitCount next =
      orbitCount permutation + orbitCount (swap a b * next) := by
  by_cases hab : a = b
  · subst b
    simp only [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]
  by_cases hsame : permutation.SameCycle a b
  · have hsameNext := (hreturn.sameCycle_iff
      permutation next marked hclosed a b ha hb).mp hsame
    have hambient := orbitCount_swap_mul_of_sameCycle hab hsame
    have hmarked := orbitCount_swap_mul_of_sameCycle hab hsameNext
    omega
  · have hnotNext : ¬next.SameCycle a b := by
      intro hcycle
      exact hsame ((hreturn.sameCycle_iff
        permutation next marked hclosed a b ha hb).mpr hcycle)
    have hambient := orbitCount_swap_mul_of_not_sameCycle hsame
    have hmarked := orbitCount_swap_mul_of_not_sameCycle hnotNext
    omega

/-- Ambient-minus-return orbit count stays constant over a finite
packet of swaps at marked targets. -/
theorem orbitCount_swapFold_balance
    (permutation next : Equiv.Perm α) (marked : Set α)
    (packet : List (α × α))
    (hreturn : FirstReturnOnMarked permutation marked next)
    (hclosed : ∀ point ∈ marked, next point ∈ marked)
    (hpacket : ∀ pair ∈ packet,
      pair.1 ∈ marked ∧ pair.2 ∈ marked) :
    orbitCount (swapFoldFrom permutation packet) + orbitCount next =
      orbitCount permutation + orbitCount (swapFoldFrom next packet) := by
  induction packet generalizing permutation next with
  | nil => simp [swapFoldFrom]
  | cons pair rest ih =>
      have hhead := hpacket pair (by simp)
      have htail : ∀ item ∈ rest,
          item.1 ∈ marked ∧ item.2 ∈ marked := by
        intro item hitem
        exact hpacket item (by simp [hitem])
      have hlocal := orbitCount_swap_balance permutation next
        marked pair.1 pair.2 hhead.1 hhead.2 hreturn hclosed
      have hreturn' := hreturn.swap permutation marked next
        pair.1 pair.2 hhead.1 hhead.2
      have hclosed' := marked_closed_swap next marked
        pair.1 pair.2 hhead.1 hhead.2 hclosed
      have hrest := ih
        (swap pair.1 pair.2 * permutation)
        (swap pair.1 pair.2 * next)
        hreturn' hclosed' htail
      change orbitCount
          (swapFoldFrom (swap pair.1 pair.2 * permutation) rest) +
          orbitCount next =
        orbitCount permutation +
          orbitCount
            (swapFoldFrom (swap pair.1 pair.2 * next) rest)
      omega

end Undec.Core.Holant.Source.Permutation
