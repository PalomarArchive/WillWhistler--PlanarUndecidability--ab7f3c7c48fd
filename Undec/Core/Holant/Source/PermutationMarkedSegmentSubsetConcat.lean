module

public import Undec.Core.Holant.Source.PermutationMarkedSegmentSwap

/-!
# Concatenating first returns after forgetting marked targets

Two successive segments for a larger marked set become one segment
for a smaller set when their shared target has been forgotten. This
also covers forgetting many marked targets at once.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

theorem FirstReturnSegment.concat_subset
    {α : Type*} (permutation : Equiv.Perm α)
    (larger smaller : Set α) (hsubset : smaller ⊆ larger)
    (start middle finish : α)
    (hmiddle : middle ∉ smaller)
    (hfirst : FirstReturnSegment permutation larger start middle)
    (hsecond : FirstReturnSegment permutation larger middle finish) :
    FirstReturnSegment permutation smaller start finish := by
  rcases hfirst with ⟨firstLength, hfirstPositive, hfirstEnd, hfirstAvoid⟩
  rcases hsecond with ⟨secondLength, hsecondPositive, hsecondEnd, hsecondAvoid⟩
  have hpow (first second : ℕ) (point : α) :
      (permutation ^ (first + second)) point =
        (permutation ^ second) ((permutation ^ first) point) := by
    rw [show permutation ^ (first + second) =
      permutation ^ second * permutation ^ first by
        rw [← pow_add, add_comm], mul_apply]
  refine ⟨firstLength + secondLength, by omega, ?_, ?_⟩
  · rw [hpow, hfirstEnd]
    exact hsecondEnd
  · intro step hpositive hshort hmem
    rcases lt_trichotomy step firstLength with hbefore | heq | hafter
    · exact hfirstAvoid step hpositive hbefore (hsubset hmem)
    · subst step
      rw [hfirstEnd] at hmem
      exact hmiddle hmem
    · have hsplit : step = firstLength + (step - firstLength) := by omega
      rw [hsplit, hpow, hfirstEnd] at hmem
      exact hsecondAvoid (step - firstLength)
        (by omega) (by omega) (hsubset hmem)

end Undec.Core.Holant.Source.Permutation
