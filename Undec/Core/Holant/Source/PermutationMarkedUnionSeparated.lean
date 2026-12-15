module

public import Undec.Core.Holant.Source.PermutationMarkedSegmentSwap

/-!
# Union of first-return presentations on separate face cycles

Two marked sets that lie on disjoint cycles of the ambient
permutation have independent first returns. Their union's return is
the product of the two return permutations when each fixes the
other marked set.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

theorem FirstReturnOnMarked.union_of_separateCycles
    {α : Type*}
    (permutation leftNext rightNext : Equiv.Perm α)
    (left right : Set α)
    (hseparate : ∀ a ∈ left, ∀ b ∈ right,
      ¬permutation.SameCycle a b)
    (hrightClosed : ∀ b ∈ right, rightNext b ∈ right)
    (hrightFixLeft : ∀ a ∈ left, rightNext a = a)
    (hleftFixRight : ∀ b ∈ right, leftNext b = b)
    (hleft : FirstReturnOnMarked permutation left leftNext)
    (hright : FirstReturnOnMarked permutation right rightNext) :
    FirstReturnOnMarked permutation (left ∪ right)
      (leftNext * rightNext) := by
  intro point hpoint
  rcases hpoint with hpointLeft | hpointRight
  · have hsegment := hleft point hpointLeft
    rcases hsegment with ⟨length, hpositive, hend, havoid⟩
    refine ⟨length, hpositive, ?_, ?_⟩
    · simpa [mul_apply, hrightFixLeft point hpointLeft] using hend
    · intro step hstep hshort hmem
      rcases hmem with hmemLeft | hmemRight
      · exact havoid step hstep hshort hmemLeft
      · have hcycle : permutation.SameCycle point
            ((permutation ^ step) point) := by
          refine ⟨(step : ℤ), ?_⟩
          rfl
        exact hseparate point hpointLeft _ hmemRight hcycle
  · have hsegment := hright point hpointRight
    rcases hsegment with ⟨length, hpositive, hend, havoid⟩
    refine ⟨length, hpositive, ?_, ?_⟩
    · simpa [mul_apply,
        hleftFixRight (rightNext point)
          (hrightClosed point hpointRight)] using hend
    · intro step hstep hshort hmem
      rcases hmem with hmemLeft | hmemRight
      · have hcycle : permutation.SameCycle point
            ((permutation ^ step) point) := by
          refine ⟨(step : ℤ), ?_⟩
          rfl
        exact hseparate _ hmemLeft point hpointRight hcycle.symm
      · exact havoid step hstep hshort hmemRight

end Undec.Core.Holant.Source.Permutation
