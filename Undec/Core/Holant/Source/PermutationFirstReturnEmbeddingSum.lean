module

public import Undec.Core.Holant.Source.PermutationFirstReturnEmbedding
public import Undec.Core.Holant.Source.PermutationOrbitSum

/-!
# Indexed first returns under disjoint permutation sums

Independent first-return systems combine across a disjoint union.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

/-- Disjoint first-return systems combine pointwise on the sum of
their indexed carriers. -/
theorem FirstReturnOnEmbedding.sumCongr
    {α β γ δ : Type*}
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    (leftReturn : Equiv.Perm γ) (rightReturn : Equiv.Perm δ)
    (leftEmbed : γ → α) (rightEmbed : δ → β)
    (hleft : FirstReturnOnEmbedding left leftReturn leftEmbed)
    (hright : FirstReturnOnEmbedding right rightReturn rightEmbed) :
    FirstReturnOnEmbedding
      (Equiv.Perm.sumCongr left right)
      (Equiv.Perm.sumCongr leftReturn rightReturn)
      (Sum.elim (Sum.inl ∘ leftEmbed) (Sum.inr ∘ rightEmbed)) := by
  intro point
  cases point with
  | inl point =>
      obtain ⟨length, hpositive, hfinish, havoid⟩ := hleft point
      refine ⟨length, hpositive, ?_, ?_⟩
      · rw [← zpow_natCast, sumCongr_zpow]
        exact congrArg Sum.inl hfinish
      · intro step hstep hshort other
        cases other with
        | inl other =>
            intro heq
            rw [← zpow_natCast, sumCongr_zpow] at heq
            exact havoid step hstep hshort other (Sum.inl.inj heq)
        | inr other =>
            intro heq
            rw [← zpow_natCast, sumCongr_zpow] at heq
            exact Sum.inl_ne_inr heq
  | inr point =>
      obtain ⟨length, hpositive, hfinish, havoid⟩ := hright point
      refine ⟨length, hpositive, ?_, ?_⟩
      · rw [← zpow_natCast, sumCongr_zpow]
        exact congrArg Sum.inr hfinish
      · intro step hstep hshort other
        cases other with
        | inl other =>
            intro heq
            rw [← zpow_natCast, sumCongr_zpow] at heq
            exact Sum.inr_ne_inl heq
        | inr other =>
            intro heq
            rw [← zpow_natCast, sumCongr_zpow] at heq
            exact havoid step hstep hshort other (Sum.inr.inj heq)

end Undec.Core.Holant.Source.Permutation
