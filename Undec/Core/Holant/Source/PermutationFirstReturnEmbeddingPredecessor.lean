module

public import Undec.Core.Holant.Source.PermutationFirstReturnEmbedding

/-!
# Shifting a first-return section one face step backwards

Applying the inverse ambient permutation to every marked point changes
the section but preserves its first-return permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

private theorem pow_apply_symm
    {α : Type*} (ambient : Equiv.Perm α)
    (count : ℕ) (point : α) :
    (ambient ^ count) (ambient.symm point) =
      ambient.symm ((ambient ^ count) point) := by
  apply ambient.injective
  calc
    ambient ((ambient ^ count) (ambient.symm point)) =
        (ambient ^ (count + 1)) (ambient.symm point) := by
          rw [pow_succ', mul_apply]
    _ = (ambient ^ count) (ambient (ambient.symm point)) := by
          rw [pow_succ, mul_apply]
    _ = (ambient ^ count) point := by rw [ambient.apply_symm_apply]
    _ = ambient (ambient.symm ((ambient ^ count) point)) := by
          rw [ambient.apply_symm_apply]

/-- Translating an indexed first-return section one step backwards
along the ambient cycle preserves its return permutation. -/
theorem FirstReturnOnEmbedding.predecessor
    {α β : Type*} (ambient : Equiv.Perm α)
    (compact : Equiv.Perm β) (embed : β → α)
    (hreturn : FirstReturnOnEmbedding ambient compact embed) :
    FirstReturnOnEmbedding ambient compact
      (fun point => ambient.symm (embed point)) := by
  intro point
  obtain ⟨length, hpositive, hfinish, havoid⟩ := hreturn point
  refine ⟨length, hpositive, ?_, ?_⟩
  · rw [pow_apply_symm, hfinish]
  · intro step hstep hshort other heq
    rw [pow_apply_symm] at heq
    exact havoid step hstep hshort other
      (ambient.symm.injective heq)

end Undec.Core.Holant.Source.Permutation
