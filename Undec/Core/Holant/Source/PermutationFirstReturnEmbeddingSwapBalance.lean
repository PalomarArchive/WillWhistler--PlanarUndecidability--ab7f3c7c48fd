module

public import Undec.Core.Holant.Source.PermutationMarkedEmbeddedOrbitBalance
public import Undec.Core.Holant.Source.PermutationFirstReturnEmbedding
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Orbit-count balance for an indexed first-return system

An injectively embedded compact first-return permutation measures the
face-cycle change of any packet of output swaps at embedded targets.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

/-- A packet of swaps at embedded first-return targets changes the
ambient and compact orbit counts by the same amount. -/
theorem orbitCount_embeddedSwapFold_balance_of_firstReturn
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ambient : Equiv.Perm α) (compact : Equiv.Perm β)
    (embed : β → α) (hinjective : Function.Injective embed)
    (hreturn : FirstReturnOnEmbedding ambient compact embed)
    (packet : List (β × β)) :
    orbitCount (swapFoldFrom ambient
        (packet.map fun pair => (embed pair.1, embed pair.2))) +
      orbitCount compact =
    orbitCount ambient + orbitCount (swapFoldFrom compact packet) := by
  classical
  let embedding : β ↪ α := ⟨embed, hinjective⟩
  let next : Equiv.Perm α := compact.viaEmbedding embedding
  let marked : Set α := Set.range embed
  have hstep (point : β) : next (embed point) = embed (compact point) := by
    exact compact.viaEmbedding_apply embedding point
  have hmarkedReturn : FirstReturnOnMarked ambient marked next := by
    intro target htarget
    obtain ⟨point, rfl⟩ := htarget
    obtain ⟨length, hpositive, hfinish, havoid⟩ := hreturn point
    refine ⟨length, hpositive, ?_, ?_⟩
    · rw [hstep]
      exact hfinish
    · intro step hstepPos hshort hmem
      obtain ⟨other, hother⟩ := hmem
      exact havoid step hstepPos hshort other hother.symm
  have hclosed : ∀ point ∈ marked, next point ∈ marked := by
    intro point hpoint
    obtain ⟨port, rfl⟩ := hpoint
    exact ⟨compact port, (hstep port).symm⟩
  have hpacket : ∀ pair ∈ packet,
      embed pair.1 ∈ marked ∧ embed pair.2 ∈ marked := by
    intro pair hpair
    exact ⟨⟨pair.1, rfl⟩, ⟨pair.2, rfl⟩⟩
  exact orbitCount_embeddedSwapFold_balance ambient next compact
    marked embed hinjective hmarkedReturn hclosed hstep packet hpacket

end Undec.Core.Holant.Source.Permutation
