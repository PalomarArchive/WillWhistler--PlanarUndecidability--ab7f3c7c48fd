module

public import Undec.Core.Holant.Source.PermutationMarkedOrbitCountSwap
public import Undec.Core.Holant.Source.PermutationInjectiveOrbitSemiconjugacy

/-!
# Ambient face balance against a compact embedded return

The compact permutation need only embed into the marked first-return
permutation; it need not cover every marked or unmarked dart. Each
embedded target swap changes its cycle count by the same amount as
the ambient face count. This is the form needed for physical grids.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

variable {α β : Type*} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

/-- One output swap has the same orbit-count effect on two finite
permutations when their selected target pairs have the same old
same-cycle relation. -/
theorem orbitCount_swap_balance_of_cycle_iff
    (ambient : Equiv.Perm α) (compact : Equiv.Perm β)
    (a b : α) (u v : β)
    (heq : a = b ↔ u = v)
    (hcycle : ambient.SameCycle a b ↔
      compact.SameCycle u v) :
    orbitCount (swap a b * ambient) + orbitCount compact =
      orbitCount ambient + orbitCount (swap u v * compact) := by
  by_cases hab : a = b
  · have huv := heq.mp hab
    subst b
    subst v
    simp only [swap_self, ← Equiv.Perm.one_def, one_mul]
  have huv : u ≠ v := fun h => hab (heq.mpr h)
  by_cases hsame : ambient.SameCycle a b
  · have hsame' := hcycle.mp hsame
    have hleft := orbitCount_swap_mul_of_sameCycle hab hsame
    have hright := orbitCount_swap_mul_of_sameCycle huv hsame'
    omega
  · have hnot : ¬compact.SameCycle u v :=
      fun h => hsame (hcycle.mpr h)
    have hleft := orbitCount_swap_mul_of_not_sameCycle hsame
    have hright := orbitCount_swap_mul_of_not_sameCycle hnot
    omega

/-- A physical face permutation and any injectively embedded compact
first-return permutation retain their orbit-count difference across
an arbitrary packet of marked target swaps. -/
theorem orbitCount_embeddedSwapFold_balance
    (ambient next : Equiv.Perm α)
    (compact : Equiv.Perm β) (marked : Set α)
    (embed : β → α) (hinjective : Function.Injective embed)
    (hreturn : FirstReturnOnMarked ambient marked next)
    (hclosed : ∀ point ∈ marked, next point ∈ marked)
    (hstep : ∀ point, next (embed point) = embed (compact point))
    (packet : List (β × β))
    (hmarked : ∀ pair ∈ packet,
      embed pair.1 ∈ marked ∧ embed pair.2 ∈ marked) :
    orbitCount
        (swapFoldFrom ambient
          (packet.map fun pair => (embed pair.1, embed pair.2))) +
      orbitCount compact =
    orbitCount ambient + orbitCount (swapFoldFrom compact packet) := by
  induction packet generalizing ambient next compact with
  | nil => simp [swapFoldFrom]
  | cons pair rest ih =>
      have hhead := hmarked pair (by simp)
      have htail : ∀ item ∈ rest,
          embed item.1 ∈ marked ∧ embed item.2 ∈ marked := by
        intro item hitem
        exact hmarked item (by simp [hitem])
      have hcycle : ambient.SameCycle
          (embed pair.1) (embed pair.2) ↔
          compact.SameCycle pair.1 pair.2 :=
        (hreturn.sameCycle_iff ambient next marked hclosed
          (embed pair.1) (embed pair.2)
          hhead.1 hhead.2).trans
          (sameCycle_iff_of_injective_semiconjugacy
            compact next embed hinjective hstep pair.1 pair.2)
      have hlocal := orbitCount_swap_balance_of_cycle_iff
        ambient compact (embed pair.1) (embed pair.2)
        pair.1 pair.2
        ⟨fun h => hinjective h, fun h => congrArg embed h⟩
        hcycle
      have hreturn' := hreturn.swap ambient marked next
        (embed pair.1) (embed pair.2) hhead.1 hhead.2
      have hclosed' := marked_closed_swap next marked
        (embed pair.1) (embed pair.2)
        hhead.1 hhead.2 hclosed
      have hstep' (point : β) :
          (swap (embed pair.1) (embed pair.2) * next)
              (embed point) =
            embed ((swap pair.1 pair.2 * compact) point) := by
        rw [mul_apply, hstep, mul_apply]
        exact swap_embed embed hinjective pair.1 pair.2
          (compact point)
      have hrest := ih
        (swap (embed pair.1) (embed pair.2) * ambient)
        (swap (embed pair.1) (embed pair.2) * next)
        (swap pair.1 pair.2 * compact)
        hreturn' hclosed' hstep' htail
      change orbitCount
          (swapFoldFrom
            (swap (embed pair.1) (embed pair.2) * ambient)
            (rest.map fun item => (embed item.1, embed item.2))) +
          orbitCount compact =
        orbitCount ambient +
          orbitCount (swapFoldFrom
            (swap pair.1 pair.2 * compact) rest)
      omega

end Undec.Core.Holant.Source.Permutation
