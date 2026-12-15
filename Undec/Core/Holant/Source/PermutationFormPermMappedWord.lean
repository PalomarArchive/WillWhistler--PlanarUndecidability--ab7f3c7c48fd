module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# A cyclic word under an injective map on its entries

When a mapped word has no duplicates, its `formPerm` successor at a
mapped entry is the mapped successor in the original word. The map
need only be injective on this word; it may collide elsewhere.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv

theorem formPerm_map_apply_of_mem
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (word : List α) (embed : α → β)
    (hnodup : (word.map embed).Nodup)
    (point : α) (hpoint : point ∈ word) :
    List.formPerm (word.map embed) (embed point) =
      embed (List.formPerm word point) := by
  obtain ⟨index, hindex, hget⟩ := List.mem_iff_getElem.mp hpoint
  have hmapIndex : index < (word.map embed).length := by
    simpa only [List.length_map] using hindex
  have hsource := List.formPerm_apply_getElem word
    (List.Nodup.of_map embed hnodup) index hindex
  have htarget := List.formPerm_apply_getElem (word.map embed)
    hnodup index hmapIndex
  have hnext : (index + 1) % word.length < word.length :=
    Nat.mod_lt _ (by omega)
  have hmapped : List.formPerm (word.map embed) (embed word[index]) =
      embed (word[(index + 1) % word.length]'hnext) := by
    simpa only [List.getElem_map, List.length_map] using htarget
  rw [← hget]
  exact hmapped.trans (congrArg embed hsource.symm)

end Undec.Core.Holant.Source.Permutation
