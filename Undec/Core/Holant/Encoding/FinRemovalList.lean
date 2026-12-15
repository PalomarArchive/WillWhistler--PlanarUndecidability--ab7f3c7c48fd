module

public import Undec.Core.Holant.Encoding.FinRemoval
public import Undec.Core.Holant.Encoding.FinitePi

/-!
# Finite-table deletion and framed-list deletion

The index map used by typed vertex excision is the same order-preserving
deletion used by the concrete framed-list erasure machine. This module
records the exact list equality needed to transport that machine to a
dependent vertex-label table.
-/

@[expose] public section

namespace Undec.Core.Holant.Encoding.FinRemoval

/-- The surviving-index equivalence expands to the ordinary `succAbove`
index after normalizing the old cardinality. -/
theorem removeOneEquivOfIndex_symm_val {size : ℕ}
    (removed : Fin size) (index : Fin (size - 1)) :
    (((removeOneEquivOfIndex removed).symm index).val).val =
      (normaliseForOne removed removed).succAbove index := by
  rfl

end Undec.Core.Holant.Encoding.FinRemoval

namespace Undec.Core.Holant.Encoding

/-- Deleting one position from a concrete list is the same as reading the
remaining finite table through the canonical increasing index map. -/
theorem ofFn_succAbove_eraseIdx {α : Type} {n : ℕ}
    (removed : Fin (n + 1)) (table : Fin (n + 1) → α) :
    List.ofFn (fun index : Fin n => table (removed.succAbove index)) =
      (List.ofFn table).eraseIdx removed.val := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx_of_lt, removed.isLt]
  · intro index hleft hright
    rw [List.getElem_ofFn, List.getElem_eraseIdx]
    split_ifs with hlt
    · rw [List.getElem_ofFn]
      simp [Fin.succAbove, Fin.lt_def, hlt]
    · rw [List.getElem_ofFn]
      simp [Fin.succAbove, Fin.lt_def, hlt]

/-- The specific survivor equivalence used by typed vertex excision
serializes to literal framed-list entry deletion. -/
theorem ofFn_removeOneEquivOfIndex_eraseIdx {α : Type} {size : ℕ}
    (removed : Fin size) (table : Fin size → α) :
    List.ofFn
        (fun index : Fin (size - 1) =>
          table (((FinRemoval.removeOneEquivOfIndex removed).symm index).val)) =
      (List.ofFn table).eraseIdx removed.val := by
  cases size with
  | zero => exact Fin.elim0 removed
  | succ n =>
    change List.ofFn
        (fun index : Fin n =>
          table (((FinRemoval.removeOneEquivOfIndex removed).symm index).val)) =
      (List.ofFn table).eraseIdx removed.val
    rw [← ofFn_succAbove_eraseIdx removed table]
    congr 1

end Undec.Core.Holant.Encoding
