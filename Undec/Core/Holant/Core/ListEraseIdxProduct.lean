module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Nodup

/-!
# Products after deleting a physical list position

The framed-list machines erase by a natural-number position.  The
mathematical interpolation formulas use a finite product over every
index except one.  This lemma identifies the two products without any
nonzero or distinctness assumption on the list values.
-/

@[expose] public section

namespace Undec.Core.Holant

open scoped BigOperators

/-- A list product after erasing one index is the corresponding finite
product over all remaining indices. -/
theorem list_eraseIdx_map_prod_eq_finset
    {α M : Type*} [CommMonoid M]
    (values : List α) (i : Fin values.length) (f : α → M) :
    ((values.eraseIdx i.val).map f).prod =
      ∏ j ∈ (Finset.univ : Finset (Fin values.length)).erase i,
        f (values.get j) := by
  classical
  let indices := List.finRange values.length
  have hindexBound : i.val < indices.length := by
    simp [indices, i.isLt]
  have hget : indices[i.val] = i := by
    simp [indices]
  have hvalues : indices.map values.get = values := by
    simp [indices]
  have hdelete :
      (indices.erase i).map values.get = values.eraseIdx i.val := by
    rw [← hget, (List.nodup_finRange values.length).erase_getElem
      i.val hindexBound]
    rw [hget, ← List.eraseIdx_map, hvalues]
  rw [← hdelete, List.map_map]
  have hfinset : (indices.erase i).toFinset =
      (Finset.univ : Finset (Fin values.length)).erase i := by
    ext j
    simp [indices, (List.nodup_finRange values.length).mem_erase_iff]
  rw [← hfinset]
  simpa only [Function.comp_def] using
    (List.prod_toFinset
      (fun j : Fin values.length => f (values.get j))
      ((List.nodup_finRange values.length).erase i)).symm

end Undec.Core.Holant
