module

public import Undec.Core.Holant.Encoding.FinRemoval
public import Undec.Core.Holant.Encoding.IndexRemoval

/-!
# Correspondence between dependent and proof-free index removal

`FinRemoval` gives the canonical order-preserving equivalence used by
semantic diagrams.  `IndexRemoval` gives the natural-number arithmetic used
in emitted raw tables.  This module proves that the two choices are exactly
the same after erasing finite-index proofs.

The correspondence is mathematical only.  Primitive-recursive
implementations are audited separately in
`Undec.Core.Holant.Encoding.IndexRemovalComputability`.
-/

@[expose] public section

namespace Undec.Core.Holant.Encoding

open FinRemoval IndexRemoval

namespace IndexRemoval

/-- The inverse of the canonical one-position `Fin` inclusion subtracts one
exactly when the removed position lies below the surviving old index. -/
theorem finSuccAboveEquiv_symm_val
    {n : ℕ} (removed index : Fin (n + 1))
    (hsurvives : index ≠ removed) :
    ((finSuccAboveEquiv removed).symm
        ⟨index, hsurvives⟩).val =
      index.val -
        (if removed.val < index.val then 1 else 0) := by
  let compressed :=
    (finSuccAboveEquiv removed).symm
      ⟨index, hsurvives⟩
  have hrecover :
      removed.succAbove compressed = index := by
    have h :=
      (finSuccAboveEquiv removed).apply_symm_apply
        (⟨index, hsurvives⟩ :
          {candidate : Fin (n + 1) // candidate ≠ removed})
    exact congrArg Subtype.val h
  by_cases hbelow : compressed.castSucc < removed
  · rw [Fin.succAbove_of_castSucc_lt
      removed compressed hbelow] at hrecover
    have hval := congrArg Fin.val hrecover
    simp only [Fin.val_castSucc] at hval
    rw [ite_eq_right]
    · exact hval
    · intro hremovedBelow
      have hbelowVal : compressed.val < removed.val := hbelow
      omega
  · have habove : removed ≤ compressed.castSucc :=
      Fin.not_lt.mp hbelow
    rw [Fin.succAbove_of_le_castSucc
      removed compressed habove] at hrecover
    have hval := congrArg Fin.val hrecover
    simp only [Fin.val_succ] at hval
    rw [ite_eq_left]
    · omega
    · have haboveVal : removed.val ≤ compressed.val := habove
      omega

/-! ## One removed position -/

/-- For every nonempty finite cardinality, proof-free `compressOne` is
exactly the value produced by the canonical dependent survivor
equivalence. -/
theorem removeOneEquivOfIndex_val
    {size : ℕ} (removed : Fin size)
    (index : {candidate : Fin size // candidate ≠ removed}) :
    (FinRemoval.removeOneEquivOfIndex removed index).val =
      compressOne removed.val index.val.val := by
  unfold FinRemoval.removeOneEquivOfIndex
  simp only [Equiv.trans_apply]
  rw [finSuccAboveEquiv_symm_val]
  rfl

/-- Expanding a canonical one-index survivor and then proof-free
compressing it recovers the same new natural value. -/
theorem compressOne_removeOneEquivOfIndex_symm_val
    {size : ℕ} (removed : Fin size)
    (index : Fin (size - 1)) :
    compressOne removed.val
        ((FinRemoval.removeOneEquivOfIndex
          removed).symm index).val.val =
      index.val := by
  rw [← removeOneEquivOfIndex_val removed]
  exact congrArg Fin.val
    ((FinRemoval.removeOneEquivOfIndex
      removed).apply_symm_apply index)

/-- Looking up a surviving old position after proof-free one-position
deletion and compression recovers exactly the old list entry. -/
theorem getElem?_eraseOne_compressOne
    (values : List α) {removed index : ℕ}
    (_hremoved : removed < values.length)
    (_hindex : index < values.length)
    (hsurvives : index ≠ removed) :
    (eraseOne values removed)[compressOne removed index]? =
      values[index]? := by
  simp only [eraseOne, List.getElem?_eraseIdx,
    compressOne, removedBelowOne]
  split_ifs <;> congr 1 <;> omega

/-- Deleting one entry from a finite function's canonical list
presentation is exactly canonical dependent survivor reindexing. -/
theorem eraseOne_ofFn
    {size : ℕ} (values : Fin size → α)
    (removed : Fin size) :
    eraseOne (List.ofFn values) removed.val =
      List.ofFn fun index : Fin (size - 1) =>
        values
          ((FinRemoval.removeOneEquivOfIndex
            removed).symm index).val := by
  have hremovedList :
      removed.val < (List.ofFn values).length := by
    simp
  have hlength :
      (eraseOne (List.ofFn values)
        removed.val).length =
          size - 1 := by
    simpa using
      length_eraseOne (List.ofFn values) hremovedList
  apply List.ext_getElem
  · simpa using hlength
  · intro position hleft hright
    have hposition : position < size - 1 := by
      simpa using hright
    let compressed : Fin (size - 1) :=
      ⟨position, hposition⟩
    let oldSurvivor :=
      (FinRemoval.removeOneEquivOfIndex
        removed).symm compressed
    have hlookup :=
      getElem?_eraseOne_compressOne
        (List.ofFn values)
        hremovedList
        (by simp)
        (fun heq =>
          oldSurvivor.property (Fin.ext heq))
    have hcompressed :
        compressOne removed.val oldSurvivor.val.val =
          position := by
      exact
        compressOne_removeOneEquivOfIndex_symm_val
          removed compressed
    rw [hcompressed] at hlookup
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hleft,
      ← List.getElem?_eq_getElem hright]
    rw [List.getElem?_ofFn, dite_eq_left hposition]
    simpa [oldSurvivor, compressed] using hlookup

/-! ## Two removed positions -/

/-- The transported second removed position has the expected proof-free
one-position compressed value. -/
theorem afterRemovingFirst_val
    {n : ℕ} (first second : Fin (n + 2))
    (hdistinct : first ≠ second) :
    (FinRemoval.afterRemovingFirst
        first second hdistinct).val =
      second.val -
        (if first.val < second.val then 1 else 0) := by
  exact
    finSuccAboveEquiv_symm_val
      first second hdistinct.symm

/-- The first stage of canonical two-position deletion agrees with
proof-free one-position compression. -/
theorem removeFirstEquiv_val
    {n : ℕ} (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (index :
      {candidate : Fin (n + 2) //
        candidate ≠ first ∧ candidate ≠ second}) :
    ((FinRemoval.removeFirstEquiv
        first second hdistinct) index).val.val =
      index.val.val -
        (if first.val < index.val.val then 1 else 0) := by
  exact
    finSuccAboveEquiv_symm_val
      first index.val index.property.1

/-- On a canonical successor cardinality, proof-free `compressTwo` is
exactly the value erased from `removeTwoEquiv`. -/
theorem removeTwoEquiv_val
    {n : ℕ} (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (index :
      {candidate : Fin (n + 2) //
        candidate ≠ first ∧ candidate ≠ second}) :
    (FinRemoval.removeTwoEquiv
        first second hdistinct index).val =
      compressTwo first.val second.val index.val.val := by
  change
    ((finSuccAboveEquiv
        (FinRemoval.afterRemovingFirst
          first second hdistinct)).symm
      (FinRemoval.removeFirstEquiv
        first second hdistinct index)).val =
      compressTwo first.val second.val index.val.val
  rw [finSuccAboveEquiv_symm_val,
    removeFirstEquiv_val, afterRemovingFirst_val]
  have hfirstSecond : first.val ≠ second.val :=
    fun heq => hdistinct (Fin.ext heq)
  have hindexFirst : index.val.val ≠ first.val :=
    fun heq => index.property.1 (Fin.ext heq)
  have hindexSecond : index.val.val ≠ second.val :=
    fun heq => index.property.2 (Fin.ext heq)
  unfold compressTwo removedBelow
  split_ifs <;> omega

/-- For every finite cardinality, proof-free `compressTwo` is exactly the
natural value of the canonical dependent survivor equivalence. -/
theorem removeTwoEquivOfDistinct_val
    {size : ℕ} (first second : Fin size)
    (hdistinct : first ≠ second)
    (index :
      {candidate : Fin size //
        candidate ≠ first ∧ candidate ≠ second}) :
    (FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct index).val =
      compressTwo first.val second.val index.val.val := by
  unfold FinRemoval.removeTwoEquivOfDistinct
  simp only [Equiv.trans_apply]
  rw [removeTwoEquiv_val]
  rfl

/-- Expanding a canonical compressed finite index and applying proof-free
compression recovers the same natural value. -/
theorem compressTwo_removeTwoEquivOfDistinct_symm_val
    {size : ℕ} (first second : Fin size)
    (hdistinct : first ≠ second)
    (index : Fin (size - 2)) :
    compressTwo first.val second.val
        ((FinRemoval.removeTwoEquivOfDistinct
          first second hdistinct).symm index).val.val =
      index.val := by
  rw [← removeTwoEquivOfDistinct_val
    first second hdistinct]
  exact congrArg Fin.val
    ((FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct).apply_symm_apply index)

/-- Looking up a surviving old position after proof-free two-position
deletion and compression recovers exactly the old list entry. -/
theorem getElem?_eraseTwo_compressTwo
    (values : List α) {first second index : ℕ}
    (hfirst : first < values.length)
    (hsecond : second < values.length)
    (hdistinct : first ≠ second)
    (hindex : index < values.length)
    (hneFirst : index ≠ first)
    (hneSecond : index ≠ second) :
    (eraseTwo values first second)[
        compressTwo first second index]? =
      values[index]? := by
  rcases lt_or_gt_of_ne hdistinct with horder | horder
  · have hle : first ≤ second := Nat.le_of_lt horder
    simp only [eraseTwo, max_eq_right hle, min_eq_left hle,
      List.getElem?_eraseIdx, compressTwo, removedBelow]
    split_ifs <;> congr 1 <;> omega
  · have hle : second ≤ first := Nat.le_of_lt horder
    rw [eraseTwo_comm values first second,
      compressTwo_comm first second index]
    exact
      getElem?_eraseTwo_compressTwo values hsecond hfirst
        hdistinct.symm hindex hneSecond hneFirst

/-- Deleting two entries from a finite function's canonical list
presentation is exactly canonical dependent survivor reindexing. -/
theorem eraseTwo_ofFn
    {size : ℕ} (values : Fin size → α)
    (first second : Fin size)
    (hdistinct : first ≠ second) :
    eraseTwo (List.ofFn values) first.val second.val =
      List.ofFn fun index : Fin (size - 2) =>
        values
          ((FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct).symm index).val := by
  have hfirstList :
      first.val < (List.ofFn values).length := by
    simp
  have hsecondList :
      second.val < (List.ofFn values).length := by
    simp
  have hlength :
      (eraseTwo (List.ofFn values)
        first.val second.val).length =
          size - 2 := by
    simpa using
      length_eraseTwo (List.ofFn values)
        hfirstList hsecondList
        (fun heq => hdistinct (Fin.ext heq))
  apply List.ext_getElem
  · simpa using hlength
  · intro position hleft hright
    have hposition : position < size - 2 := by
      simpa using hright
    let compressed : Fin (size - 2) :=
      ⟨position, hposition⟩
    let oldSurvivor :=
      (FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct).symm compressed
    have hlookup :=
      getElem?_eraseTwo_compressTwo
        (List.ofFn values)
        hfirstList hsecondList
        (fun heq => hdistinct (Fin.ext heq))
        (by simp)
        (fun heq => oldSurvivor.property.1 (Fin.ext heq))
        (fun heq => oldSurvivor.property.2 (Fin.ext heq))
    have hcompressed :
        compressTwo first.val second.val
            oldSurvivor.val.val =
          position := by
      simpa [oldSurvivor, compressed] using
        compressTwo_removeTwoEquivOfDistinct_symm_val
          first second hdistinct compressed
    rw [hcompressed] at hlookup
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hleft,
      ← List.getElem?_eq_getElem hright]
    rw [List.getElem?_ofFn, dite_eq_left hposition]
    simpa [oldSurvivor,
      compressed] using hlookup

end IndexRemoval

end Undec.Core.Holant.Encoding
