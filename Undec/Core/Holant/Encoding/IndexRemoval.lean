module

public import Mathlib.Data.List.InsertIdx
public import Mathlib.Order.MinMax
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Proof-free removal and compression of finite indices

Raw diagram operations cannot carry dependent `Fin` proofs in their emitted
syntax.  This module supplies the natural-number counterparts of canonical
one- and two-position deletion:

- `compressOne` subtracts one exactly above a removed position;
- `compressTwo` subtracts the number of removed positions below a surviving
  old index;
- `eraseOne` deletes one named list position;
- `eraseTwo` deletes the higher list position first and then the lower one,
  so both arguments continue to refer to the original list.

The operations are total on malformed inputs.  Their bounds, injectivity,
strict order preservation, and exact length theorem state the guarantees
available under the in-bounds/distinct hypotheses used by validated codes.
-/

@[expose] public section

namespace Undec.Core.Holant.Encoding.IndexRemoval

/-! ## One removed position -/

/-- Number of distinguished positions strictly below `index` when there is
one removed position. -/
def removedBelowOne (removed index : ℕ) : ℕ :=
  if removed < index then 1 else 0

/-- Compress an old natural-number index after deleting `removed`.  The
intended inputs are indices distinct from the removed position. -/
def compressOne (removed index : ℕ) : ℕ :=
  index - removedBelowOne removed index

/-- Proof-free one-index compression never increases an index, including on
malformed inputs. -/
theorem compressOne_le (removed index : ℕ) :
    compressOne removed index ≤ index := by
  unfold compressOne
  exact Nat.sub_le _ _

/-- A surviving in-bounds old index compresses into the expected
`size - 1` range. -/
theorem compressOne_lt
    {size removed index : ℕ}
    (hremoved : removed < size)
    (hindex : index < size)
    (hsurvives : index ≠ removed) :
    compressOne removed index < size - 1 := by
  unfold compressOne removedBelowOne
  split <;> omega

/-- Compression is injective on indices surviving one deletion. -/
theorem compressOne_injectiveOn
    {removed firstIndex secondIndex : ℕ}
    (hfirst : firstIndex ≠ removed)
    (hsecond : secondIndex ≠ removed)
    (heq :
      compressOne removed firstIndex =
        compressOne removed secondIndex) :
    firstIndex = secondIndex := by
  unfold compressOne removedBelowOne at heq
  split at heq <;> split at heq <;> omega

/-- Compression strictly preserves the order of indices surviving one
deletion. -/
theorem compressOne_strictMonoOn
    {removed firstIndex secondIndex : ℕ}
    (hfirst : firstIndex ≠ removed)
    (hsecond : secondIndex ≠ removed)
    (hlt : firstIndex < secondIndex) :
    compressOne removed firstIndex <
      compressOne removed secondIndex := by
  unfold compressOne removedBelowOne
  split <;> split <;> omega

/-- Delete one position from a list.  This total alias fixes the operation
used by raw diagram transformations. -/
def eraseOne (values : List α) (removed : ℕ) : List α :=
  values.eraseIdx removed

/-- Total one-position deletion never increases list length. -/
theorem length_eraseOne_le (values : List α) (removed : ℕ) :
    (eraseOne values removed).length ≤ values.length := by
  exact List.length_eraseIdx_le values removed

/-- Deleting one in-bounds position reduces list length by exactly one. -/
theorem length_eraseOne
    (values : List α) {removed : ℕ}
    (hremoved : removed < values.length) :
    (eraseOne values removed).length =
      values.length - 1 := by
  exact List.length_eraseIdx_of_lt hremoved

/-- Mapping entries commutes with one-position deletion. -/
theorem eraseOne_map
    (mapEntry : α → β) (values : List α) (removed : ℕ) :
    eraseOne (values.map mapEntry) removed =
      (eraseOne values removed).map mapEntry := by
  exact List.eraseIdx_map mapEntry values removed

/-- Deleting one in-bounds natural-number entry removes exactly that
entry's contribution to the list sum. -/
theorem sum_eraseOne_add_getElem
    (values : List ℕ) {removed : ℕ}
    (hremoved : removed < values.length) :
    (eraseOne values removed).sum +
        values[removed] =
      values.sum := by
  rw [eraseOne, List.eraseIdx_eq_take_drop_succ,
    List.sum_append]
  have hsplit :=
    List.sum_take_add_sum_drop values removed
  rw [List.drop_eq_getElem_cons hremoved,
    List.sum_cons] at hsplit
  omega

/-! ## Two removed positions -/

/-- Number of the two distinguished positions strictly below `index`. -/
def removedBelow (first second index : ℕ) : ℕ :=
  (if first < index then 1 else 0) +
    (if second < index then 1 else 0)

/-- Compress an old natural-number index after deleting `first` and
`second`.  This function is intended for indices distinct from both removed
positions. -/
def compressTwo (first second index : ℕ) : ℕ :=
  index - removedBelow first second index

/-- Proof-free two-index compression never increases an index. No
in-bounds or survivor hypothesis is needed for this representation fact. -/
theorem compressTwo_le (first second index : ℕ) :
    compressTwo first second index ≤ index := by
  unfold compressTwo
  exact Nat.sub_le _ _

/-- The proof-free compression does not depend on the order in which the two
removed positions are named. -/
@[simp]
theorem compressTwo_comm (first second index : ℕ) :
    compressTwo first second index =
      compressTwo second first index := by
  simp [compressTwo, removedBelow, Nat.add_comm]

/-- A surviving in-bounds old index compresses into the expected
`size - 2` range. -/
theorem compressTwo_lt
    {size first second index : ℕ}
    (hfirst : first < size)
    (hsecond : second < size)
    (hdistinct : first ≠ second)
    (hindex : index < size)
    (hneFirst : index ≠ first)
    (hneSecond : index ≠ second) :
    compressTwo first second index < size - 2 := by
  unfold compressTwo removedBelow
  split <;> split <;> omega

/-- Compression is injective on the surviving indices of one finite
range. -/
theorem compressTwo_injectiveOn
    {first second firstIndex secondIndex : ℕ}
    (hdistinct : first ≠ second)
    (hfirstNeFirst : firstIndex ≠ first)
    (hfirstNeSecond : firstIndex ≠ second)
    (hsecondNeFirst : secondIndex ≠ first)
    (hsecondNeSecond : secondIndex ≠ second)
    (heq :
      compressTwo first second firstIndex =
        compressTwo first second secondIndex) :
    firstIndex = secondIndex := by
  unfold compressTwo removedBelow at heq
  split at heq <;> split at heq <;>
    split at heq <;> split at heq <;> omega

/-- Compression strictly preserves the order of surviving indices. -/
theorem compressTwo_strictMonoOn
    {first second firstIndex secondIndex : ℕ}
    (hdistinct : first ≠ second)
    (hfirstNeFirst : firstIndex ≠ first)
    (hfirstNeSecond : firstIndex ≠ second)
    (hsecondNeFirst : secondIndex ≠ first)
    (hsecondNeSecond : secondIndex ≠ second)
    (hlt : firstIndex < secondIndex) :
    compressTwo first second firstIndex <
      compressTwo first second secondIndex := by
  unfold compressTwo removedBelow
  split <;> split <;> split <;> split <;> omega

/-- Delete two positions referring to the original list.  Deleting the
higher position first keeps the lower position unchanged. -/
def eraseTwo (values : List α) (first second : ℕ) : List α :=
  (values.eraseIdx (max first second)).eraseIdx (min first second)

/-- Deleting two positions, including malformed out-of-range positions,
can only remove list entries. -/
theorem eraseTwo_subset (values : List α) (first second : ℕ) :
    eraseTwo values first second ⊆ values := by
  intro value hvalue
  exact
    List.eraseIdx_subset
      (List.eraseIdx_subset hvalue)

/-- Total two-position deletion never increases list length, even when one
or both requested positions are out of range. -/
theorem length_eraseTwo_le
    (values : List α) (first second : ℕ) :
    (eraseTwo values first second).length ≤ values.length := by
  unfold eraseTwo
  exact
    (List.length_eraseIdx_le
      (values.eraseIdx (max first second))
      (min first second)).trans
        (List.length_eraseIdx_le values (max first second))

/-- Two-position list deletion is symmetric in its named positions. -/
@[simp]
theorem eraseTwo_comm (values : List α) (first second : ℕ) :
    eraseTwo values first second =
      eraseTwo values second first := by
  simp [eraseTwo, max_comm, min_comm]

/-- Deleting two distinct in-bounds positions reduces list length by exactly
two. -/
theorem length_eraseTwo
    (values : List α) {first second : ℕ}
    (hfirst : first < values.length)
    (hsecond : second < values.length)
    (hdistinct : first ≠ second) :
    (eraseTwo values first second).length =
      values.length - 2 := by
  have hhigh :
      max first second < values.length :=
    (max_lt_iff.mpr ⟨hfirst, hsecond⟩)
  have hlowHigh :
      min first second < max first second :=
    min_lt_max.mpr hdistinct
  have hfirstLength :
      (values.eraseIdx (max first second)).length =
        values.length - 1 :=
    List.length_eraseIdx_of_lt hhigh
  have hlow :
      min first second <
        (values.eraseIdx (max first second)).length := by
    rw [hfirstLength]
    omega
  unfold eraseTwo
  rw [List.length_eraseIdx_of_lt hlow, hfirstLength]
  omega

/-- Mapping entries commutes with deleting two positions. -/
theorem eraseTwo_map
    (mapEntry : α → β) (values : List α)
    (first second : ℕ) :
    eraseTwo (values.map mapEntry) first second =
      (eraseTwo values first second).map mapEntry := by
  simp [eraseTwo, List.eraseIdx_map]

end Undec.Core.Holant.Encoding.IndexRemoval
