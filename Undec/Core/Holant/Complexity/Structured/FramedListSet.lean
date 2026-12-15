module

public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.IndexedRetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Polynomial-time replacement of one framed-list entry

The indexed retained-row host generates each physical index, compares it to
the supplied target, and chooses either the replacement or original entry.
An out-of-range target leaves the input list unchanged, matching `List.set`.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Replace one element at a supplied natural index in a framed list. -/
noncomputable def setFramedList
    {α : Type} (encoding : BitEncoding α) :
    Program ((ℕ × α) × List α) (List α)
      (prodBitEncoding
        (prodBitEncoding natBitEncoding encoding)
        (listBitEncoding encoding))
      (listBitEncoding encoding) := by
  let retainedEncoding := prodBitEncoding natBitEncoding encoding
  let indexedEncoding := prodBitEncoding natBitEncoding encoding
  let clientInputEncoding :=
    prodBitEncoding retainedEncoding indexedEncoding
  let retained :=
    projectFirst retainedEncoding indexedEncoding
  let indexed :=
    projectSecond retainedEncoding indexedEncoding
  let target :=
    (projectFirst natBitEncoding encoding).comp retained
  let replacement :=
    (projectSecond natBitEncoding encoding).comp retained
  let currentIndex :=
    (projectFirst natBitEncoding encoding).comp indexed
  let currentEntry :=
    (projectSecond natBitEncoding encoding).comp indexed
  let condition := equal.comp (currentIndex.fanout target)
  let client :
      Program ((ℕ × α) × (ℕ × α)) α
        clientInputEncoding encoding :=
    (selectByBool encoding).comp
      (condition.fanout (replacement.fanout currentEntry))
  exact
    (indexedRetainedWordRow client).transport
      (fun input => input.2.set input.1.1 input.1.2)
      (by
        rintro ⟨⟨index, value⟩, entries⟩
        simp only [indexedRetainedWordRow_run]
        apply List.ext_getElem
        · simp
        · intro position hleft hright
          simp [client, condition, target, replacement,
            currentIndex, currentEntry, retained, indexed,
            List.getElem_mapIdx, List.getElem_set]
          by_cases h : position = index
          · simp [h]
          · simp [h, Ne.symm h])

@[simp]
theorem setFramedList_run
    {α : Type} (encoding : BitEncoding α)
    (index : ℕ) (value : α) (entries : List α) :
    (setFramedList encoding).run
        ((index, value), entries) =
      entries.set index value :=
  rfl

end Undec.Core.Holant.Complexity.Structured
