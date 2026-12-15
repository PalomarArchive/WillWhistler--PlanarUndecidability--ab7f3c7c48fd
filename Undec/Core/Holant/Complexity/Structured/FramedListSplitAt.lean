module

public import Undec.Core.Holant.Complexity.Structured.IndexedRetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# Splitting a framed list at an input-supplied count

The indexed row host visits each physical entry once and supplies its
zero-based index. A binary comparison with the retained count routes the
entry to either output list. The count never controls a machine loop.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

private theorem mapIdx_take_aux {α : Type}
    (values : List α) (count offset : ℕ) :
    ((values.mapIdx fun i value =>
      if i + offset < count then [value] else []).flatten) =
      values.take (count - offset) := by
  induction values generalizing offset with
  | nil => simp
  | cons value values ih =>
      rw [List.mapIdx_cons, List.flatten_cons]
      have hshift :
          (values.mapIdx fun i x =>
            if (i + 1) + offset < count then [x] else []).flatten =
          values.take (count - (offset + 1)) := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using ih (offset + 1)
      rw [hshift]
      by_cases h : offset < count
      · have hcount : count - offset =
          count - (offset + 1) + 1 := by omega
        simp [h, hcount]
      · have hcount : count - offset = 0 := by omega
        have hcount' : count - (offset + 1) = 0 := by omega
        simp [h, hcount, hcount']

private theorem mapIdx_drop_aux {α : Type}
    (values : List α) (count offset : ℕ) :
    ((values.mapIdx fun i value =>
      if i + offset < count then [] else [value]).flatten) =
      values.drop (count - offset) := by
  induction values generalizing offset with
  | nil => simp
  | cons value values ih =>
      rw [List.mapIdx_cons, List.flatten_cons]
      have hshift :
          (values.mapIdx fun i x =>
            if (i + 1) + offset < count then [] else [x]).flatten =
          values.drop (count - (offset + 1)) := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using ih (offset + 1)
      rw [hshift]
      by_cases h : offset < count
      · have hcount : count - offset =
          count - (offset + 1) + 1 := by omega
        simp [h, hcount]
      · have hcount : count - offset = 0 := by omega
        have hcount' : count - (offset + 1) = 0 := by omega
        simp [h, hcount, hcount']

/-- Prefix frames chosen by their physical indices are exactly `take`. -/
theorem mapIdx_flatten_take {α : Type}
    (values : List α) (count : ℕ) :
    ((values.mapIdx fun i value =>
      if i < count then [value] else []).flatten) =
      values.take count := by
  simpa using mapIdx_take_aux values count 0

/-- Complementary physical indices are exactly `drop`. -/
theorem mapIdx_flatten_drop {α : Type}
    (values : List α) (count : ℕ) :
    ((values.mapIdx fun i value =>
      if i < count then [] else [value]).flatten) =
      values.drop count := by
  simpa using mapIdx_drop_aux values count 0

noncomputable section

/-- One indexed row client sends an entry to a singleton or an empty
framed list according to its physical index and the retained count. -/
noncomputable def indexedSplitEntryProgram
    {α : Type} (encoding : BitEncoding α)
    (keepPrefix : Bool) :
    Program (ℕ × (ℕ × α)) (List α)
      (prodBitEncoding natBitEncoding
        (prodBitEncoding natBitEncoding encoding))
      (listBitEncoding encoding) := by
  let I := prodBitEncoding natBitEncoding
    (prodBitEncoding natBitEncoding encoding)
  let L := listBitEncoding encoding
  let retained : Program (ℕ × (ℕ × α)) ℕ I natBitEncoding :=
    projectFirst natBitEncoding
      (prodBitEncoding natBitEncoding encoding)
  let indexed : Program (ℕ × (ℕ × α)) (ℕ × α) I
      (prodBitEncoding natBitEncoding encoding) :=
    projectSecond natBitEncoding
      (prodBitEncoding natBitEncoding encoding)
  let index : Program (ℕ × (ℕ × α)) ℕ I natBitEncoding :=
    (projectFirst natBitEncoding encoding).comp indexed
  let entry : Program (ℕ × (ℕ × α)) α I encoding :=
    (projectSecond natBitEncoding encoding).comp indexed
  let before : Program (ℕ × (ℕ × α)) Bool I boolBitEncoding :=
    lessThan.comp (index.fanout retained)
  let singleton : Program (ℕ × (ℕ × α)) (List α) I L :=
    (singletonFramedList encoding).comp entry
  let empty : Program (ℕ × (ℕ × α)) (List α) I L :=
    constant I L []
  let candidates : Program (ℕ × (ℕ × α))
      (List α × List α) I (prodBitEncoding L L) :=
    if keepPrefix then singleton.fanout empty
    else empty.fanout singleton
  exact ((selectByBool L).comp
    (before.fanout candidates)).transport
      (fun input =>
        if (decide (input.2.1 < input.1)) == keepPrefix
        then [input.2.2] else [])
      (fun input => by
        rcases input with ⟨count, position, value⟩
        cases keepPrefix <;>
          by_cases h : position < count <;>
            simp [h, candidates, before, singleton, empty,
              retained, indexed, entry, index])

@[simp] theorem indexedSplitEntryProgram_run
    {α : Type} (encoding : BitEncoding α)
    (keepPrefix : Bool) (count index : ℕ) (value : α) :
    (indexedSplitEntryProgram encoding keepPrefix).run
        (count, (index, value)) =
      if (decide (index < count)) == keepPrefix
      then [value] else [] := rfl

/-- Variable-length prefix extraction, scanning physical list frames once. -/
noncomputable def takeFramedList
    {α : Type} (encoding : BitEncoding α) :
    Program (ℕ × List α) (List α)
      (prodBitEncoding natBitEncoding (listBitEncoding encoding))
      (listBitEncoding encoding) :=
  ((flattenFramedList encoding).comp
    (indexedRetainedWordRow
      (indexedSplitEntryProgram encoding true))).transport
        (fun pair => pair.2.take pair.1)
        (fun pair => by
          rcases pair with ⟨count, values⟩
          simp only [Program.comp_run, flattenFramedList_run,
            indexedRetainedWordRow_run]
          simp only [indexedSplitEntryProgram_run]
          have hmap :
              (fun (i : ℕ) (value : α) =>
                if (decide (i < count)) == true
                then [value] else []) =
              (fun i value => if i < count then [value] else []) := by
            funext i value
            by_cases h : i < count <;> simp [h]
          rw [hmap]
          exact mapIdx_flatten_take values count)

@[simp] theorem takeFramedList_run
    {α : Type} (encoding : BitEncoding α)
    (count : ℕ) (values : List α) :
    (takeFramedList encoding).run (count, values) =
      values.take count := rfl

/-- Variable-length suffix extraction from the same physical count/list
input representation. -/
noncomputable def dropVariableFramedList
    {α : Type} (encoding : BitEncoding α) :
    Program (ℕ × List α) (List α)
      (prodBitEncoding natBitEncoding (listBitEncoding encoding))
      (listBitEncoding encoding) :=
  ((flattenFramedList encoding).comp
    (indexedRetainedWordRow
      (indexedSplitEntryProgram encoding false))).transport
        (fun pair => pair.2.drop pair.1)
        (fun pair => by
          rcases pair with ⟨count, values⟩
          simp only [Program.comp_run, flattenFramedList_run,
            indexedRetainedWordRow_run]
          simp only [indexedSplitEntryProgram_run]
          have hmap :
              (fun (i : ℕ) (value : α) =>
                if (decide (i < count)) == false
                then [value] else []) =
              (fun i value => if i < count then [] else [value]) := by
            funext i value
            by_cases h : i < count <;> simp [h]
          rw [hmap]
          exact mapIdx_flatten_drop values count)

@[simp] theorem dropVariableFramedList_run
    {α : Type} (encoding : BitEncoding α)
    (count : ℕ) (values : List α) :
    (dropVariableFramedList encoding).run (count, values) =
      values.drop count := rfl

/-- Split a framed list at an input-supplied count. The entire operation
uses standard TM2 programs with polynomial bounds in the physical input
word, even when the numeric count exceeds the list length. -/
noncomputable def splitAtFramedList
    {α : Type} (encoding : BitEncoding α) :
    Program (ℕ × List α) (List α × List α)
      (prodBitEncoding natBitEncoding (listBitEncoding encoding))
      (prodBitEncoding (listBitEncoding encoding)
        (listBitEncoding encoding)) :=
  ((takeFramedList encoding).fanout
    (dropVariableFramedList encoding)).transport
      (fun pair => (pair.2.take pair.1, pair.2.drop pair.1))
      (fun _ => rfl)

@[simp] theorem splitAtFramedList_run
    {α : Type} (encoding : BitEncoding α)
    (count : ℕ) (values : List α) :
    (splitAtFramedList encoding).run (count, values) =
      (values.take count, values.drop count) := rfl

end

end Undec.Core.Holant.Complexity.Structured
