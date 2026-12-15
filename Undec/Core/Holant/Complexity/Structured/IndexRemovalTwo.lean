module

public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Encoding.IndexRemoval

/-!
# Two-index removal as structured bit programs

The raw pair-glue operation deletes two boundary positions and compresses
every surviving reference.  These programs implement the exact total
natural-number and list operations, including coincident or out-of-range
indices, using the already audited standard TM2 primitives.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

-- The encoding of two removal positions followed by an old index.
local notation "threeIndexEncoding" =>
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    natBitEncoding

/-- Binary-natural compression after deleting two named positions. -/
noncomputable def compressTwo :
    Program ((ℕ × ℕ) × ℕ) ℕ
      threeIndexEncoding natBitEncoding := by
  let pairEncoding :=
    prodBitEncoding natBitEncoding natBitEncoding
  let getPair :=
    projectFirst pairEncoding natBitEncoding
  let getIndex :=
    projectSecond pairEncoding natBitEncoding
  let getFirst :=
    (projectFirst natBitEncoding natBitEncoding).comp
      getPair
  let getSecond :=
    (projectSecond natBitEncoding natBitEncoding).comp
      getPair
  let firstBelow :=
    lessThan.comp (getFirst.fanout getIndex)
  let secondBelow :=
    lessThan.comp (getSecond.fanout getIndex)
  let boolToNat :
      Program Bool ℕ boolBitEncoding natBitEncoding :=
    ofFiniteDomain boolBitEncoding natBitEncoding
      Bool.toNat
  let removedBelow :=
    add.comp
      ((boolToNat.comp firstBelow).fanout
        (boolToNat.comp secondBelow))
  exact
    (subtract.comp
      (getIndex.fanout removedBelow)).transport
        (fun input =>
          Undec.Core.Holant.Encoding.IndexRemoval.compressTwo
            input.1.1 input.1.2 input.2)
        (fun input => by
          rcases input with ⟨⟨first, second⟩, index⟩
          by_cases hfirst : first < index <;>
            by_cases hsecond : second < index <;>
            simp [getPair, getIndex, getFirst, getSecond,
              firstBelow, secondBelow, boolToNat,
              removedBelow,
              Undec.Core.Holant.Encoding.IndexRemoval.compressTwo,
              Undec.Core.Holant.Encoding.IndexRemoval.removedBelow,
              hfirst, hsecond])

@[simp]
theorem compressTwo_run
    (first second index : ℕ) :
    compressTwo.run ((first, second), index) =
      Undec.Core.Holant.Encoding.IndexRemoval.compressTwo
        first second index :=
  rfl

/-- The larger of two canonically encoded natural numbers. -/
noncomputable def maxNatural :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding := by
  let first :=
    projectFirst natBitEncoding natBitEncoding
  let second :=
    projectSecond natBitEncoding natBitEncoding
  let condition := lessThan
  exact
    ((selectByBool natBitEncoding).comp
      (condition.fanout (second.fanout first))).transport
        (fun input => max input.1 input.2)
        (fun input => by
          rcases input with ⟨a, b⟩
          by_cases h : a < b
          · simp [first, second, condition, h, max_eq_right (Nat.le_of_lt h)]
          · have hba : b ≤ a := Nat.le_of_not_gt h
            simp [first, second, condition, h, max_eq_left hba])

@[simp]
theorem maxNatural_run (first second : ℕ) :
    maxNatural.run (first, second) = max first second :=
  rfl

/-- The smaller of two canonically encoded natural numbers. -/
noncomputable def minNatural :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding := by
  let first :=
    projectFirst natBitEncoding natBitEncoding
  let second :=
    projectSecond natBitEncoding natBitEncoding
  let condition := lessThan
  exact
    ((selectByBool natBitEncoding).comp
      (condition.fanout (first.fanout second))).transport
        (fun input => min input.1 input.2)
        (fun input => by
          rcases input with ⟨a, b⟩
          by_cases h : a < b
          · simp [first, second, condition, h, min_eq_left (Nat.le_of_lt h)]
          · have hba : b ≤ a := Nat.le_of_not_gt h
            simp [first, second, condition, h, min_eq_right hba])

@[simp]
theorem minNatural_run (first second : ℕ) :
    minNatural.run (first, second) = min first second :=
  rfl

/-- Erase one list position while discarding the optional selected entry. -/
noncomputable def eraseFramedList
    {α : Type}
    (encoding : BitEncoding α) :
    Program (ℕ × List α) (List α)
      (prodBitEncoding natBitEncoding (listBitEncoding encoding))
      (listBitEncoding encoding) :=
  ((projectSecond
      (optionBitEncoding encoding)
      (listBitEncoding encoding)).comp
    (selectEraseFramedList encoding)).transport
      (fun input => input.2.eraseIdx input.1)
      (fun input => by
        rcases input with ⟨index, values⟩
        rfl)

@[simp]
theorem eraseFramedList_run
    {α : Type}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) :
    (eraseFramedList encoding).run (index, values) =
      values.eraseIdx index :=
  rfl

/-- Delete two list positions named in the original list, including when
either position is malformed. The larger position is deleted first. -/
noncomputable def eraseTwoFramedList
    {α : Type}
    (encoding : BitEncoding α) :
    Program ((ℕ × ℕ) × List α) (List α)
      (prodBitEncoding
        (prodBitEncoding natBitEncoding natBitEncoding)
        (listBitEncoding encoding))
      (listBitEncoding encoding) := by
  let pairEncoding :=
    prodBitEncoding natBitEncoding natBitEncoding
  let listEncoding := listBitEncoding encoding
  let getPair :=
    projectFirst pairEncoding listEncoding
  let getList :=
    projectSecond pairEncoding listEncoding
  let high := maxNatural.comp getPair
  let low := minNatural.comp getPair
  let afterHigh :=
    (eraseFramedList encoding).comp
      (high.fanout getList)
  exact
    ((eraseFramedList encoding).comp
      (low.fanout afterHigh)).transport
        (fun input =>
          Undec.Core.Holant.Encoding.IndexRemoval.eraseTwo
            input.2 input.1.1 input.1.2)
        (fun input => by
          rcases input with ⟨⟨first, second⟩, values⟩
          simp [getPair, getList, high, low, afterHigh,
            Undec.Core.Holant.Encoding.IndexRemoval.eraseTwo])

@[simp]
theorem eraseTwoFramedList_run
    {α : Type}
    (encoding : BitEncoding α)
    (first second : ℕ)
    (values : List α) :
    (eraseTwoFramedList encoding).run
        ((first, second), values) =
      Undec.Core.Holant.Encoding.IndexRemoval.eraseTwo
        values first second :=
  rfl

end Undec.Core.Holant.Complexity.Structured
