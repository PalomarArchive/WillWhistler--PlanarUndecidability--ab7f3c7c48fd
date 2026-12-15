module

public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Enumerating positions in a nested framed list

Both indices are generated while consuming existing frames. A binary value
in the input never controls the number of output positions. The output is in
row-major order, including the correct indices after empty rows.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Enumerate the existing entries of each existing row, retaining both
physical positions. The outer host visits rows; the inner host visits the
entries in a row; flattening preserves row-major order. -/
noncomputable def enumerateNestedFramedList
    {Entry : Type} (encoding : BitEncoding Entry) :
    Program (List (List Entry)) (List (ℕ × (ℕ × Entry)))
      (listBitEncoding (listBitEncoding encoding))
      (listBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding encoding))) :=
  let indexedEncoding := prodBitEncoding natBitEncoding encoding
  let outputEncoding := prodBitEncoding natBitEncoding indexedEncoding
  let inner :
      Program (ℕ × List Entry) (List (ℕ × (ℕ × Entry)))
        (prodBitEncoding natBitEncoding (listBitEncoding encoding))
        (listBitEncoding outputEncoding) :=
    (retainedWordRow (Program.identity outputEncoding)).comp
      ((enumerateFramedList encoding).mapSecond natBitEncoding)
  let outerClient :
      Program (Unit × (ℕ × List Entry)) (List (ℕ × (ℕ × Entry)))
        (prodBitEncoding unitBitEncoding
          (prodBitEncoding natBitEncoding (listBitEncoding encoding)))
        (listBitEncoding outputEncoding) :=
    inner.comp
      (projectSecond unitBitEncoding
        (prodBitEncoding natBitEncoding (listBitEncoding encoding)))
  (flattenFramedList outputEncoding).comp
    ((indexedRetainedWordRow outerClient).comp
      (attachUnit (listBitEncoding (listBitEncoding encoding))))

/-- The semantic row-major list of physical positions. -/
def nestedFramedPositions {Entry : Type} (rows : List (List Entry)) :
    List (ℕ × (ℕ × Entry)) :=
  (rows.mapIdx fun rowIndex row =>
    row.mapIdx fun entryIndex entry =>
      (rowIndex, (entryIndex, entry))).flatten

@[simp] theorem enumerateNestedFramedList_run
    {Entry : Type} (encoding : BitEncoding Entry)
    (rows : List (List Entry)) :
    (enumerateNestedFramedList encoding).run rows =
      nestedFramedPositions rows := by
  simp [enumerateNestedFramedList, nestedFramedPositions]
  congr 1
  rw [List.mapIdx_eq_ofFn, List.mapIdx_eq_ofFn]
  apply List.ofFn_inj.mpr
  funext i
  simp [List.mapIdx_eq_ofFn, List.map_ofFn]
  funext j
  rfl

end Undec.Core.Holant.Complexity.Structured
