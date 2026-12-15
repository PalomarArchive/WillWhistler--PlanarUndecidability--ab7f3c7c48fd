module

public import Undec.Core.Holant.Diagram.RawEncoding

/-!
# Encoded-size bounds for raw half-edge tables

This module relates the external bit length of `RawShapeCode` to the
individual scalar and table fields used by diagram and source algorithms.
The bounds apply to malformed inputs as representation facts; no semantic
diagram or parser is imported.

The distinction between binary scalar values and explicitly witnessed table
lengths is intentional.  Numeric field values are bounded here only by their
binary encoded length, while the total number of table entries is bounded
directly by the complete input length.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Every serialised row occupies no more bits than the complete raw-shape
encoding. -/
theorem rowBitSize_le
    (code : RawShapeCode) {row : List ℕ}
    (hrow : row ∈ code.serialise) :
    (listBitEncoding natBitEncoding).size row ≤
      bitEncoding.size code := by
  change
    (listBitEncoding natBitEncoding).size row ≤
      (listBitEncoding
        (listBitEncoding natBitEncoding)).size code.serialise
  exact
    elementSize_le_listBitEncodingSize
      (listBitEncoding natBitEncoding) hrow

/-- Every natural payload in any serialised row has binary length at most
the complete raw-shape encoding. -/
theorem tableEntry_bitSize_le
    (code : RawShapeCode) {row : List ℕ}
    (hrow : row ∈ code.serialise)
    {entry : ℕ} (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤ bitEncoding.size code :=
  (elementSize_le_listBitEncodingSize
      natBitEncoding hentry).trans
    (rowBitSize_le code hrow)

/-- A natural stored in a singleton scalar row has binary length at most the
complete raw-shape encoding. -/
private theorem scalarBitSize_le
    (code : RawShapeCode) (value : ℕ)
    (hrow : [value] ∈ code.serialise) :
    natBitEncoding.size value ≤ bitEncoding.size code :=
  (elementSize_le_listBitEncodingSize
      natBitEncoding (by simp :
        value ∈ [value])).trans
    (rowBitSize_le code hrow)

/-- The declared flag count's binary representation is contained in the
raw-shape bitstring. -/
theorem flagCount_bitSize_le (code : RawShapeCode) :
    natBitEncoding.size code.flagCount ≤
      bitEncoding.size code :=
  scalarBitSize_le code code.flagCount
    (by simp [serialise])

/-- The declared vertex count's binary representation is contained in the
raw-shape bitstring. -/
theorem vertexCount_bitSize_le (code : RawShapeCode) :
    natBitEncoding.size code.vertexCount ≤
      bitEncoding.size code :=
  scalarBitSize_le code code.vertexCount
    (by simp [serialise])

/-- The declared boundary count's binary representation is contained in the
raw-shape bitstring. -/
theorem boundaryCount_bitSize_le (code : RawShapeCode) :
    natBitEncoding.size code.boundaryCount ≤
      bitEncoding.size code :=
  scalarBitSize_le code code.boundaryCount
    (by simp [serialise])

/-- The free-circle count's binary representation is contained in the
raw-shape bitstring. -/
theorem circles_bitSize_le (code : RawShapeCode) :
    natBitEncoding.size code.circles ≤
      bitEncoding.size code :=
  scalarBitSize_le code code.circles
    (by simp [serialise])

/-- The attachment table encoding is a bounded subrepresentation of the
complete raw-shape bitstring. -/
theorem attach_bitSize_le (code : RawShapeCode) :
    (listBitEncoding natBitEncoding).size code.attach ≤
      bitEncoding.size code :=
  rowBitSize_le code (by simp [serialise])

/-- The pairing table encoding is a bounded subrepresentation of the
complete raw-shape bitstring. -/
theorem pairing_bitSize_le (code : RawShapeCode) :
    (listBitEncoding natBitEncoding).size code.pairing ≤
      bitEncoding.size code :=
  rowBitSize_le code (by simp [serialise])

/-- The arity table encoding is a bounded subrepresentation of the complete
raw-shape bitstring. -/
theorem arity_bitSize_le (code : RawShapeCode) :
    (listBitEncoding natBitEncoding).size code.arity ≤
      bitEncoding.size code :=
  rowBitSize_le code (by simp [serialise])

/-- The boundary-flag table encoding is a bounded subrepresentation of the
complete raw-shape bitstring. -/
theorem boundaryFlag_bitSize_le (code : RawShapeCode) :
    (listBitEncoding natBitEncoding).size code.boundaryFlag ≤
      bitEncoding.size code :=
  rowBitSize_le code (by simp [serialise])

/-- The sum of all serialised row lengths is exactly the raw structural item
count. -/
theorem sum_serialise_rowLengths (code : RawShapeCode) :
    (code.serialise.map List.length).sum =
      code.itemCount := by
  simp [serialise, itemCount]
  omega

/-- The total number of scalar and table entries is bounded by the external
bit length, even for malformed raw tables. -/
theorem itemCount_le_bitSize (code : RawShapeCode) :
    code.itemCount ≤ bitEncoding.size code := by
  rw [← sum_serialise_rowLengths]
  change
    (code.serialise.map List.length).sum ≤
      (listBitEncoding
        (listBitEncoding natBitEncoding)).size code.serialise
  exact
    sum_lengths_le_nestedListBitEncodingSize
      natBitEncoding code.serialise

/-- The number of serialised rows, including empty port rows, is bounded by
the complete external bit length. -/
theorem serialise_length_le_bitSize (code : RawShapeCode) :
    code.serialise.length ≤ bitEncoding.size code := by
  change
    code.serialise.length ≤
      (listBitEncoding
        (listBitEncoding natBitEncoding)).size code.serialise
  exact
    length_le_listBitEncodingSize
      (listBitEncoding natBitEncoding) code.serialise

private theorem listEntry_le_sum
    {value : ℕ} {values : List ℕ}
    (hvalue : value ∈ values) :
    value ≤ values.sum := by
  induction values with
  | nil =>
      simp at hvalue
  | cons head tail induction =>
      rcases List.mem_cons.mp hvalue with rfl | htail
      · simp
      · simpa using
          (induction htail).trans
            (Nat.le_add_left tail.sum head)

/-- Every serialised row length is bounded by the structural item count.
This includes arbitrary malformed collections of port rows. -/
theorem rowLength_le_itemCount
    (code : RawShapeCode) {row : List ℕ}
    (hrow : row ∈ code.serialise) :
    row.length ≤ code.itemCount := by
  simp only [serialise, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrow
  rcases hrow with hfixed | hport
  · rcases hfixed with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold itemCount
      simp only [List.length_cons, List.length_nil]
      omega
    · unfold itemCount
      simp only [List.length_cons, List.length_nil]
      omega
    · unfold itemCount
      simp only [List.length_cons, List.length_nil]
      omega
    · unfold itemCount
      simp only [List.length_cons, List.length_nil]
      omega
    · unfold itemCount
      omega
    · unfold itemCount
      omega
    · unfold itemCount
      omega
    · unfold itemCount
      omega
  · have hlength :
      row.length ∈ code.portFlag.map List.length :=
    List.mem_map_of_mem hport
    have hsum :=
      listEntry_le_sum hlength
    unfold itemCount
    omega

/-- A uniform bound on the binary length of every numeric payload gives a
direct bound on the complete nested-list representation. The row count and
the structural item count are kept separate, so this applies to malformed
records as well as parsed shapes. -/
theorem bitEncoding_size_le_of_entryBound
    (code : RawShapeCode) (entryBound : ℕ)
    (hentry :
      ∀ row ∈ code.serialise, ∀ entry ∈ row,
        natBitEncoding.size entry ≤ entryBound) :
    bitEncoding.size code ≤
      2 * (code.serialise.length *
          (2 * (code.itemCount * (entryBound + 1) + 1) + 1) + 1) := by
  change
    (listBitEncoding (listBitEncoding natBitEncoding)).size
        code.serialise ≤ _
  apply listBitEncoding_size_le
    (listBitEncoding natBitEncoding) code.serialise
    (2 * (code.itemCount * (entryBound + 1) + 1))
  intro row hrow
  have hsize :=
    listBitEncoding_size_le natBitEncoding row entryBound
      (hentry row hrow)
  have hlength := rowLength_le_itemCount code hrow
  exact hsize.trans (by gcongr)

/-- On first-stage-valid tables, the declared flag count is witnessed by
the external representation and is therefore at most its bit length. -/
theorem TablesWellSized.flagCount_le_bitSize
    (code : RawShapeCode) (hsize : code.TablesWellSized) :
    code.flagCount ≤ bitEncoding.size code := by
  rw [← hsize.attachLength]
  have hlength :
      code.attach.length ≤ code.itemCount := by
    unfold itemCount
    omega
  exact hlength.trans (itemCount_le_bitSize code)

/-- On first-stage-valid tables, the declared vertex count is witnessed by
the arity table and is at most the complete bit length. -/
theorem TablesWellSized.vertexCount_le_bitSize
    (code : RawShapeCode) (hsize : code.TablesWellSized) :
    code.vertexCount ≤ bitEncoding.size code := by
  rw [← hsize.vertexTables.1]
  have hlength :
      code.arity.length ≤ code.itemCount := by
    unfold itemCount
    omega
  exact hlength.trans (itemCount_le_bitSize code)

/-- On first-stage-valid tables, the declared boundary count is witnessed
by the boundary table and is at most the complete bit length. -/
theorem TablesWellSized.boundaryCount_le_bitSize
    (code : RawShapeCode) (hsize : code.TablesWellSized) :
    code.boundaryCount ≤ bitEncoding.size code := by
  rw [← hsize.boundaryTable.1]
  have hlength :
      code.boundaryFlag.length ≤ code.itemCount := by
    unfold itemCount
    omega
  exact hlength.trans (itemCount_le_bitSize code)

end Undec.Core.Holant.Diagram.RawShapeCode
