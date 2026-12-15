module

public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Diagram.RawDisjoint
public import Undec.Core.Holant.Diagram.RawSize
public import Undec.Core.Holant.Encoding.Product
public import Mathlib.Tactic.Linarith

/-!
# Encoded-size growth of raw diagram disjoint union

This module proves a direct cubic representation bound for canonical raw
disjoint union on arbitrary, possibly malformed, table records.  Structural
table lengths are additive.  Every shifted second-component payload is an
old payload plus one first-component offset, so its binary length is bounded
directly from the two input encodings.

This is a representation theorem only.  Literal dependent correctness,
parser preservation, proof-level effectivity, semantic denotation, and
bit-machine running time have separate audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Exact external bit encoding for a pair of raw diagrams. -/
def disjointUnionInputBitEncoding :
    BitEncoding DisjointUnionInput :=
  prodBitEncoding bitEncoding bitEncoding

private theorem natBitEncoding_size_two_mul_le
    (value : ℕ) :
    natBitEncoding.size (2 * value) ≤
      2 * natBitEncoding.size value + 1 := by
  simpa [two_mul] using
    natBitEncoding_size_add_le value value

/-- Shifting an attachment payload gains at most twice the supplied offset
bound plus two carry bits. -/
theorem shiftAttachment_bitSize_le
    (vertexOffset boundaryOffset entry
      entryBound offsetBound : ℕ)
    (hentry :
      natBitEncoding.size entry ≤ entryBound)
    (hvertex :
      natBitEncoding.size vertexOffset ≤ offsetBound)
    (hboundary :
      natBitEncoding.size boundaryOffset ≤ offsetBound) :
    natBitEncoding.size
        (shiftAttachment
          vertexOffset boundaryOffset entry) ≤
      entryBound + 2 * offsetBound + 2 := by
  unfold shiftAttachment
  split
  · have htwice :=
      natBitEncoding_size_two_mul_le vertexOffset
    have hsum :=
      natBitEncoding_size_add_le
        entry (2 * vertexOffset)
    omega
  · have htwice :=
      natBitEncoding_size_two_mul_le boundaryOffset
    have hsum :=
      natBitEncoding_size_add_le
        entry (2 * boundaryOffset)
    omega

/-- Raw disjoint union has no more structural items than the sum of its
inputs. -/
theorem disjointUnion_itemCount_le
    (first second : RawShapeCode) :
    (first.disjointUnion second).itemCount ≤
      first.itemCount + second.itemCount := by
  have hexact :=
    disjointUnion_itemCount first second
  omega

/-- The output serialisation has no more rows than the two input
serialisations together. -/
theorem disjointUnion_serialise_length_le
    (first second : RawShapeCode) :
    (first.disjointUnion second).serialise.length ≤
      first.serialise.length +
        second.serialise.length := by
  simp [serialise_length, disjointUnion]
  omega

/-- Every attachment payload in raw disjoint union has binary length bounded
by a fixed affine expression in the two complete input lengths. -/
theorem disjointUnion_attach_entry_bitSize_le
    (first second : RawShapeCode)
    {entry : ℕ}
    (hentry :
      entry ∈
        (first.disjointUnion second).attach) :
    natBitEncoding.size entry ≤
      3 *
          (bitEncoding.size first +
            bitEncoding.size second) +
        2 := by
  simp only [disjointUnion, List.mem_append,
    List.mem_map] at hentry
  rcases hentry with hfirst |
      ⟨oldEntry, holdEntry, rfl⟩
  · have hold :=
      tableEntry_bitSize_le first
        (by simp [serialise]) hfirst
    omega
  · have hold :=
      tableEntry_bitSize_le second
        (by simp [serialise]) holdEntry
    have hshift :=
      shiftAttachment_bitSize_le
        first.vertexCount first.boundaryCount
        oldEntry (bitEncoding.size second)
        (bitEncoding.size first) hold
        (vertexCount_bitSize_le first)
        (boundaryCount_bitSize_le first)
    omega

/-- Every pairing payload in raw disjoint union has binary length bounded by
the same uniform expression. -/
theorem disjointUnion_pairing_entry_bitSize_le
    (first second : RawShapeCode)
    {entry : ℕ}
    (hentry :
      entry ∈
        (first.disjointUnion second).pairing) :
    natBitEncoding.size entry ≤
      3 *
          (bitEncoding.size first +
            bitEncoding.size second) +
        2 := by
  simp only [disjointUnion, List.mem_append,
    List.mem_map] at hentry
  rcases hentry with hfirst |
      ⟨oldEntry, holdEntry, rfl⟩
  · have hold :=
      tableEntry_bitSize_le first
        (by simp [serialise]) hfirst
    omega
  · have hold :=
      tableEntry_bitSize_le second
        (by simp [serialise]) holdEntry
    have hsum :=
      natBitEncoding_size_add_le
        oldEntry first.flagCount
    have hflag := flagCount_bitSize_le first
    omega

/-- Every arity payload in raw disjoint union has binary length bounded by
the same uniform expression. -/
theorem disjointUnion_arity_entry_bitSize_le
    (first second : RawShapeCode)
    {entry : ℕ}
    (hentry :
      entry ∈
        (first.disjointUnion second).arity) :
    natBitEncoding.size entry ≤
      3 *
          (bitEncoding.size first +
            bitEncoding.size second) +
        2 := by
  simp only [disjointUnion, List.mem_append] at hentry
  rcases hentry with hfirst | hsecond
  · have hold :=
      tableEntry_bitSize_le first
        (by simp [serialise]) hfirst
    omega
  · have hold :=
      tableEntry_bitSize_le second
        (by simp [serialise]) hsecond
    omega

/-- Every port-flag payload in raw disjoint union has binary length bounded
by the same uniform expression. -/
theorem disjointUnion_portFlag_entry_bitSize_le
    (first second : RawShapeCode)
    {row : List ℕ}
    (hrow :
      row ∈
        (first.disjointUnion second).portFlag)
    {entry : ℕ} (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤
      3 *
          (bitEncoding.size first +
            bitEncoding.size second) +
        2 := by
  simp only [disjointUnion, List.mem_append,
    List.mem_map] at hrow
  rcases hrow with hfirst |
      ⟨oldRow, holdRow, rfl⟩
  · have hold :=
      tableEntry_bitSize_le first
        (by simp [serialise, hfirst]) hentry
    omega
  · rw [List.mem_map] at hentry
    rcases hentry with
      ⟨oldEntry, holdEntry, rfl⟩
    have hold :=
      tableEntry_bitSize_le second
        (by simp [serialise, holdRow]) holdEntry
    have hsum :=
      natBitEncoding_size_add_le
        oldEntry first.flagCount
    have hflag := flagCount_bitSize_le first
    omega

/-- Every boundary-flag payload in raw disjoint union has binary length
bounded by the same uniform expression. -/
theorem disjointUnion_boundaryFlag_entry_bitSize_le
    (first second : RawShapeCode)
    {entry : ℕ}
    (hentry :
      entry ∈
        (first.disjointUnion second).boundaryFlag) :
    natBitEncoding.size entry ≤
      3 *
          (bitEncoding.size first +
            bitEncoding.size second) +
        2 := by
  simp only [disjointUnion, List.mem_append,
    List.mem_map] at hentry
  rcases hentry with hfirst |
      ⟨oldEntry, holdEntry, rfl⟩
  · have hold :=
      tableEntry_bitSize_le first
        (by simp [serialise]) hfirst
    omega
  · have hold :=
      tableEntry_bitSize_le second
        (by simp [serialise]) holdEntry
    have hsum :=
      natBitEncoding_size_add_le
        oldEntry first.flagCount
    have hflag := flagCount_bitSize_le first
    omega

/-- Every natural payload in the complete raw disjoint-union serialisation
has one uniform binary-length bound. -/
theorem disjointUnion_tableEntry_bitSize_le
    (first second : RawShapeCode)
    {row : List ℕ}
    (hrow :
      row ∈
        (first.disjointUnion second).serialise)
    {entry : ℕ} (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤
      3 *
          (bitEncoding.size first +
            bitEncoding.size second) +
        2 := by
  simp only [serialise, List.mem_append,
    List.mem_cons, List.not_mem_nil,
    or_false] at hrow
  rcases hrow with hfixed | hport
  · rcases hfixed with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at hentry
      subst entry
      rw [disjointUnion_flagCount]
      have hsum :=
        natBitEncoding_size_add_le
          first.flagCount second.flagCount
      have hfirst := flagCount_bitSize_le first
      have hsecond := flagCount_bitSize_le second
      omega
    · simp only [List.mem_singleton] at hentry
      subst entry
      rw [disjointUnion_vertexCount]
      have hsum :=
        natBitEncoding_size_add_le
          first.vertexCount second.vertexCount
      have hfirst := vertexCount_bitSize_le first
      have hsecond := vertexCount_bitSize_le second
      omega
    · simp only [List.mem_singleton] at hentry
      subst entry
      rw [disjointUnion_boundaryCount]
      have hsum :=
        natBitEncoding_size_add_le
          first.boundaryCount second.boundaryCount
      have hfirst := boundaryCount_bitSize_le first
      have hsecond := boundaryCount_bitSize_le second
      omega
    · simp only [List.mem_singleton] at hentry
      subst entry
      rw [disjointUnion_circles]
      have hsum :=
        natBitEncoding_size_add_le
          first.circles second.circles
      have hfirst := circles_bitSize_le first
      have hsecond := circles_bitSize_le second
      omega
    · exact
        disjointUnion_attach_entry_bitSize_le
          first second hentry
    · exact
        disjointUnion_pairing_entry_bitSize_le
          first second hentry
    · exact
        disjointUnion_arity_entry_bitSize_le
          first second hentry
    · exact
        disjointUnion_boundaryFlag_entry_bitSize_le
          first second hentry
  · exact
      disjointUnion_portFlag_entry_bitSize_le
        first second hport hentry

/-- Direct aggregate cubic representation bound for raw disjoint union. -/
theorem disjointUnion_bitSize_le
    (first second : RawShapeCode) :
    let inputSize :=
      bitEncoding.size first +
        bitEncoding.size second
    bitEncoding.size
        (first.disjointUnion second) ≤
      2 *
        (inputSize *
          (2 *
              (inputSize *
                  (3 * inputSize + 3) +
                1) +
            1) +
        1) := by
  dsimp only
  let inputSize :=
    bitEncoding.size first +
      bitEncoding.size second
  let output := first.disjointUnion second
  let rowBound :=
    2 *
      (inputSize *
          (3 * inputSize + 3) +
        1)
  have hrowLength :
      ∀ row ∈ output.serialise,
        row.length ≤ inputSize := by
    intro row hrow
    exact
      (rowLength_le_itemCount output hrow).trans
        ((disjointUnion_itemCount_le
          first second).trans
            (Nat.add_le_add
              (itemCount_le_bitSize first)
              (itemCount_le_bitSize second)))
  have hrowSize :
      ∀ row ∈ output.serialise,
        (listBitEncoding natBitEncoding).size row ≤
          rowBound := by
    intro row hrow
    have hlist :=
      listBitEncoding_size_le natBitEncoding row
        (3 * inputSize + 2)
        (by
          intro entry hentry
          exact
            disjointUnion_tableEntry_bitSize_le
              first second hrow hentry)
    calc
      (listBitEncoding natBitEncoding).size row ≤
          2 *
            (row.length *
                (3 * inputSize + 2 + 1) +
              1) :=
        hlist
      _ ≤ rowBound := by
        dsimp [rowBound]
        exact
          Nat.mul_le_mul_left 2
            (Nat.add_le_add_right
              (by
                simpa [Nat.add_assoc] using
                  Nat.mul_le_mul_right
                    (3 * inputSize + 3)
                    (hrowLength row hrow))
              1)
  have hrowCount :
      output.serialise.length ≤ inputSize := by
    exact
      (disjointUnion_serialise_length_le
        first second).trans
          (Nat.add_le_add
            (serialise_length_le_bitSize first)
            (serialise_length_le_bitSize second))
  change
    (listBitEncoding
      (listBitEncoding natBitEncoding)).size
        output.serialise ≤ _
  have houter :=
    listBitEncoding_size_le
      (listBitEncoding natBitEncoding)
      output.serialise rowBound hrowSize
  calc
    (listBitEncoding
      (listBitEncoding natBitEncoding)).size
        output.serialise ≤
      2 *
        (output.serialise.length *
            (rowBound + 1) +
          1) :=
      houter
    _ ≤
      2 *
        (inputSize *
          (2 *
              (inputSize *
                  (3 * inputSize + 3) +
                1) +
            1) +
        1) := by
      dsimp [rowBound]
      exact
        Nat.mul_le_mul_left 2
          (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ hrowCount) 1)

/-- The sum of the two raw-diagram lengths is a subrepresentation of the
exact external disjoint-union input. -/
theorem combined_bitSize_le_disjointUnionInput
    (input : DisjointUnionInput) :
    bitEncoding.size input.1 +
        bitEncoding.size input.2 ≤
      disjointUnionInputBitEncoding.size input := by
  simp [disjointUnionInputBitEncoding]
  omega

/-- Canonical raw disjoint union has cubic output size under its exact input
and output encodings. -/
theorem disjointUnion_polynomialOutputSize :
    Complexity.PolynomialOutputSize
      disjointUnionInputBitEncoding bitEncoding
      disjointUnionFromInput := by
  refine ⟨16, 3, ?_⟩
  rintro ⟨first, second⟩
  let combinedSize :=
    bitEncoding.size first +
      bitEncoding.size second
  let inputSize :=
    disjointUnionInputBitEncoding.size
      (first, second)
  have hexplicit :=
    disjointUnion_bitSize_le first second
  have hcubic :
      2 *
          (combinedSize *
            (2 *
                (combinedSize *
                    (3 * combinedSize + 3) +
                  1) +
              1) +
          1) ≤
        16 * (combinedSize + 1) ^ 3 := by
    norm_num [pow_succ]
    nlinarith
  have hinput :
      combinedSize + 1 ≤
        inputSize + 1 :=
    Nat.add_le_add_right
      (combined_bitSize_le_disjointUnionInput
        (first, second)) 1
  calc
    bitEncoding.size
        (disjointUnionFromInput
          (first, second)) ≤
      2 *
        (combinedSize *
          (2 *
              (combinedSize *
                  (3 * combinedSize + 3) +
                1) +
            1) +
        1) :=
      hexplicit
    _ ≤ 16 * (combinedSize + 1) ^ 3 :=
      hcubic
    _ ≤ 16 * (inputSize + 1) ^ 3 :=
      Nat.mul_le_mul_left 16
        (Nat.pow_le_pow_left hinput 3)

end Undec.Core.Holant.Diagram.RawShapeCode
