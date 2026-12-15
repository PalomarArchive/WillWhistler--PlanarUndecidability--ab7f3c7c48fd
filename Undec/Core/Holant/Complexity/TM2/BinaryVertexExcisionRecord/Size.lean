module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.Representation
public import Undec.Core.Holant.Complexity.SizeRelation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Output size of arbitrary-word vertex excision

The record router must work even when its Boolean payload words are not
canonical natural encodings.  This module bounds the complete output in
terms of the actual input bits, without a parsed-diagram or well-formedness
assumption.  It contains no machine transition or running-time assertion.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord

open Undec.Core.Holant.Encoding.IndexRemoval

namespace RecordWords

/-- An input row is physically present in the encoded record. -/
theorem rowSize_le_recordSize (record : RecordWords)
    {row : List (List Bool)}
    (hrow : row ∈ record.serialise) :
    rowEncoding.size row ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size record := by
  exact elementSize_le_listBitEncodingSize
    rowEncoding hrow

/-- A word in an input row occupies bits of the encoded record. -/
theorem wordLength_le_recordSize (record : RecordWords)
    {row : List (List Bool)} (hrow : row ∈ record.serialise)
    {word : List Bool} (hword : word ∈ row) :
    word.length ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size record := by
  exact (elementSize_le_listBitEncodingSize
    bitstringEncoding hword).trans
      (rowSize_le_recordSize record hrow)

/-- Any represented row has at most as many entries as the record has bits. -/
theorem rowLength_le_recordSize (record : RecordWords)
    {row : List (List Bool)} (hrow : row ∈ record.serialise) :
    row.length ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size record :=
  (length_le_listBitEncodingSize bitstringEncoding row).trans
    (rowSize_le_recordSize record hrow)

/-- The number of outer rows is bounded by the physical record size. -/
theorem serialiseLength_le_recordSize (record : RecordWords) :
    record.serialise.length ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size record := by
  exact length_le_listBitEncodingSize rowEncoding record.serialise

/-- The selected row is empty out of range and otherwise occurs literally
in the input port table. -/
theorem vertexPortRow_length_le_recordSize
    (record : RecordWords) (removedVertex : List Bool) :
    (record.vertexPortRow removedVertex).length ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size record := by
  unfold vertexPortRow
  by_cases hindex : littleEndianValue removedVertex < record.portFlag.length
  · rw [List.getD_eq_getElem (l := record.portFlag) (d := []) hindex]
    apply rowLength_le_recordSize record
    simp [TM2BinaryShapeRecord.RecordWords.serialise,
      List.getElem_mem hindex]
  · rw [List.getD_eq_default record.portFlag []
      (Nat.le_of_not_gt hindex)]
    simp

/-- Every word in the selected row occurs in the input encoding. -/
theorem vertexPortRow_wordLength_le_recordSize
    (record : RecordWords) (removedVertex : List Bool)
    {word : List Bool}
    (hword : word ∈ record.vertexPortRow removedVertex) :
    word.length ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size record := by
  unfold vertexPortRow at hword
  by_cases hindex : littleEndianValue removedVertex < record.portFlag.length
  · rw [List.getD_eq_getElem (l := record.portFlag) (d := []) hindex] at hword
    exact wordLength_le_recordSize record
      (by simp [TM2BinaryShapeRecord.RecordWords.serialise,
        List.getElem_mem hindex]) hword
  · rw [List.getD_eq_default record.portFlag []
      (Nat.le_of_not_gt hindex)] at hword
    simp at hword

/-- Canonicalizing an arbitrary little-endian word cannot enlarge it. -/
theorem canonicalValue_length_le (word : List Bool) :
    (natBitEncoding.encode (littleEndianValue word)).length ≤
      word.length := by
  simpa only [canonicalLittleEndian_eq_encode] using
    canonicalLittleEndian_length_le word

/-- Adding an index bounded by the whole input record to one represented
natural number needs at most one more binary digit. -/
private theorem encodedSum_length_le
    {left right bound : ℕ}
    (hleft : natBitEncoding.size left ≤ bound)
    (hright : right ≤ bound) :
    natBitEncoding.size (left + right) ≤ bound + 1 := by
  simp only [natBitEncoding_size_eq_natSize] at hleft ⊢
  apply Nat.size_le.mpr
  have hleftPower : left < 2 ^ bound := Nat.size_le.mp hleft
  have hrightPower : right < 2 ^ bound :=
    hright.trans_lt bound.lt_two_pow_self
  calc
    left + right < 2 ^ bound + 2 ^ bound :=
      Nat.add_lt_add hleftPower hrightPower
    _ = 2 ^ (bound + 1) := by
      rw [pow_succ]
      omega

/-- The redirected attachment tag needs at most two more binary digits
than the complete input record. -/
private theorem encodedBoundaryTag_length_le
    {left right bound : ℕ}
    (hleft : natBitEncoding.size left ≤ bound)
    (hright : right ≤ bound) :
    natBitEncoding.size (2 * (left + right) + 1) ≤
      bound + 2 := by
  simp only [natBitEncoding_size_eq_natSize] at hleft ⊢
  apply Nat.size_le.mpr
  have hleftPower : left < 2 ^ bound := Nat.size_le.mp hleft
  have hrightPower : right < 2 ^ bound :=
    hright.trans_lt bound.lt_two_pow_self
  have hsum : left + right < 2 ^ (bound + 1) := by
    calc
      left + right < 2 ^ bound + 2 ^ bound :=
        Nat.add_lt_add hleftPower hrightPower
      _ = 2 ^ (bound + 1) := by
        rw [pow_succ]
        omega
  calc
    2 * (left + right) + 1 < 2 * 2 ^ (bound + 1) := by omega
    _ = 2 ^ (bound + 2) := by
      rw [show bound + 2 = (bound + 1) + 1 by omega, pow_succ]
      omega

theorem boundaryCount_length_le_recordSize
    (record : RecordWords) :
    record.boundaryCount.length ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size record := by
  exact wordLength_le_recordSize record
    (row := [record.boundaryCount])
    (word := record.boundaryCount)
    (by simp [TM2BinaryShapeRecord.RecordWords.serialise])
    (by simp)

/-- A transformed attachment has at most two more bits than the entire
source record, including arbitrary noncanonical source payloads. -/
theorem exciseAttachment_length_le
    (record : RecordWords) (removedVertex : List Bool)
    (flag : ℕ) {entry : List Bool}
    (hentry : entry ∈ record.attach) :
    (record.exciseAttachment removedVertex flag entry).length ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size record + 2 := by
  let recordSize :=
    TM2BinaryShapeRecord.RecordWords.bitEncoding.size record
  have hold : entry.length ≤ recordSize :=
    wordLength_le_recordSize record
      (by simp [TM2BinaryShapeRecord.RecordWords.serialise])
      hentry
  by_cases heven : littleEndianValue entry % 2 = 0
  · rw [exciseAttachment, ite_eq_left heven]
    by_cases hremoved : littleEndianValue entry / 2 =
        littleEndianValue removedVertex
    · rw [ite_eq_left hremoved]
      have hboundary :
          natBitEncoding.size
              (littleEndianValue record.boundaryCount) ≤
            recordSize := by
        exact (canonicalValue_length_le record.boundaryCount).trans
          (boundaryCount_length_le_recordSize record)
      have hindex :
          (record.vertexPortRow removedVertex).idxOf
              (natBitEncoding.encode flag) ≤ recordSize :=
        (List.idxOf_le_length).trans
          (vertexPortRow_length_le_recordSize record removedVertex)
      exact encodedBoundaryTag_length_le hboundary hindex
    · rw [ite_eq_right hremoved]
      have hvalue :
          2 * compressOne
              (littleEndianValue removedVertex)
              (littleEndianValue entry / 2) ≤
            littleEndianValue entry := by
        have hcompressed :=
          compressOne_le
            (littleEndianValue removedVertex)
            (littleEndianValue entry / 2)
        have hdivision := Nat.mod_add_div (littleEndianValue entry) 2
        omega
      exact ((natBitEncoding_size_mono hvalue).trans
        (canonicalValue_length_le entry)).trans (by omega)
  · rw [exciseAttachment, ite_eq_right heven]
    omega

/-- No output payload word is longer than the whole input record plus two
bits.  This includes retained odd attachment words that are not canonical. -/
theorem exciseVertex_wordLength_le
    (record : RecordWords) (removedVertex : List Bool)
    {row : List (List Bool)}
    (hrow : row ∈ (exciseVertex (record, removedVertex)).serialise)
    {entry : List Bool} (hentry : entry ∈ row) :
    entry.length ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size record + 2 := by
  let recordSize :=
    TM2BinaryShapeRecord.RecordWords.bitEncoding.size record
  simp only [TM2BinaryShapeRecord.RecordWords.serialise,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with hfixed | hport
  · rcases hfixed with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact (wordLength_le_recordSize record
        (row := [record.flagCount]) (word := record.flagCount)
        (by simp [TM2BinaryShapeRecord.RecordWords.serialise])
        (by simp)).trans (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      have hvalue :
          natBitEncoding.size
              (littleEndianValue record.vertexCount - 1) ≤
            record.vertexCount.length :=
        (natBitEncoding_size_mono (Nat.sub_le _ _)).trans
          (canonicalValue_length_le record.vertexCount)
      have hold := wordLength_le_recordSize record
        (row := [record.vertexCount]) (word := record.vertexCount)
        (by simp [TM2BinaryShapeRecord.RecordWords.serialise])
        (by simp)
      exact hvalue.trans (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      have hleft :
          natBitEncoding.size
              (littleEndianValue record.boundaryCount) ≤
            recordSize :=
        (canonicalValue_length_le record.boundaryCount).trans
          (boundaryCount_length_le_recordSize record)
      have hright :=
        vertexPortRow_length_le_recordSize record removedVertex
      exact (encodedSum_length_le hleft hright).trans (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact (wordLength_le_recordSize record
        (row := [record.circles]) (word := record.circles)
        (by simp [TM2BinaryShapeRecord.RecordWords.serialise])
        (by simp)).trans (by omega)
    · obtain ⟨position, hposition, hget⟩ :=
        List.getElem_of_mem hentry
      have holdPosition : position < record.attach.length := by
        simpa only [exciseVertex, List.length_mapIdx] using hposition
      simp only [exciseVertex, List.getElem_mapIdx] at hget
      rw [← hget]
      exact exciseAttachment_length_le record removedVertex position
        (List.getElem_mem holdPosition)
    · exact (wordLength_le_recordSize record
        (row := record.pairing)
        (by simp [TM2BinaryShapeRecord.RecordWords.serialise])
        hentry).trans (by omega)
    · have hold : entry ∈ record.arity :=
        List.eraseIdx_subset hentry
      exact (wordLength_le_recordSize record
        (row := record.arity)
        (by simp [TM2BinaryShapeRecord.RecordWords.serialise])
        hold).trans (by omega)
    · change entry ∈
        record.boundaryFlag ++
          record.vertexPortRow removedVertex at hentry
      rw [List.mem_append] at hentry
      rcases hentry with hold | hselected
      · exact (wordLength_le_recordSize record
          (row := record.boundaryFlag)
          (by simp [TM2BinaryShapeRecord.RecordWords.serialise])
          hold).trans (by omega)
      · exact (vertexPortRow_wordLength_le_recordSize
          record removedVertex hselected).trans (by omega)
  · have holdRow : row ∈ record.portFlag :=
      List.eraseIdx_subset hport
    exact (wordLength_le_recordSize record
      (by simp [TM2BinaryShapeRecord.RecordWords.serialise,
        holdRow]) hentry).trans (by omega)

/-- Total excision cannot create more outer rows than the old record. -/
theorem exciseVertex_serialiseLength_le
    (record : RecordWords) (removedVertex : List Bool) :
    (exciseVertex (record, removedVertex)).serialise.length ≤
      record.serialise.length := by
  simp only [TM2BinaryShapeRecord.RecordWords.serialise,
    List.length_append, List.length_cons, List.length_nil]
  exact Nat.add_le_add_left
    (Undec.Core.Holant.Encoding.IndexRemoval.length_eraseOne_le
      record.portFlag (littleEndianValue removedVertex)) 8

/-- Every output row has at most twice as many elements as the complete
input record has bits. -/
theorem exciseVertex_rowLength_le
    (record : RecordWords) (removedVertex : List Bool)
    {row : List (List Bool)}
    (hrow : row ∈ (exciseVertex (record, removedVertex)).serialise) :
    row.length ≤
      2 * TM2BinaryShapeRecord.RecordWords.bitEncoding.size record := by
  let recordSize :=
    TM2BinaryShapeRecord.RecordWords.bitEncoding.size record
  have hpositive : 1 ≤ recordSize := by
    have h := serialiseLength_le_recordSize record
    simp only [TM2BinaryShapeRecord.RecordWords.serialise,
      List.length_append, List.length_cons, List.length_nil] at h
    omega
  simp only [TM2BinaryShapeRecord.RecordWords.serialise,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with hfixed | hport
  · rcases hfixed with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
    · simpa only [exciseVertex, List.length_mapIdx] using
        (rowLength_le_recordSize record
          (row := record.attach)
          (by simp [TM2BinaryShapeRecord.RecordWords.serialise])).trans
            (by omega : recordSize ≤ 2 * recordSize)
    · exact (rowLength_le_recordSize record
        (row := record.pairing)
        (by simp [TM2BinaryShapeRecord.RecordWords.serialise])).trans
          (by omega)
    · exact (Undec.Core.Holant.Encoding.IndexRemoval.length_eraseOne_le
        record.arity (littleEndianValue removedVertex)).trans
          ((rowLength_le_recordSize record
            (row := record.arity)
            (by simp [TM2BinaryShapeRecord.RecordWords.serialise])).trans
              (by omega))
    · change
        (record.boundaryFlag ++
          record.vertexPortRow removedVertex).length ≤
        2 * recordSize
      rw [List.length_append]
      have hfirst := rowLength_le_recordSize record
        (row := record.boundaryFlag)
        (by simp [TM2BinaryShapeRecord.RecordWords.serialise])
      have hsecond :=
        vertexPortRow_length_le_recordSize record removedVertex
      omega
  · have holdRow : row ∈ record.portFlag :=
      List.eraseIdx_subset hport
    exact (rowLength_le_recordSize record
      (by simp [TM2BinaryShapeRecord.RecordWords.serialise,
        holdRow])).trans (by omega)

/-- The entire arbitrary-word output has cubic encoded size.  The bound is
uniform over malformed tables, noncanonical number words, and out-of-range
vertex requests. -/
theorem exciseVertex_size_le_recordSize
    (record : RecordWords) (removedVertex : List Bool) :
    TM2BinaryShapeRecord.RecordWords.bitEncoding.size
        (exciseVertex (record, removedVertex)) ≤
      8 *
        (TM2BinaryShapeRecord.RecordWords.bitEncoding.size record + 1) ^ 3 := by
  let recordSize :=
    TM2BinaryShapeRecord.RecordWords.bitEncoding.size record
  let output := exciseVertex (record, removedVertex)
  let rowBound := 2 * (2 * recordSize * (recordSize + 3) + 1)
  have hrow (row : List (List Bool))
      (hrow : row ∈ output.serialise) :
      rowEncoding.size row ≤ rowBound := by
    have hwords :
        ∀ word ∈ row,
          bitstringEncoding.size word ≤ recordSize + 2 := by
      intro word hword
      exact exciseVertex_wordLength_le record removedVertex
        hrow hword
    have hlength :=
      exciseVertex_rowLength_le record removedVertex hrow
    have hraw :=
      listBitEncoding_size_le bitstringEncoding row
        (recordSize + 2) hwords
    have hraw' :
        rowEncoding.size row ≤
          2 * (row.length * (recordSize + 3) + 1) := by
      simpa only [rowEncoding, Nat.add_assoc,
        show 2 + 1 = 3 by decide] using hraw
    have hmul :
        row.length * (recordSize + 3) ≤
          (2 * recordSize) * (recordSize + 3) :=
      Nat.mul_le_mul_right (recordSize + 3) hlength
    dsimp only [rowBound]
    omega
  have houter :=
    listBitEncoding_size_le rowEncoding output.serialise
      rowBound hrow
  have houterLength : output.serialise.length ≤ recordSize :=
    (exciseVertex_serialiseLength_le record removedVertex).trans
      (serialiseLength_le_recordSize record)
  have hmul :
      output.serialise.length * (rowBound + 1) ≤
        recordSize * (rowBound + 1) :=
    Nat.mul_le_mul_right (rowBound + 1) houterLength
  change
    (listBitEncoding rowEncoding).size output.serialise ≤
      8 * (recordSize + 1) ^ 3
  have hsimple :
      (listBitEncoding rowEncoding).size output.serialise ≤
        2 * (recordSize * (rowBound + 1) + 1) := by
    omega
  dsimp [rowBound] at hsimple ⊢
  nlinarith

/-- The exact public product encoding also gives a cubic bound. -/
theorem exciseVertex_size_le
    (input : InputWords) :
    TM2BinaryShapeRecord.RecordWords.bitEncoding.size
        (RecordWords.exciseVertex input) ≤
      8 * (inputEncoding.size input + 1) ^ 3 := by
  rcases input with ⟨record, removedVertex⟩
  have hrecord :=
    exciseVertex_size_le_recordSize record removedVertex
  have hinput :
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size record ≤
        inputEncoding.size (record, removedVertex) := by
    simpa [RecordWords.componentWord, BitEncoding.size] using
      RecordWords.componentWord_length_le_inputSize record removedVertex
  exact hrecord.trans
    (Nat.mul_le_mul_left 8
      (Nat.pow_le_pow_left
        (Nat.add_le_add_right hinput 1) 3))

/-- Arbitrary-word vertex excision has polynomial encoded-output growth.
This is a representation-size certificate, independent of the finite TM2
running-time obligation. -/
theorem exciseVertex_polynomialOutputSize :
    PolynomialOutputSize inputEncoding
      TM2BinaryShapeRecord.RecordWords.bitEncoding
      RecordWords.exciseVertex := by
  refine ⟨8, 3, ?_⟩
  exact exciseVertex_size_le

end RecordWords

end Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord
