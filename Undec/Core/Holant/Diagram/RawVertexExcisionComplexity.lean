module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.Representation
public import Undec.Core.Holant.Diagram.RawShapeRecordComplexity
public import Undec.Core.Holant.Diagram.RawVertexExcisionSize

/-!
# Standard-bit representation bridge for raw vertex excision

This operation-local module identifies the arbitrary-word vertex-excision
specification with `RawShapeCode.exciseVertexFromInput` on canonical natural
records. It exposes exact public input bits, selected-row lookup, indexed
attachment transformation, complete record equality, and output bits.

The finite router and its standard polynomial-time endpoint are lower and
later audit layers; this file introduces no transition system or runtime
claim.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Encoding.IndexRemoval

/-- Representation-identical word input consumed by the vertex-excision
record router. -/
def vertexExcisionRecordWords
    (input : ExciseVertexInput) :
    Complexity.TM2BinaryVertexExcisionRecord.InputWords :=
  (recordWords input.1,
    natBitEncoding.encode input.2)

/-- Reinterpreting a canonical raw-shape input and requested vertex as
word-level data changes no bit of the public product encoding. -/
theorem vertexExcisionRecordWords_input_encode
    (input : ExciseVertexInput) :
    Complexity.TM2BinaryVertexExcisionRecord.inputEncoding.encode
        (vertexExcisionRecordWords input) =
      exciseVertexInputBitEncoding.encode input := by
  rcases input with ⟨code, removedVertex⟩
  simp only [vertexExcisionRecordWords,
    Complexity.TM2BinaryVertexExcisionRecord.inputEncoding,
    exciseVertexInputBitEncoding,
    prodBitEncoding_encode,
    bitstringEncoding_encode]
  rw [recordWords_encode]

/-- Pointwise canonical row encoding preserves the first-position search
used by raw attachment redirection. -/
theorem encodeRecordRow_idxOf
    (row : List ℕ) (value : ℕ) :
    (encodeRecordRow row).idxOf
        (natBitEncoding.encode value) =
      row.idxOf value := by
  induction row with
  | nil =>
      rfl
  | cons entry row induction =>
      by_cases heq : entry = value
      · subst entry
        simp [encodeRecordRow]
      · have hencode :
            natBitEncoding.encode entry ≠
              natBitEncoding.encode value := by
          intro equality
          exact heq
            (natBitEncoding.encode_injective equality)
        change
          (natBitEncoding.encode entry ::
              encodeRecordRow row).idxOf
                (natBitEncoding.encode value) =
            (entry :: row).idxOf value
        rw [List.idxOf_cons_ne _ hencode,
          List.idxOf_cons_ne _ heq, induction]

/-- Defaulting selected-row lookup commutes exactly with pointwise natural
word encoding, including the out-of-range empty-row branch. -/
theorem recordWords_vertexPortRow
    (code : RawShapeCode) (removedVertex : ℕ) :
    Complexity.TM2BinaryVertexExcisionRecord.RecordWords.vertexPortRow
        (recordWords code)
        (natBitEncoding.encode removedVertex) =
      encodeRecordRow
        (code.vertexPortRow removedVertex) := by
  unfold
    Complexity.TM2BinaryVertexExcisionRecord.RecordWords.vertexPortRow
    vertexPortRow
  simp only [recordWords, littleEndianValue_encodeNat]
  simpa only [encodeRecordRow, List.map_nil] using
    (List.getD_map
      (l := code.portFlag)
      (d := [])
      (n := removedVertex)
      encodeRecordRow)

/-- The arbitrary-word attachment transformation agrees literally with
canonical raw attachment excision on canonical natural words. -/
theorem recordWords_exciseAttachment
    (code : RawShapeCode)
    (removedVertex flag entry : ℕ) :
    Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseAttachment
        (recordWords code)
        (natBitEncoding.encode removedVertex)
        flag
        (natBitEncoding.encode entry) =
      natBitEncoding.encode
        (code.exciseAttachment
          removedVertex flag entry) := by
  unfold
    Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseAttachment
  simp only [littleEndianValue_encodeNat]
  have hboundary :
      littleEndianValue
          (recordWords code).boundaryCount =
        code.boundaryCount := by
    change
      littleEndianValue
          (natBitEncoding.encode code.boundaryCount) =
        code.boundaryCount
    exact littleEndianValue_encodeNat code.boundaryCount
  rw [hboundary, recordWords_vertexPortRow,
    encodeRecordRow_idxOf]
  unfold RawShapeCode.exciseAttachment
  by_cases heven : entry % 2 = 0
  · rw [ite_eq_left heven, ite_eq_left heven]
    by_cases hremoved :
        entry / 2 = removedVertex
    · rw [ite_eq_left hremoved, ite_eq_left hremoved]
    · rw [ite_eq_right hremoved, ite_eq_right hremoved]
  · rw [ite_eq_right heven, ite_eq_right heven]

/-- Pointwise encoding commutes with the complete indexed attachment map. -/
theorem recordWords_exciseAttachmentRow
    (code : RawShapeCode) (removedVertex : ℕ) :
    encodeRecordRow
        (code.attach.mapIdx
          (code.exciseAttachment removedVertex)) =
      (recordWords code).attach.mapIdx
        (Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseAttachment
          (recordWords code)
          (natBitEncoding.encode removedVertex)) := by
  apply List.ext_getElem
  · simp [encodeRecordRow, recordWords]
  · intro position hleft hright
    have hposition : position < code.attach.length := by
      simpa [encodeRecordRow] using hleft
    simp only [encodeRecordRow,
      List.getElem_map, List.getElem_mapIdx]
    exact
      (by
        simpa [recordWords, encodeRecordRow] using
          (recordWords_exciseAttachment
            code removedVertex position
              (code.attach[position]'hposition)).symm)

/-- Pointwise row encoding commutes with total one-position deletion. -/
theorem encodeRecordRow_eraseOne
    (row : List ℕ) (removedVertex : ℕ) :
    encodeRecordRow (eraseOne row removedVertex) =
      eraseOne (encodeRecordRow row) removedVertex := by
  exact
    (eraseOne_map natBitEncoding.encode
      row removedVertex).symm

/-- Pointwise table encoding commutes with total one-row deletion. -/
theorem encodeRecordTable_eraseOne
    (table : List (List ℕ)) (removedVertex : ℕ) :
    (eraseOne table removedVertex).map
        encodeRecordRow =
      eraseOne (table.map encodeRecordRow)
        removedVertex := by
  exact
    (eraseOne_map encodeRecordRow
      table removedVertex).symm

/-- The complete arbitrary-word result is the pointwise canonical encoding
of total raw vertex excision. -/
theorem vertexExcisionRecordWords_exciseVertex
    (input : ExciseVertexInput) :
    Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseVertex
        (vertexExcisionRecordWords input) =
      recordWords
        (exciseVertexFromInput input) := by
  rcases input with ⟨code, removedVertex⟩
  apply Complexity.TM2BinaryShapeRecord.RecordWords.ext
  · rfl
  · calc
      (Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseVertex
          (vertexExcisionRecordWords
            (code, removedVertex))).vertexCount =
          natBitEncoding.encode
            (littleEndianValue
                (recordWords code).vertexCount -
              1) := by
        rfl
      _ = natBitEncoding.encode
            (code.vertexCount - 1) := by
        rw [show
          littleEndianValue
              (recordWords code).vertexCount =
            code.vertexCount by
          exact
            littleEndianValue_encodeNat
              code.vertexCount]
      _ =
          (recordWords
            (exciseVertexFromInput
              (code, removedVertex))).vertexCount := by
        rfl
  · calc
      (Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseVertex
          (vertexExcisionRecordWords
            (code, removedVertex))).boundaryCount =
          natBitEncoding.encode
            (littleEndianValue
                (recordWords code).boundaryCount +
              (Complexity.TM2BinaryVertexExcisionRecord.RecordWords.vertexPortRow
                (recordWords code)
                (natBitEncoding.encode
                  removedVertex)).length) := by
        rfl
      _ = natBitEncoding.encode
            (code.boundaryCount +
              (code.vertexPortRow
                removedVertex).length) := by
        rw [show
          littleEndianValue
              (recordWords code).boundaryCount =
            code.boundaryCount by
          exact
            littleEndianValue_encodeNat
              code.boundaryCount]
        rw [recordWords_vertexPortRow]
        simp [encodeRecordRow]
      _ =
          (recordWords
            (exciseVertexFromInput
              (code, removedVertex))).boundaryCount := by
        rfl
  · rfl
  · calc
      (Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseVertex
          (vertexExcisionRecordWords
            (code, removedVertex))).attach =
          (recordWords code).attach.mapIdx
            (Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseAttachment
              (recordWords code)
              (natBitEncoding.encode
                removedVertex)) := by
        rfl
      _ = encodeRecordRow
            (code.attach.mapIdx
              (code.exciseAttachment
                removedVertex)) :=
        (recordWords_exciseAttachmentRow
          code removedVertex).symm
      _ =
          (recordWords
            (exciseVertexFromInput
              (code, removedVertex))).attach := by
        rfl
  · rfl
  · calc
      (Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseVertex
          (vertexExcisionRecordWords
            (code, removedVertex))).arity =
          eraseOne
            (encodeRecordRow code.arity)
            removedVertex := by
        change
          eraseOne (encodeRecordRow code.arity)
              (littleEndianValue
                (natBitEncoding.encode removedVertex)) =
            eraseOne (encodeRecordRow code.arity)
              removedVertex
        rw [littleEndianValue_encodeNat]
      _ = encodeRecordRow
            (eraseOne code.arity
              removedVertex) :=
        (encodeRecordRow_eraseOne
          code.arity removedVertex).symm
      _ =
          (recordWords
            (exciseVertexFromInput
              (code, removedVertex))).arity := by
        rfl
  · calc
      (Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseVertex
          (vertexExcisionRecordWords
            (code, removedVertex))).boundaryFlag =
          encodeRecordRow code.boundaryFlag ++
            Complexity.TM2BinaryVertexExcisionRecord.RecordWords.vertexPortRow
              (recordWords code)
              (natBitEncoding.encode
                removedVertex) := by
        rfl
      _ = encodeRecordRow code.boundaryFlag ++
            encodeRecordRow
              (code.vertexPortRow
                removedVertex) := by
        rw [recordWords_vertexPortRow]
      _ = encodeRecordRow
            (code.boundaryFlag ++
              code.vertexPortRow removedVertex) := by
        simp [encodeRecordRow, List.map_append]
      _ =
          (recordWords
            (exciseVertexFromInput
              (code, removedVertex))).boundaryFlag := by
        rfl
  · calc
      (Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseVertex
          (vertexExcisionRecordWords
            (code, removedVertex))).portFlag =
          eraseOne
            (code.portFlag.map encodeRecordRow)
            removedVertex := by
        change
          eraseOne (code.portFlag.map encodeRecordRow)
              (littleEndianValue
                (natBitEncoding.encode removedVertex)) =
            eraseOne (code.portFlag.map encodeRecordRow)
              removedVertex
        rw [littleEndianValue_encodeNat]
      _ =
          (eraseOne code.portFlag
            removedVertex).map encodeRecordRow :=
        (encodeRecordTable_eraseOne
          code.portFlag removedVertex).symm
      _ =
          (recordWords
            (exciseVertexFromInput
              (code, removedVertex))).portFlag := by
        rfl

/-- The complete word-record result has literally the public bit encoding of
canonical raw vertex excision. -/
theorem vertexExcisionRecordWords_output_encode
    (input : ExciseVertexInput) :
    Complexity.TM2BinaryShapeRecord.RecordWords.bitEncoding.encode
        (Complexity.TM2BinaryVertexExcisionRecord.RecordWords.exciseVertex
          (vertexExcisionRecordWords input)) =
      bitEncoding.encode
        (exciseVertexFromInput input) := by
  rw [vertexExcisionRecordWords_exciseVertex,
    recordWords_encode]

end Undec.Core.Holant.Diagram.RawShapeCode
