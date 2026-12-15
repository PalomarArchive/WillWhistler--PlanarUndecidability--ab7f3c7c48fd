module

public import Undec.Core.Holant.Complexity.Structured.AdditionRow
public import Undec.Core.Holant.Complexity.Structured.AdditionTable
public import Undec.Core.Holant.Complexity.Structured.AttachmentShift
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Endpoint
public import Undec.Core.Holant.Diagram.RawDisjointSize
public import Undec.Core.Holant.Diagram.RawShapeRecordComplexity

/-!
# Standard-bit components of raw diagram disjoint union

This operation-local module supplies the literal bridge between the
machine-independent raw-word record specification and
`RawShapeCode.disjointUnionFromInput`.

It proves:

* the representation-identical word-record pair used by the router;
* exact raw/canonical input bits;
* fieldwise correspondence of every arithmetic row kernel; and
* exact equality of the complete word-record output with the pointwise
  encoded canonical raw disjoint union; and
* the transported standard polynomial-time endpoint for the public raw
  operation.

The finite router, exact run, and polynomial bound remain independently
auditable in the lower raw-word layers.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Representation-identical pair of Boolean-word records consumed by the
raw disjoint-union router. -/
def disjointRecordWords
    (input : DisjointUnionInput) :
    Complexity.TM2BinaryDisjointRecord.RecordWords ×
      Complexity.TM2BinaryDisjointRecord.RecordWords :=
  (recordWords input.1, recordWords input.2)

/-- Reinterpreting both canonical raw-shape inputs as word records changes
no bit of the public pair encoding. -/
theorem disjointRecordWords_input_encode
    (input : DisjointUnionInput) :
    Complexity.TM2BinaryDisjointRecord.inputEncoding.encode
        (disjointRecordWords input) =
      disjointUnionInputBitEncoding.encode input := by
  rcases input with ⟨first, second⟩
  simp only [disjointRecordWords,
    Complexity.TM2BinaryDisjointRecord.inputEncoding,
    disjointUnionInputBitEncoding,
    prodBitEncoding_encode]
  rw [recordWords_encode, recordWords_encode]

/-- Raw arbitrary-word addition agrees with canonical natural addition on
canonical input words. -/
theorem recordWords_add
    (first second : ℕ) :
    Complexity.TM2BinaryAddition.sumWords false
        (natBitEncoding.encode first,
          natBitEncoding.encode second) =
      natBitEncoding.encode (first + second) := by
  simpa [
    Complexity.TM2BinaryAddition.sumWords] using
    (binarySumWords_encodeNat false first second)

/-- The raw retained-offset row client agrees with pointwise canonical
natural addition. -/
theorem recordWords_addRow
    (offset : ℕ)
    (row : List ℕ) :
    Complexity.TM2BinaryAdditionRow.addOffsetWords
        (natBitEncoding.encode offset,
          encodeRecordRow row) =
      encodeRecordRow
        (row.map fun entry => entry + offset) := by
  have shifted :=
    Complexity.TM2NaturalAdditionRow.addOffsetWords_encodeNat
      (offset, row)
  simpa only [encodeRecordRow,
    Complexity.TM2NaturalAdditionRow.encodeNaturalRow,
    Complexity.TM2NaturalAdditionRow.addOffset,
    List.map_map, Nat.add_comm] using shifted

/-- The raw nested retained-offset client agrees with pointwise canonical
addition in every natural row. -/
theorem recordWords_addTable
    (offset : ℕ)
    (rows : List (List ℕ)) :
    Complexity.TM2BinaryAdditionTable.addOffsetTableWords
        (natBitEncoding.encode offset,
          rows.map encodeRecordRow) =
      (rows.map
        (List.map fun entry =>
          entry + offset)).map
        encodeRecordRow := by
  unfold encodeRecordRow
  have shifted :=
    Complexity.TM2NaturalAdditionTable.addOffsetTableWords_encodeNat
      (offset, rows)
  simpa only [
    Complexity.TM2NaturalAdditionTable.encodeNaturalTable,
    Complexity.TM2NaturalAdditionTable.addOffsetTable,
    List.map_map, Function.comp_def,
    Nat.add_comm] using shifted

/-- The raw parity-selected row client agrees with literal canonical
attachment shifting. -/
theorem recordWords_shiftAttachmentRow
    (vertexOffset boundaryOffset : ℕ)
    (row : List ℕ) :
    Complexity.TM2BinaryAttachmentShiftRow.shiftRowWords
        ((natBitEncoding.encode vertexOffset,
            natBitEncoding.encode boundaryOffset),
          encodeRecordRow row) =
      encodeRecordRow
        (row.map
          (shiftAttachment
            vertexOffset boundaryOffset)) := by
  have shifted :=
    Complexity.TM2NaturalAttachmentShiftRow.shiftRowWords_encodeNat
      ((vertexOffset, boundaryOffset), row)
  simpa only [encodeRecordRow,
    Complexity.TM2NaturalAttachmentShiftRow.encodeNaturalRow,
    Complexity.TM2NaturalAttachmentShiftRow.shiftAttachmentRow,
    List.map_map] using shifted

/-- The complete Boolean-word specification is exactly the pointwise
canonical encoding of raw diagram disjoint union. -/
theorem disjointRecordWords_disjointUnion
    (input : DisjointUnionInput) :
    Complexity.TM2BinaryDisjointRecord.RecordWords.disjointUnion
        (disjointRecordWords input) =
      recordWords
        (disjointUnionFromInput input) := by
  rcases input with ⟨first, second⟩
  rcases first with
    ⟨firstFlags, firstVertices, firstBoundary,
      firstAttach, firstPairing, firstArity,
      firstPorts, firstBoundaryFlags, firstCircles⟩
  rcases second with
    ⟨secondFlags, secondVertices, secondBoundary,
      secondAttach, secondPairing, secondArity,
      secondPorts, secondBoundaryFlags, secondCircles⟩
  simp only [
    Complexity.TM2BinaryDisjointRecord.RecordWords.disjointUnion,
    disjointRecordWords, recordWords,
    disjointUnionFromInput, disjointUnion]
  rw [recordWords_add, recordWords_add,
    recordWords_add, recordWords_add,
    recordWords_shiftAttachmentRow,
    recordWords_addRow, recordWords_addRow,
    recordWords_addTable]
  simp [encodeRecordRow, List.map_map,
    Function.comp_def]

/-- The complete word-record result has literally the public bit encoding of
canonical raw disjoint union. -/
theorem disjointRecordWords_output_encode
    (input : DisjointUnionInput) :
    Complexity.TM2BinaryShapeRecord.RecordWords.bitEncoding.encode
        (Complexity.TM2BinaryDisjointRecord.RecordWords.disjointUnion
          (disjointRecordWords input)) =
      bitEncoding.encode
        (disjointUnionFromInput input) := by
  rw [disjointRecordWords_disjointUnion,
    recordWords_encode]

/-- Concrete standard-machine witness for complete canonical raw-shape
disjoint union.  It is the same finite machine and time polynomial as the
arbitrary-word record endpoint. -/
noncomputable def disjointUnionPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      disjointUnionInputBitEncoding.encode
      bitEncoding.encode
      disjointUnionFromInput :=
  Complexity.transportPolytimeWitness
    disjointRecordWords disjointUnionFromInput
    disjointRecordWords_input_encode
    disjointRecordWords_output_encode
    Complexity.TM2BinaryDisjointRecord.disjointUnionWordsPolytimeWitness

/-- Complete raw diagram disjoint union is polynomial-time in its exact
external bit encoding, including on malformed raw records. -/
theorem disjointUnion_polytime :
    Complexity.PolytimeComputable
      disjointUnionInputBitEncoding
      bitEncoding
      disjointUnionFromInput :=
  ⟨disjointUnionPolytimeWitness⟩

end Undec.Core.Holant.Diagram.RawShapeCode
