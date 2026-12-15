module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.PortTable
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# Finite machine for the changed vertex-excision counts

The vertex count is decreased by one with truncated subtraction.  The
boundary count is increased by the selected physical port-row length.  Both
source scalar words may be noncanonical.  The two standard TM2 programs use
the canonicalizer, framed-list length scanner, and canonical binary
arithmetic, then reinterpret canonical natural outputs as raw words on
literally identical bytes.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord

open Undec.Core.Holant.Complexity.Structured

/-- The truncated predecessor of an arbitrary little-endian word. -/
noncomputable def predecessorValueProgram :
    Program (List Bool) ℕ
      bitstringEncoding natBitEncoding :=
  subtractSucc.comp
    (TM2CanonicalNatural.valueProgram.fanout
      (constant bitstringEncoding natBitEncoding 0))

@[simp]
theorem predecessorValueProgram_run (word : List Bool) :
    predecessorValueProgram.run word =
      littleEndianValue word - 1 := by
  simp [predecessorValueProgram,
    TM2CanonicalNatural.valueProgram,
    subtractSucc_run]

/-- Add a selected physical row length to an arbitrary boundary-count
word, emitting a canonical natural. -/
noncomputable def enlargedBoundaryValueProgram :
    Program
      (List Bool × List (List Bool)) ℕ
      (prodBitEncoding bitstringEncoding portRowEncoding)
      natBitEncoding :=
  add.comp
    (TM2CanonicalNatural.valueProgram.parallel
      (lengthFramedList bitstringEncoding))

@[simp]
theorem enlargedBoundaryValueProgram_run
    (word : List Bool) (row : List (List Bool)) :
    enlargedBoundaryValueProgram.run (word, row) =
      littleEndianValue word + row.length := by
  simp [enlargedBoundaryValueProgram,
    TM2CanonicalNatural.valueProgram, add_run]

/-- Compute both changed counts before writing their canonical raw words. -/
noncomputable def changedCountValuesProgram :
    Program
      (List Bool × (List Bool × List (List Bool)))
      (ℕ × ℕ)
      (prodBitEncoding bitstringEncoding
        (prodBitEncoding bitstringEncoding portRowEncoding))
      (prodBitEncoding natBitEncoding natBitEncoding) :=
  predecessorValueProgram.parallel
    enlargedBoundaryValueProgram

@[simp]
theorem changedCountValuesProgram_run
    (vertexCount boundaryCount : List Bool)
    (selectedRow : List (List Bool)) :
    changedCountValuesProgram.run
        (vertexCount, (boundaryCount, selectedRow)) =
      (littleEndianValue vertexCount - 1,
        littleEndianValue boundaryCount + selectedRow.length) := by
  simp [changedCountValuesProgram]

/-- The literal changed scalar words in the arbitrary-word record
specification. -/
def changedCountWords
    (input : List Bool × (List Bool × List (List Bool))) :
    List Bool × List Bool :=
  (natBitEncoding.encode (littleEndianValue input.1 - 1),
    natBitEncoding.encode
      (littleEndianValue input.2.1 + input.2.2.length))

/-- Output serialization is unchanged when the computed naturals are
reinterpreted as their canonical raw Boolean words. -/
theorem changedCountWords_encoding
    (input : List Bool × (List Bool × List (List Bool))) :
    (prodBitEncoding natBitEncoding natBitEncoding).encode
        (changedCountValuesProgram.run input) =
      (prodBitEncoding bitstringEncoding bitstringEncoding).encode
        (changedCountWords input) := by
  rcases input with ⟨vertexCount, boundaryCount, selectedRow⟩
  rw [changedCountValuesProgram_run]
  rfl

/-- Standard finite TM2 program producing both changed scalar words. -/
noncomputable def changedCountWordsProgram :
    Program
      (List Bool × (List Bool × List (List Bool)))
      (List Bool × List Bool)
      (prodBitEncoding bitstringEncoding
        (prodBitEncoding bitstringEncoding portRowEncoding))
      (prodBitEncoding bitstringEncoding bitstringEncoding) where
  run := changedCountWords
  outputSize :=
    Undec.Core.Holant.Complexity.PolynomialOutputSize.transport_encoding
      (fun input => input)
      changedCountWords
      (fun _ => rfl)
      changedCountWords_encoding
      changedCountValuesProgram.outputSize
  polytime :=
    Undec.Core.Holant.Complexity.PolytimeComputable.transport_encoding
      (fun input => input)
      changedCountWords
      (fun _ => rfl)
      changedCountWords_encoding
      changedCountValuesProgram.polytime

@[simp]
theorem changedCountWordsProgram_run
    (input : List Bool × (List Bool × List (List Bool))) :
    changedCountWordsProgram.run input =
      changedCountWords input :=
  rfl

/-- The two outputs agree field by field with raw-word vertex excision. -/
theorem changedCountWords_record
    (record : RecordWords) (removedVertex : List Bool) :
    changedCountWords
        (record.vertexCount,
          (record.boundaryCount,
            record.vertexPortRow removedVertex)) =
      ((RecordWords.exciseVertex
          (record, removedVertex)).vertexCount,
        (RecordWords.exciseVertex
          (record, removedVertex)).boundaryCount) :=
  rfl

/-- Exact polynomial-time endpoint for the pair of changed scalar fields. -/
theorem changedCountWords_polytime :
    PolytimeComputable
      (prodBitEncoding bitstringEncoding
        (prodBitEncoding bitstringEncoding portRowEncoding))
      (prodBitEncoding bitstringEncoding bitstringEncoding)
      changedCountWords :=
  changedCountWordsProgram.polytime

/-- Intermediate-size certificate for subsequent record assembly. -/
theorem changedCountWords_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding bitstringEncoding
        (prodBitEncoding bitstringEncoding portRowEncoding))
      (prodBitEncoding bitstringEncoding bitstringEncoding)
      changedCountWords :=
  changedCountWordsProgram.outputSize

end Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord
