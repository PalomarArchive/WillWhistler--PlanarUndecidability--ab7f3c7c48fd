module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.Size
public import Undec.Core.Holant.Complexity.TM2.CanonicalNatural
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Encoding.IndexRemoval
public import Mathlib.Data.List.GetD

/-!
# Bounded port-table selection for vertex excision

The first nontrivial route of the vertex-excision record machine selects the
requested port row and deletes it from the table.  This file composes the
generic finite select/erase TM2 with encoded option defaulting.  The selected
row defaults to empty when the requested index lies beyond the physically
stored table.  It is a complete polynomial-time machine for this stage,
under the canonical binary index encoding; the full record router and its
arbitrary-word index entry remain separate obligations.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding.IndexRemoval

/-- One port row is a framed list of opaque Boolean words. -/
abbrev portRowEncoding : BitEncoding (List (List Bool)) :=
  RecordWords.rowEncoding

/-- The port table is a framed list of port rows. -/
abbrev portTableEncoding :
    BitEncoding (List (List (List Bool))) :=
  listBitEncoding portRowEncoding

/-- Total semantic selection and deletion of a physical port row. -/
def selectErasePortTable
    (input : ℕ × List (List (List Bool))) :
    List (List Bool) × List (List (List Bool)) :=
  (input.2[input.1]?.getD [], eraseOne input.2 input.1)

/-- A finite polynomial-time TM2 for port-row selection and same-position
deletion, obtained by composing audited generic finite machines. -/
noncomputable def selectErasePortTableProgram :
    Program
      (ℕ × List (List (List Bool)))
      (List (List Bool) × List (List (List Bool)))
      (prodBitEncoding natBitEncoding portTableEncoding)
      (prodBitEncoding portRowEncoding portTableEncoding) :=
  (((optionGetD portRowEncoding []).mapFirst portTableEncoding).comp
    (selectEraseFramedList portRowEncoding)).transport
      selectErasePortTable
      (fun input => by
        rcases input with ⟨index, rows⟩
        rfl)

@[simp]
theorem selectErasePortTableProgram_run
    (index : ℕ) (rows : List (List (List Bool))) :
    selectErasePortTableProgram.run (index, rows) =
      (rows[index]?.getD [], eraseOne rows index) :=
  rfl

/-- The selected row agrees with the exact arbitrary-word record
specification when the requested index is canonically encoded. -/
theorem selectErasePortTable_record
    (record : RecordWords) (index : ℕ) :
    selectErasePortTable (index, record.portFlag) =
      (record.vertexPortRow (natBitEncoding.encode index),
        eraseOne record.portFlag index) := by
  simp only [selectErasePortTable, RecordWords.vertexPortRow,
    littleEndianValue_encodeNat]
  rw [List.getD_eq_getElem?_getD]

/-- The complete stage is polynomial-time under its exact framed encodings. -/
theorem selectErasePortTable_polytime :
    PolytimeComputable
      (prodBitEncoding natBitEncoding portTableEncoding)
      (prodBitEncoding portRowEncoding portTableEncoding)
      selectErasePortTable :=
  selectErasePortTableProgram.polytime

/-- Its intermediate output has polynomial encoded size, as required for
subsequent machine composition. -/
theorem selectErasePortTable_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding natBitEncoding portTableEncoding)
      (prodBitEncoding portRowEncoding portTableEncoding)
      selectErasePortTable :=
  selectErasePortTableProgram.outputSize

/-- The exact arbitrary-word index operation needed by the record router. -/
def selectErasePortTableWords
    (input : List Bool × List (List (List Bool))) :
    List (List Bool) × List (List (List Bool)) :=
  selectErasePortTable (littleEndianValue input.1, input.2)

/-- The canonicalizing first stage and the finite select/erase stage form
one standard polynomial-time program for arbitrary index words. -/
noncomputable def selectErasePortTableWordsProgram :
    Program
      (List Bool × List (List (List Bool)))
      (List (List Bool) × List (List (List Bool)))
      (prodBitEncoding bitstringEncoding portTableEncoding)
      (prodBitEncoding portRowEncoding portTableEncoding) :=
  (selectErasePortTableProgram.comp
    (TM2CanonicalNatural.valueProgram.mapFirst
      portTableEncoding)).transport
        selectErasePortTableWords
        (fun input => by
          rcases input with ⟨index, rows⟩
          rfl)

@[simp]
theorem selectErasePortTableWordsProgram_run
    (input : List Bool × List (List (List Bool))) :
    selectErasePortTableWordsProgram.run input =
      selectErasePortTableWords input :=
  rfl

/-- This stage emits exactly the selected and surviving port rows of the
arbitrary-word vertex-excision specification. -/
theorem selectErasePortTableWords_record
    (record : RecordWords) (removedVertex : List Bool) :
    selectErasePortTableWords
        (removedVertex, record.portFlag) =
      (record.vertexPortRow removedVertex,
        eraseOne record.portFlag
          (littleEndianValue removedVertex)) := by
  simp only [selectErasePortTableWords,
    selectErasePortTable, RecordWords.vertexPortRow]
  rw [List.getD_eq_getElem?_getD]

/-- Exact finite TM2 polynomial-time endpoint for arbitrary-word port-table
selection and deletion. -/
theorem selectErasePortTableWords_polytime :
    PolytimeComputable
      (prodBitEncoding bitstringEncoding portTableEncoding)
      (prodBitEncoding portRowEncoding portTableEncoding)
      selectErasePortTableWords :=
  selectErasePortTableWordsProgram.polytime

/-- Intermediate-size certificate for composing the port-table stage into
the complete vertex-excision record router. -/
theorem selectErasePortTableWords_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding bitstringEncoding portTableEncoding)
      (prodBitEncoding portRowEncoding portTableEncoding)
      selectErasePortTableWords :=
  selectErasePortTableWordsProgram.outputSize

end Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord
