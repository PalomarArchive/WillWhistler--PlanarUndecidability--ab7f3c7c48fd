module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.Counts
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.Product

/-!
# Finite machine for erasing the excised vertex's arity entry

The arity row is an opaque framed list of Boolean words.  The existing
finite select/erase machine already performs the required physical deletion;
the selected option is discarded.  Canonicalization of the requested
vertex word allows the same machine to handle all arbitrary index words.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding.IndexRemoval

/-- Total erasure of one arity entry named by an arbitrary Boolean word. -/
def eraseArityWords
    (input : List Bool × List (List Bool)) :
    List (List Bool) :=
  eraseOne input.2 (littleEndianValue input.1)

/-- Canonical-index physical erasure by selecting and projecting the
surviving framed list. -/
noncomputable def eraseArityCanonicalProgram :
    Program
      (ℕ × List (List Bool))
      (List (List Bool))
      (prodBitEncoding natBitEncoding portRowEncoding)
      portRowEncoding :=
  (projectSecond
    (optionBitEncoding bitstringEncoding)
    portRowEncoding).comp
      (selectEraseFramedList bitstringEncoding)

/-- Full arbitrary-word erasure program. -/
noncomputable def eraseArityWordsProgram :
    Program
      (List Bool × List (List Bool))
      (List (List Bool))
      (prodBitEncoding bitstringEncoding portRowEncoding)
      portRowEncoding :=
  (eraseArityCanonicalProgram.comp
    (TM2CanonicalNatural.valueProgram.mapFirst
      portRowEncoding)).transport
        eraseArityWords
        (fun input => by
          rcases input with ⟨index, row⟩
          rfl)

@[simp]
theorem eraseArityWordsProgram_run
    (input : List Bool × List (List Bool)) :
    eraseArityWordsProgram.run input = eraseArityWords input :=
  rfl

/-- Exact agreement with the arity field of the raw vertex-excision
specification. -/
theorem eraseArityWords_record
    (record : RecordWords) (removedVertex : List Bool) :
    eraseArityWords (removedVertex, record.arity) =
      (RecordWords.exciseVertex
        (record, removedVertex)).arity :=
  rfl

/-- Polynomial-time finite TM2 endpoint on the exact arbitrary-word
input encoding. -/
theorem eraseArityWords_polytime :
    PolytimeComputable
      (prodBitEncoding bitstringEncoding portRowEncoding)
      portRowEncoding eraseArityWords :=
  eraseArityWordsProgram.polytime

/-- Intermediate encoded-output size for record assembly. -/
theorem eraseArityWords_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding bitstringEncoding portRowEncoding)
      portRowEncoding eraseArityWords :=
  eraseArityWordsProgram.outputSize

end Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord
