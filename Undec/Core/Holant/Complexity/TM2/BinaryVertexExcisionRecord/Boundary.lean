module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.Arity
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend

/-!
# Finite machine for the enlarged boundary row

The old boundary flags are followed, in order, by the selected vertex's
ports.  Generic framed-list append supplies the exact bit machine and
output-size certificate while treating each flag word as opaque.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord

open Undec.Core.Holant.Complexity.Structured

/-- Complete boundary-row update on raw Boolean words. -/
def appendBoundaryWords
    (input : List (List Bool) × List (List Bool)) :
    List (List Bool) :=
  input.1 ++ input.2

/-- Explicit polynomial-time framed-list append program. -/
noncomputable def appendBoundaryWordsProgram :
    Program
      (List (List Bool) × List (List Bool))
      (List (List Bool))
      (prodBitEncoding portRowEncoding portRowEncoding)
      portRowEncoding :=
  (appendFramedList bitstringEncoding).transport
    appendBoundaryWords (fun _ => rfl)

@[simp]
theorem appendBoundaryWordsProgram_run
    (input : List (List Bool) × List (List Bool)) :
    appendBoundaryWordsProgram.run input =
      appendBoundaryWords input :=
  rfl

/-- Exact agreement with the boundary-flag field of the arbitrary-word
vertex-excision record specification. -/
theorem appendBoundaryWords_record
    (record : RecordWords) (removedVertex : List Bool) :
    appendBoundaryWords
        (record.boundaryFlag,
          record.vertexPortRow removedVertex) =
      (RecordWords.exciseVertex
        (record, removedVertex)).boundaryFlag :=
  rfl

theorem appendBoundaryWords_polytime :
    PolytimeComputable
      (prodBitEncoding portRowEncoding portRowEncoding)
      portRowEncoding appendBoundaryWords :=
  appendBoundaryWordsProgram.polytime

theorem appendBoundaryWords_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding portRowEncoding portRowEncoding)
      portRowEncoding appendBoundaryWords :=
  appendBoundaryWordsProgram.outputSize

end Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord
