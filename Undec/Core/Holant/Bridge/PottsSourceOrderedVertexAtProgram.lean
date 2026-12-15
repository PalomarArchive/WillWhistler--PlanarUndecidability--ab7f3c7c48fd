module

public import Undec.Core.Holant.Bridge.PottsSourceOrderedAttachmentProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.Natural

/-!
# Source-paid ordered vertex lookup at a numbered dart

The existing TM2 prints the complete raw ordered attachment table.
A framed index scan selects one even attachment code, and binary
division by two reads its vertex number. This is the precise
machine-readable counterpart of a valid ordered presentation's
vertex origin at an actual numbered dart.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Input" => (prodBitEncoding pottsInputBitEncoding N)

/-- Standard polynomial-time TM2 for the canonical ordered vertex
number at a source-paid public dart number. Out-of-range indices
return zero, preserving totality. -/
noncomputable def pottsSourceOrderedVertexAtProgram :
    Program (PlanarPottsInput × ℕ) ℕ Input N := by
  let source : Program _ _ Input pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding N
  let index : Program _ _ Input N :=
    projectSecond pottsInputBitEncoding N
  let attachment : Program _ _ Input NL :=
    pottsSourceOrderedAttachmentProgram.comp source
  let selected : Program _ _ Input N :=
    (selectFramedListGetD N 0).comp (index.fanout attachment)
  exact divTwo.comp selected

theorem pottsSourceOrderedVertexAtProgram_run
    (input : PlanarPottsInput) (dart : ℕ) :
    pottsSourceOrderedVertexAtProgram.run (input, dart) =
      ((pottsSourceOrderedAttachmentProgram.run input)[dart]?.getD 0) / 2 := by
  simp [pottsSourceOrderedVertexAtProgram]

/-- For an actual source dart, the TM2 result is exactly the ordered
presentation's dependent vertex label, with no guessed row index. -/
theorem pottsSourceOrderedVertexAtProgram_correct
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    pottsSourceOrderedVertexAtProgram.run (input, dart.val) =
      ((pottsSourceOrderedPresentation input).flagEquiv.symm dart).1.val := by
  rw [pottsSourceOrderedVertexAtProgram_run,
    pottsSourceOrderedAttachmentProgram_rawShape]
  simp [Undec.Core.Holant.Diagram.RawShapeCode.ofShapeCode,
    Undec.Core.Holant.Diagram.RawShapeCode.attachmentCode,
    MapOrderedShapePresentation.toShapeCode]

end Undec.Core.Holant.Bridge
