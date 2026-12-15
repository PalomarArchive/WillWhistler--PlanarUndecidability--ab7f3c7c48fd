module

public import Undec.Core.Holant.Complexity.Structured.FramedListDropPrefix
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerateNested
public import Undec.Core.Holant.Diagram.CodeRawBackedEncoding
public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryVertexPartition

/-!
# Enumerating physical ports of a raw-backed labelled shape

The raw shape is a nested list with eight fixed fields followed by one port
row per vertex. We remove those fixed fields from the actual input frames and
enumerate the remaining physical rows and ports. The resulting standard TM2
works on the same raw-backed bytes as the labelled gadget constructors.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Diagram

local notation "portRowsEncoding" =>
  listBitEncoding (listBitEncoding natBitEncoding)

/-- Project the physical port rows from the eight-field raw record. -/
noncomputable def rawPortRowsProgram :
    Program RawShapeCode (List (List ℕ))
      RawShapeCode.bitEncoding portRowsEncoding where
  run := RawShapeCode.portFlag
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := RawShapeCode.serialise)
      (function := RawShapeCode.portFlag)
      (fun _ => rfl)
      (fun code => by
        rw [dropPrefixFramedList_run]
        simp [RawShapeCode.serialise])
      (dropPrefixFramedList (listBitEncoding natBitEncoding) 8).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := RawShapeCode.serialise)
      (function := RawShapeCode.portFlag)
      (fun _ => rfl)
      (fun code => by
        rw [dropPrefixFramedList_run]
        simp [RawShapeCode.serialise])
      (dropPrefixFramedList (listBitEncoding natBitEncoding) 8).polytime

/-- The same raw-table projection on a typed shape with byte-identical
raw-backed encoding. -/
noncomputable def shapePortRowsProgram :
    Program ShapeCode (List (List ℕ))
      ShapeCode.rawBackedBitEncoding portRowsEncoding where
  run := fun code => (RawShapeCode.ofShapeCode code).portFlag
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := RawShapeCode.ofShapeCode)
      (function := fun code : ShapeCode =>
        (RawShapeCode.ofShapeCode code).portFlag)
      (fun _ => rfl) (fun _ => rfl)
      rawPortRowsProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := RawShapeCode.ofShapeCode)
      (function := fun code : ShapeCode =>
        (RawShapeCode.ofShapeCode code).portFlag)
      (fun _ => rfl) (fun _ => rfl)
      rawPortRowsProgram.polytime

/-- Number every physical port frame by its vertex and within-row index. -/
noncomputable def shapePhysicalPortPositionsProgram :
    Program ShapeCode (List (ℕ × (ℕ × ℕ)))
      ShapeCode.rawBackedBitEncoding
      (listBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding))) :=
  (enumerateNestedFramedList natBitEncoding).comp shapePortRowsProgram

/-- The ordered port frames of a labelled numeric shape, with their flag
values still attached. -/
def orderedPhysicalPortFrames
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    List (ℕ × (ℕ × ℕ)) :=
  nestedFramedPositions (RawShapeCode.ofShapeCode code.shape).portFlag

/-- Every output row is the physical source row, with each original flag
converted only from `Fin` to its natural index. -/
theorem orderedPhysicalPortFrames_eq_ofFn
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    orderedPhysicalPortFrames code =
      (List.ofFn fun vertex : Fin code.shape.vertexCount =>
        List.ofFn fun port : Fin (code.shape.arity vertex) =>
          (vertex.val, (port.val,
            (code.shape.portFlag vertex port).val))).flatten := by
  simp [orderedPhysicalPortFrames, nestedFramedPositions,
    RawShapeCode.ofShapeCode, List.mapIdx_eq_ofFn]

/-- An enumerated frame is exactly one actual source port. -/
theorem orderedPhysicalPortFrames_mem_iff
    (code : LabelledCode (fun _ => Bool × ℕ))
    (entry : ℕ × (ℕ × ℕ)) :
    entry ∈ orderedPhysicalPortFrames code ↔
      ∃ vertex : Fin code.shape.vertexCount,
        ∃ port : Fin (code.shape.arity vertex),
          entry = (vertex.val, (port.val,
            (code.shape.portFlag vertex port).val)) := by
  rw [orderedPhysicalPortFrames_eq_ofFn]
  simp [List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨vertex, port, h⟩
    exact ⟨vertex, port, h.symm⟩
  · rintro ⟨vertex, port, h⟩
    exact ⟨vertex, port, h.symm⟩

/-- The machine emits one frame per supplied source port. -/
theorem orderedPhysicalPortFrames_length
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedPhysicalPortFrames code).length =
      ∑ vertex : Fin code.shape.vertexCount,
        code.shape.arity vertex := by
  rw [orderedPhysicalPortFrames_eq_ofFn]
  simp [List.length_flatten, List.map_ofFn, Fin.sum_ofFn]

private noncomputable def flatPhysicalPortPositionsProgram :
    Program (ShapeCode × List (Bool × ℕ))
      (List (ℕ × (ℕ × ℕ)))
      (LabelledCode.flatEncoding recoveryLabelEncoding)
      (listBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding))) :=
  shapePhysicalPortPositionsProgram.comp
    (projectFirst ShapeCode.rawBackedBitEncoding
      (listBitEncoding recoveryLabelEncoding))

private theorem flatPhysicalPortPositionsProgram_run
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    flatPhysicalPortPositionsProgram.run
      (LabelledCode.flat (Bool × ℕ) code) =
        orderedPhysicalPortFrames code := by
  change (enumerateNestedFramedList natBitEncoding).run
    ((RawShapeCode.ofShapeCode code.shape).portFlag) = _
  exact enumerateNestedFramedList_run natBitEncoding _

/-- The complete physical-port enumeration from the exact raw-backed
labelled-code bytes. No decoded arity controls its outer loop. -/
noncomputable def labelledPhysicalPortPositionsProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (ℕ × (ℕ × ℕ)))
      closedLabelledRawBackedBitEncoding
      (listBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding))) where
  run := orderedPhysicalPortFrames
  outputSize := by
    exact PolynomialOutputSize.transport_encoding
        (inputMap := LabelledCode.flat (Bool × ℕ))
        (function := orderedPhysicalPortFrames)
        (fun code =>
          LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code)
        (fun code => congrArg _
          (flatPhysicalPortPositionsProgram_run code))
        flatPhysicalPortPositionsProgram.outputSize
  polytime := by
    exact PolytimeComputable.transport_encoding
        (inputMap := LabelledCode.flat (Bool × ℕ))
        (function := orderedPhysicalPortFrames)
        (fun code =>
          LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code)
        (fun code => congrArg _
          (flatPhysicalPortPositionsProgram_run code))
        flatPhysicalPortPositionsProgram.polytime

theorem orderedPhysicalPortFrames_polytime :
    PolytimeComputable closedLabelledRawBackedBitEncoding
      (listBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding)))
      orderedPhysicalPortFrames :=
  labelledPhysicalPortPositionsProgram.polytime

theorem orderedPhysicalPortFrames_polynomialOutputSize :
    PolynomialOutputSize closedLabelledRawBackedBitEncoding
      (listBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding)))
      orderedPhysicalPortFrames :=
  labelledPhysicalPortPositionsProgram.outputSize

end Undec.Core.Holant.Bridge
