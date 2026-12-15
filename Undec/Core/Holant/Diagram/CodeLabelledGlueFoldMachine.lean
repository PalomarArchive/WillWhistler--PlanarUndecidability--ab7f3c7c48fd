module

public import Undec.Core.Holant.Diagram.CodeLabelledVertexExcisionMachine
public import Undec.Core.Holant.Diagram.CodeRawBackedGlueFoldMachine

/-!
# Polynomial-time interface gluing with fixed-type vertex labels

Closing an interface changes the shape's flags and boundary but retains its
vertex order. The existing valid shape-fold TM2 can therefore carry a framed
list of vertex labels unchanged. A length-checked input decoder and an exact
finite-table serialization equality transport the resulting machine to
dependent labelled codes.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- A valid interface layout with one fixed-type label per vertex. -/
structure ValidInterfaceGlueInput (α : Type) where
  shapeInput : ShapeCode.ValidInterfaceGlueInput
  signatureCode : Fin shapeInput.input.code.vertexCount → α

/-- Close all interface pairs while retaining the original vertex labels. -/
def glueInterfaceConstant {α : Type}
    (input : ValidInterfaceGlueInput α) :
    LabelledCode (fun _ => α) where
  shape := input.shapeInput.input.glueInterface
  signatureCode := fun vertex =>
    input.signatureCode
      (Fin.cast input.shapeInput.input.glueInterface_vertexCount
        vertex)

/-- The complete fold preserves the shape invariant. -/
theorem glueInterfaceConstant_wellFormed {α : Type}
    (input : ValidInterfaceGlueInput α) :
    (glueInterfaceConstant input).shape.WellFormed :=
  input.shapeInput.input.glueInterface_wellFormed

/-- The output's flat label list is exactly the input list. -/
theorem flat_glueInterfaceConstant {α : Type}
    (input : ValidInterfaceGlueInput α) :
    flat α (glueInterfaceConstant input) =
      (input.shapeInput.input.glueInterface,
        List.ofFn input.signatureCode) := by
  simp only [flat, glueInterfaceConstant]
  congr 1
  exact (List.ofFn_congr
    input.shapeInput.input.glueInterface_vertexCount.symm
    input.signatureCode).symm

/-- Decodable valid-fold input with a checked vertex-label count. -/
noncomputable def validInterfaceGlueInputBitEncoding {α : Type}
    (encoding : BitEncoding α) :
    BitEncoding (ValidInterfaceGlueInput α) := by
  classical
  let inputEncoding :=
    prodBitEncoding ShapeCode.validInterfaceGlueInputBitEncoding
      (listBitEncoding encoding)
  exact
    { encode input :=
        inputEncoding.encode
          (input.shapeInput, List.ofFn input.signatureCode)
      decode bits := do
        let (shapeInput, labels) ← inputEncoding.decode bits
        if hlength : labels.length = shapeInput.input.code.vertexCount then
          some
            { shapeInput := shapeInput
              signatureCode :=
                Undec.Core.Holant.Encoding.Table.entry labels hlength }
        else none
      decode_encode input := by
        rcases input with ⟨shapeInput, signatureCode⟩
        simp only [inputEncoding.decode_encode]
        simp
        funext vertex
        simp [Undec.Core.Holant.Encoding.Table.entry] }

/-- Carry a framed label list unchanged beside the typed valid-fold
machine. -/
private noncomputable def flatGlueProgram {α : Type}
    (encoding : BitEncoding α) :
    Program
      (ShapeCode.ValidInterfaceGlueInput × List α)
      (ShapeCode × List α)
      (prodBitEncoding
        ShapeCode.validInterfaceGlueInputBitEncoding
        (listBitEncoding encoding))
      (flatEncoding encoding) :=
  ShapeCode.glueInterfaceProgramRawBacked.mapFirst
    (listBitEncoding encoding)

/-- A finite standard two-tape polynomial-time machine for labelled
interface gluing under the complete valid-input and raw-backed output
encodings. -/
noncomputable def glueInterfaceConstantProgramRawBacked {α : Type}
    (encoding : BitEncoding α) :
    Program
      (ValidInterfaceGlueInput α)
      (LabelledCode (fun _ => α))
      (validInterfaceGlueInputBitEncoding encoding)
      (rawBackedBitEncoding (fun _ => encoding)) where
  run := glueInterfaceConstant
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input : ValidInterfaceGlueInput α =>
        (input.shapeInput, List.ofFn input.signatureCode))
      (function := glueInterfaceConstant)
      (raw := (flatGlueProgram encoding).outputSize)
    · intro input
      rfl
    · intro input
      change (flatEncoding encoding).encode
          (input.shapeInput.input.glueInterface,
            List.ofFn input.signatureCode) = _
      rw [← flat_glueInterfaceConstant]
      exact rawBacked_encode_eq_flat encoding _
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : ValidInterfaceGlueInput α =>
        (input.shapeInput, List.ofFn input.signatureCode))
      (function := glueInterfaceConstant)
      (raw := (flatGlueProgram encoding).polytime)
    · intro input
      rfl
    · intro input
      change (flatEncoding encoding).encode
          (input.shapeInput.input.glueInterface,
            List.ofFn input.signatureCode) = _
      rw [← flat_glueInterfaceConstant]
      exact rawBacked_encode_eq_flat encoding _

end Undec.Core.Holant.Diagram.LabelledCode
