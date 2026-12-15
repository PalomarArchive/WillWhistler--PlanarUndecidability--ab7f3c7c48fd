module

public import Undec.Core.Holant.Diagram.CodeLabelledDisjointUnionMachine
public import Undec.Core.Holant.Diagram.CodeRawBackedVertexExcisionMachine
public import Undec.Core.Holant.Diagram.CodeVertexExcisionEvaluation
public import Undec.Core.Holant.Encoding.FinRemovalList
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect

/-!
# Polynomial-time vertex excision with fixed-type labels

The typed shape excision machine removes one vertex, while framed-list
select/erase removes its label. The two results are assembled into one
dependent labelled code. The complete input encoding first records the valid
shape and selected index, then the vertex labels; its decoder verifies that
their list length matches the shape's vertex count.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- A valid labelled shape with one vertex selected for excision. -/
structure ValidVertexExcisionInput (α : Type) where
  code : LabelledCode (fun _ => α)
  wellFormed : code.shape.WellFormed
  removed : Fin code.shape.vertexCount

/-- Forget the labels while retaining the valid selected shape. -/
def ValidVertexExcisionInput.shapeInput {α : Type}
    (input : ValidVertexExcisionInput α) :
    ShapeCode.ValidVertexExcisionInput where
  code := input.code.shape
  wellFormed := input.wellFormed
  removed := input.removed

/-- Delete the selected vertex and its label in the canonical surviving
vertex order. -/
noncomputable def exciseConstant {α : Type}
    (input : ValidVertexExcisionInput α) :
    LabelledCode (fun _ => α) where
  shape := input.code.shape.exciseVertex
    input.wellFormed input.removed
  signatureCode := fun vertex =>
    input.code.signatureCode
      (((input.code.shape.survivingVertexEquiv input.removed).symm
        vertex).val)

/-- Labelled vertex excision preserves the shape invariant. -/
theorem exciseConstant_wellFormed {α : Type}
    (input : ValidVertexExcisionInput α) :
    (exciseConstant input).shape.WellFormed :=
  input.code.shape.exciseVertex_wellFormed
    input.wellFormed input.removed

/-- Decoded survivor labels are the signatures retained by the numeric
vertex-excision operation. -/
private theorem decoded_exciseConstant_signature
    {R : Type} {domainCardinality : ℕ} {α : Type}
    (input : ValidVertexExcisionInput α)
    (decodeSignature :
      (arity : ℕ) → α → Signature R domainCardinality arity) :
    (fun vertex : Fin (exciseConstant input).shape.vertexCount =>
      decodeSignature
        ((exciseConstant input).shape.arity vertex)
        ((exciseConstant input).signatureCode vertex)) =
      ShapeCode.exciseVertexSignature
        input.code.shape input.wellFormed
        (fun vertex =>
          decodeSignature (input.code.shape.arity vertex)
            (input.code.signatureCode vertex))
        input.removed := by
  rfl

/-- The labelled numeric cut has exactly the value of the semantic cut,
under the canonical flat/sum boundary correspondence. -/
theorem evaluate_denote_exciseConstant
    {R : Type} {domainCardinality : ℕ} {α : Type}
    [CommSemiring R]
    (input : ValidVertexExcisionInput α)
    (decodeSignature :
      (arity : ℕ) → α → Signature R domainCardinality arity)
    (assignment :
      Fin (input.code.shape.boundaryCount +
        input.code.shape.arity input.removed) →
        Domain domainCardinality) :
    ((exciseConstant input).denote
        (exciseConstant_wellFormed input)
        decodeSignature).evaluate assignment =
      ((input.code.denote input.wellFormed decodeSignature).exciseVertex
          input.removed).evaluate
        (assignment ∘ finSumFinEquiv) := by
  unfold LabelledCode.denote
  rw [decoded_exciseConstant_signature]
  exact ShapeCode.evaluate_denote_exciseVertex
    input.code.shape input.wellFormed
    (fun vertex => decodeSignature (input.code.shape.arity vertex)
      (input.code.signatureCode vertex))
    input.removed assignment

/-- The raw list of output labels is literally the input list with the
selected position erased. -/
theorem flat_exciseConstant {α : Type}
    (input : ValidVertexExcisionInput α) :
    flat α (exciseConstant input) =
      (input.code.shape.exciseVertex
          input.wellFormed input.removed,
        (List.ofFn input.code.signatureCode).eraseIdx
          input.removed.val) := by
  simp only [flat, exciseConstant]
  exact congrArg (fun labels =>
    (input.code.shape.exciseVertex input.wellFormed input.removed,
      labels))
    (Undec.Core.Holant.Encoding.ofFn_removeOneEquivOfIndex_eraseIdx
      input.removed input.code.signatureCode)

/-- The complete input encoding used by the machine: certified shape and
vertex index followed by exactly one label per original vertex. -/
noncomputable def validVertexExcisionInputBitEncoding {α : Type}
    (encoding : BitEncoding α) :
    BitEncoding (ValidVertexExcisionInput α) := by
  classical
  let shapeEncoding :=
    ShapeCode.validVertexExcisionInputBitEncoding
  let inputEncoding :=
    prodBitEncoding shapeEncoding (listBitEncoding encoding)
  exact
    { encode input :=
        inputEncoding.encode
          (input.shapeInput,
            List.ofFn input.code.signatureCode)
      decode bits := do
        let (shapeInput, labels) ← inputEncoding.decode bits
        if hlength : labels.length = shapeInput.code.vertexCount then
          some
            { code :=
                { shape := shapeInput.code
                  signatureCode :=
                    Undec.Core.Holant.Encoding.Table.entry labels hlength }
              wellFormed := shapeInput.wellFormed
              removed := shapeInput.removed }
        else none
      decode_encode input := by
        rcases input with ⟨⟨shape, signatureCode⟩, hwell, removed⟩
        simp only [inputEncoding.decode_encode]
        simp [ValidVertexExcisionInput.shapeInput]
        funext vertex
        simp [Undec.Core.Holant.Encoding.Table.entry] }

/-- Extract the selected numeric index from the existing valid-shape input
encoding using the ordinary product projection machine. -/
private noncomputable def shapeIndexProgram :
    Program ShapeCode.ValidVertexExcisionInput ℕ
      ShapeCode.validVertexExcisionInputBitEncoding
      natBitEncoding where
  run input := input.removed.val
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input : ShapeCode.ValidVertexExcisionInput =>
        (input.code, input.removed.val))
      (function := fun input => input.removed.val)
      (raw :=
        (projectSecond ShapeCode.rawBackedBitEncoding
          natBitEncoding).outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : ShapeCode.ValidVertexExcisionInput =>
        (input.code, input.removed.val))
      (function := fun input => input.removed.val)
      (raw :=
        (projectSecond ShapeCode.rawBackedBitEncoding
          natBitEncoding).polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- Compose typed shape excision and opaque label erasure on a flat input.
The input list may have arbitrary length; the dependent-code transport below
uses only the length-matched subset. -/
private noncomputable def flatExciseProgram {α : Type}
    (encoding : BitEncoding α) :
    Program
      (ShapeCode.ValidVertexExcisionInput × List α)
      (ShapeCode × List α)
      (prodBitEncoding
        ShapeCode.validVertexExcisionInputBitEncoding
        (listBitEncoding encoding))
      (flatEncoding encoding) := by
  let getShapeInput :=
    projectFirst ShapeCode.validVertexExcisionInputBitEncoding
      (listBitEncoding encoding)
  let getLabels :=
    projectSecond ShapeCode.validVertexExcisionInputBitEncoding
      (listBitEncoding encoding)
  let getIndex := shapeIndexProgram.comp getShapeInput
  let eraseLabels :=
    (projectSecond
      (optionBitEncoding encoding)
      (listBitEncoding encoding)).comp
        ((selectEraseFramedList encoding).comp
          (getIndex.fanout getLabels))
  let exciseShape :=
    ShapeCode.exciseVertexProgramRawBacked.comp getShapeInput
  exact (exciseShape.fanout eraseLabels).transport
    (fun input =>
      (input.1.code.exciseVertex
          input.1.wellFormed input.1.removed,
        input.2.eraseIdx input.1.removed.val))
    (fun _ => rfl)

/-- Polynomial-time excision of a valid selected labelled vertex under the
decodable valid-input and raw-backed labelled-output encodings. -/
noncomputable def exciseConstantProgramRawBacked {α : Type}
    (encoding : BitEncoding α) :
    Program
      (ValidVertexExcisionInput α)
      (LabelledCode (fun _ => α))
      (validVertexExcisionInputBitEncoding encoding)
      (rawBackedBitEncoding (fun _ => encoding)) where
  run := exciseConstant
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input : ValidVertexExcisionInput α =>
        (input.shapeInput, List.ofFn input.code.signatureCode))
      (function := exciseConstant)
      (raw := (flatExciseProgram encoding).outputSize)
    · intro input
      rfl
    · intro input
      change (flatEncoding encoding).encode
          (input.code.shape.exciseVertex
              input.wellFormed input.removed,
            (List.ofFn input.code.signatureCode).eraseIdx
              input.removed.val) = _
      rw [← flat_exciseConstant]
      exact rawBacked_encode_eq_flat encoding _
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : ValidVertexExcisionInput α =>
        (input.shapeInput, List.ofFn input.code.signatureCode))
      (function := exciseConstant)
      (raw := (flatExciseProgram encoding).polytime)
    · intro input
      rfl
    · intro input
      change (flatEncoding encoding).encode
          (input.code.shape.exciseVertex
              input.wellFormed input.removed,
            (List.ofFn input.code.signatureCode).eraseIdx
              input.removed.val) = _
      rw [← flat_exciseConstant]
      exact rawBacked_encode_eq_flat encoding _

end Undec.Core.Holant.Diagram.LabelledCode
