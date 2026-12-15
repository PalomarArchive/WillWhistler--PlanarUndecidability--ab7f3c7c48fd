module

public import Undec.Core.Holant.Diagram.CodeLabelledWordEncoding
public import Undec.Core.Holant.Diagram.CodeLabelledGlueFoldMachine

/-!
# Interface gluing with arity-dependent vertex labels

The complete fold removes paired boundary flags but preserves all vertex
indices and arities. Its finite two-tape shape machine can therefore carry
the existing framed label words without inspecting or decoding them.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

-- The input encoder decodes a nested dependent table and a certified shape.
set_option maxHeartbeats 800000

/-- A certified interface shape with one arity-dependent label per vertex. -/
structure ValidInterfaceGlueInputDependent
    (SignatureCode : ℕ → Type) where
  shapeInput : ShapeCode.ValidInterfaceGlueInput
  signatureCode :
    (vertex : Fin shapeInput.input.code.vertexCount) →
      SignatureCode (shapeInput.input.code.arity vertex)

private abbrev DependentGlueFields
    (SignatureCode : ℕ → Type) :=
  Σ shapeInput : ShapeCode.ValidInterfaceGlueInput,
    (vertex : Fin shapeInput.input.code.vertexCount) →
      SignatureCode (shapeInput.input.code.arity vertex)

private def toDependentGlueFields
    {SignatureCode : ℕ → Type}
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    DependentGlueFields SignatureCode :=
  ⟨input.shapeInput, input.signatureCode⟩

private def fromDependentGlueFields
    {SignatureCode : ℕ → Type}
    (fields : DependentGlueFields SignatureCode) :
    ValidInterfaceGlueInputDependent SignatureCode where
  shapeInput := fields.1
  signatureCode := fields.2

private theorem from_toDependentGlueFields
    {SignatureCode : ℕ → Type}
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    fromDependentGlueFields (toDependentGlueFields input) = input := by
  cases input
  rfl

/-- Decodable certified fold input under the same shape and framed-label
bytes used by the fixed-type opaque-word fold machine. -/
@[no_expose]
noncomputable def validInterfaceGlueInputDependentBitEncoding
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    BitEncoding (ValidInterfaceGlueInputDependent SignatureCode) := by
  let fieldsEncoding : BitEncoding (DependentGlueFields SignatureCode) :=
    sigmaBitEncoding ShapeCode.validInterfaceGlueInputBitEncoding
      (fun shapeInput => finitePiBitEncoding
        (fun vertex =>
          signatureEncoding
            (shapeInput.input.code.arity vertex)))
  exact
    { encode input :=
        fieldsEncoding.encode (toDependentGlueFields input)
      decode bits :=
        fromDependentGlueFields <$> fieldsEncoding.decode bits
      decode_encode input := by
        rw [fieldsEncoding.decode_encode]
        simp [from_toDependentGlueFields] }

/-- Treat the dependent labels as already-encoded opaque words. -/
def ValidInterfaceGlueInputDependent.codeWords
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    ValidInterfaceGlueInput (List Bool) where
  shapeInput := input.shapeInput
  signatureCode vertex :=
    (signatureEncoding
      (input.shapeInput.input.code.arity vertex)).encode
        (input.signatureCode vertex)

/-- Both certified input types serialize to the identical shape and label
word list. -/
theorem codeWords_validInterfaceGlueInput_encode
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    (validInterfaceGlueInputBitEncoding bitstringEncoding).encode
        (input.codeWords signatureEncoding) =
      (validInterfaceGlueInputDependentBitEncoding
        signatureEncoding).encode input := by
  rfl

/-- Close the complete interface and retain each dependent vertex label. -/
def glueInterfaceDependent
    {SignatureCode : ℕ → Type}
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    LabelledCode SignatureCode where
  shape := input.shapeInput.input.glueInterface
  signatureCode := fun vertex =>
    cast (congrArg SignatureCode
      (input.shapeInput.input.glueInterface_arity vertex).symm)
      (input.signatureCode
        (Fin.cast
          input.shapeInput.input.glueInterface_vertexCount vertex))

theorem glueInterfaceDependent_wellFormed
    {SignatureCode : ℕ → Type}
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    (glueInterfaceDependent input).shape.WellFormed :=
  input.shapeInput.input.glueInterface_wellFormed

private theorem encode_cast
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    {sourceArity targetArity : ℕ}
    (harity : targetArity = sourceArity)
    (label : SignatureCode sourceArity) :
    (signatureEncoding targetArity).encode
      (cast (congrArg SignatureCode harity.symm) label) =
        (signatureEncoding sourceArity).encode label := by
  cases harity
  rfl

/-- Encoding labels as opaque words commutes with the complete fold. -/
theorem codeWords_glueInterfaceDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    LabelledCode.codeWords signatureEncoding
        (glueInterfaceDependent input) =
      glueInterfaceConstant (input.codeWords signatureEncoding) := by
  simp only [LabelledCode.codeWords, glueInterfaceDependent,
    glueInterfaceConstant, LabelledCode.mk.injEq]
  constructor
  · trivial
  · apply heq_of_eq
    funext vertex
    exact encode_cast signatureEncoding
      (input.shapeInput.input.glueInterface_arity vertex)
      (input.signatureCode
        (Fin.cast
          input.shapeInput.input.glueInterface_vertexCount vertex))

/-- Standard two-tape polynomial-time complete interface fold under any
arity-dependent signature-code family and its finite bit encoders. -/
noncomputable def glueInterfaceDependentProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program
      (ValidInterfaceGlueInputDependent SignatureCode)
      (LabelledCode SignatureCode)
      (validInterfaceGlueInputDependentBitEncoding
        signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) where
  run := glueInterfaceDependent
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := ValidInterfaceGlueInputDependent.codeWords
        signatureEncoding)
      (function := glueInterfaceDependent)
      (raw := (glueInterfaceConstantProgramRawBacked
        bitstringEncoding).outputSize)
    · exact codeWords_validInterfaceGlueInput_encode
        signatureEncoding
    · intro input
      change
        (rawBackedBitEncoding (fun _ => bitstringEncoding)).encode
          (glueInterfaceConstant
            (input.codeWords signatureEncoding)) =
        (rawBackedBitEncoding signatureEncoding).encode
          (glueInterfaceDependent input)
      rw [← codeWords_glueInterfaceDependent]
      exact rawBacked_encode_eq_codeWords signatureEncoding _
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := ValidInterfaceGlueInputDependent.codeWords
        signatureEncoding)
      (function := glueInterfaceDependent)
      (raw := (glueInterfaceConstantProgramRawBacked
        bitstringEncoding).polytime)
    · exact codeWords_validInterfaceGlueInput_encode
        signatureEncoding
    · intro input
      change
        (rawBackedBitEncoding (fun _ => bitstringEncoding)).encode
          (glueInterfaceConstant
            (input.codeWords signatureEncoding)) =
        (rawBackedBitEncoding signatureEncoding).encode
          (glueInterfaceDependent input)
      rw [← codeWords_glueInterfaceDependent]
      exact rawBacked_encode_eq_codeWords signatureEncoding _

end Undec.Core.Holant.Diagram.LabelledCode
