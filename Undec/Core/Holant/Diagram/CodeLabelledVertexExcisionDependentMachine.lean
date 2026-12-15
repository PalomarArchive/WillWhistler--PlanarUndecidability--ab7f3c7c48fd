module

public import Undec.Core.Holant.Diagram.CodeLabelledWordEncoding
public import Undec.Core.Holant.Diagram.CodeLabelledVertexExcisionMachine

/-!
# Vertex excision with arity-dependent vertex labels

The selected vertex and its label are removed together. Surviving vertices
retain their arities, so a finite machine can erase the selected framed
label word without decoding any signature code.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

-- The dependent decoder below elaborates a nested proof-carrying sigma.
set_option maxHeartbeats 800000

/-- A valid dependent labelled shape with one selected vertex. -/
structure ValidVertexExcisionInputDependent
    (SignatureCode : ℕ → Type) where
  code : LabelledCode SignatureCode
  wellFormed : code.shape.WellFormed
  removed : Fin code.shape.vertexCount

/-- The proof-carrying shape and selected index, without vertex labels. -/
def ValidVertexExcisionInputDependent.shapeInput
    {SignatureCode : ℕ → Type}
    (input : ValidVertexExcisionInputDependent SignatureCode) :
    ShapeCode.ValidVertexExcisionInput where
  code := input.code.shape
  wellFormed := input.wellFormed
  removed := input.removed

private abbrev DependentExcisionFields
    (SignatureCode : ℕ → Type) :=
  Σ shapeInput : ShapeCode.ValidVertexExcisionInput,
    (vertex : Fin shapeInput.code.vertexCount) →
      SignatureCode (shapeInput.code.arity vertex)

private def toDependentExcisionFields
    {SignatureCode : ℕ → Type}
    (input : ValidVertexExcisionInputDependent SignatureCode) :
    DependentExcisionFields SignatureCode :=
  ⟨input.shapeInput, input.code.signatureCode⟩

private def fromDependentExcisionFields
    {SignatureCode : ℕ → Type}
    (fields : DependentExcisionFields SignatureCode) :
    ValidVertexExcisionInputDependent SignatureCode where
  code := ⟨fields.1.code, fields.2⟩
  wellFormed := fields.1.wellFormed
  removed := fields.1.removed

private theorem from_toDependentExcisionFields
    {SignatureCode : ℕ → Type}
    (input : ValidVertexExcisionInputDependent SignatureCode) :
    fromDependentExcisionFields
      (toDependentExcisionFields input) = input := by
  rcases input with ⟨⟨shape, labels⟩, hwell, removed⟩
  rfl

/-- A decodable input encoding: valid shape and selected vertex, followed
by the arity-dependent finite table of vertex labels. -/
@[no_expose]
noncomputable def validVertexExcisionInputDependentBitEncoding
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    BitEncoding (ValidVertexExcisionInputDependent SignatureCode) := by
  let fieldsEncoding :
      BitEncoding (DependentExcisionFields SignatureCode) :=
    sigmaBitEncoding ShapeCode.validVertexExcisionInputBitEncoding
      (fun shapeInput => finitePiBitEncoding
        (fun vertex =>
          signatureEncoding (shapeInput.code.arity vertex)))
  exact
    { encode input :=
        fieldsEncoding.encode (toDependentExcisionFields input)
      decode bits :=
        fromDependentExcisionFields <$> fieldsEncoding.decode bits
      decode_encode input := by
        rw [fieldsEncoding.decode_encode]
        simp [from_toDependentExcisionFields] }

/-- View the selected dependent code as a selected opaque-word code. -/
def ValidVertexExcisionInputDependent.codeWords
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidVertexExcisionInputDependent SignatureCode) :
    ValidVertexExcisionInput (List Bool) where
  code := LabelledCode.codeWords signatureEncoding input.code
  wellFormed := input.wellFormed
  removed := input.removed

/-- The dependent valid-input encoder and the opaque-word valid-input
encoder produce exactly the same bitstring. -/
theorem codeWords_validVertexExcisionInput_encode
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidVertexExcisionInputDependent SignatureCode) :
    (validVertexExcisionInputBitEncoding bitstringEncoding).encode
        (input.codeWords signatureEncoding) =
      (validVertexExcisionInputDependentBitEncoding
        signatureEncoding).encode input := by
  rfl

/-- Erase the selected vertex and retain the dependent labels of the
surviving vertices in their canonical order. -/
noncomputable def exciseDependent
    {SignatureCode : ℕ → Type}
    (input : ValidVertexExcisionInputDependent SignatureCode) :
    LabelledCode SignatureCode where
  shape := input.code.shape.exciseVertex
    input.wellFormed input.removed
  signatureCode := fun vertex =>
    cast (congrArg SignatureCode
      (input.code.shape.exciseVertex_arity
        input.wellFormed input.removed vertex).symm)
      (input.code.signatureCode
        (((input.code.shape.survivingVertexEquiv input.removed).symm
          vertex).val))

theorem exciseDependent_wellFormed
    {SignatureCode : ℕ → Type}
    (input : ValidVertexExcisionInputDependent SignatureCode) :
    (exciseDependent input).shape.WellFormed :=
  input.code.shape.exciseVertex_wellFormed
    input.wellFormed input.removed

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

/-- Opaque-word conversion commutes with selected-vertex excision. -/
theorem codeWords_exciseDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidVertexExcisionInputDependent SignatureCode) :
    LabelledCode.codeWords signatureEncoding (exciseDependent input) =
      exciseConstant (input.codeWords signatureEncoding) := by
  simp only [LabelledCode.codeWords, exciseDependent,
    exciseConstant, LabelledCode.mk.injEq]
  constructor
  · trivial
  · apply heq_of_eq
    funext vertex
    exact encode_cast signatureEncoding
      (input.code.shape.exciseVertex_arity
        input.wellFormed input.removed vertex)
      (input.code.signatureCode
        (((input.code.shape.survivingVertexEquiv input.removed).symm
          vertex).val))

/-- Standard two-tape polynomial-time excision for any arity-dependent
signature-code family and its finite bit encoders. -/
noncomputable def exciseDependentProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program
      (ValidVertexExcisionInputDependent SignatureCode)
      (LabelledCode SignatureCode)
      (validVertexExcisionInputDependentBitEncoding
        signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) where
  run := exciseDependent
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := ValidVertexExcisionInputDependent.codeWords
        signatureEncoding)
      (function := exciseDependent)
      (raw := (exciseConstantProgramRawBacked
        bitstringEncoding).outputSize)
    · exact codeWords_validVertexExcisionInput_encode
        signatureEncoding
    · intro input
      change
        (rawBackedBitEncoding (fun _ => bitstringEncoding)).encode
          (exciseConstant (input.codeWords signatureEncoding)) =
        (rawBackedBitEncoding signatureEncoding).encode
          (exciseDependent input)
      rw [← codeWords_exciseDependent]
      exact rawBacked_encode_eq_codeWords signatureEncoding _
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := ValidVertexExcisionInputDependent.codeWords
        signatureEncoding)
      (function := exciseDependent)
      (raw := (exciseConstantProgramRawBacked
        bitstringEncoding).polytime)
    · exact codeWords_validVertexExcisionInput_encode
        signatureEncoding
    · intro input
      change
        (rawBackedBitEncoding (fun _ => bitstringEncoding)).encode
          (exciseConstant (input.codeWords signatureEncoding)) =
        (rawBackedBitEncoding signatureEncoding).encode
          (exciseDependent input)
      rw [← codeWords_exciseDependent]
      exact rawBacked_encode_eq_codeWords signatureEncoding _

end Undec.Core.Holant.Diagram.LabelledCode
