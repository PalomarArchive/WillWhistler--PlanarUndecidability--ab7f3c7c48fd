module

public import Undec.Core.Holant.Diagram.CodeLabelledOrientedInsertionDependentMachine
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# A selected dependent-labelled host as a checked excision input

The public input word is a raw-backed labelled code followed by a binary
vertex index. The output word moves that index next to the shape and leaves
the framed vertex-label payload untouched. The proof fields are recovered by
the decoders and add no bytes.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- A well-formed dependent-labelled code with one selected vertex. -/
structure SelectedVertexDependent (SignatureCode : ℕ → Type) where
  code : LabelledCode SignatureCode
  wellFormed : code.shape.WellFormed
  vertex : Fin code.shape.vertexCount

/-- The input contains one raw-backed code word and one binary index. -/
noncomputable def selectedVertexDependentBitEncoding
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    BitEncoding (SelectedVertexDependent SignatureCode) := by
  classical
  let raw := prodBitEncoding
    (rawBackedBitEncoding signatureEncoding) natBitEncoding
  exact
    { encode request := raw.encode (request.code, request.vertex.val)
      decode bits := do
        let (code, index) ← raw.decode bits
        if hwell : code.shape.WellFormed then
          if hindex : index < code.shape.vertexCount then
            some ⟨code, hwell, ⟨index, hindex⟩⟩
          else none
        else none
      decode_encode request := by
        rcases request with ⟨code, hwell, vertex⟩
        simp [raw, hwell, vertex.isLt] }

/-- The same selected vertex, now packaged for dependent-label excision. -/
def SelectedVertexDependent.toValidExcision
    {SignatureCode : ℕ → Type}
    (request : SelectedVertexDependent SignatureCode) :
    ValidVertexExcisionInputDependent SignatureCode where
  code := request.code
  wellFormed := request.wellFormed
  removed := request.vertex

private abbrev payloadEncoding :
    BitEncoding (ShapeCode × List (List Bool)) :=
  wordFlatEncoding

private abbrev selectedPayloadEncoding :
    BitEncoding ((ShapeCode × List (List Bool)) × ℕ) :=
  prodBitEncoding payloadEncoding natBitEncoding

private abbrev routedPayloadEncoding :
    BitEncoding ((ShapeCode × ℕ) × List (List Bool)) :=
  prodBitEncoding
    (prodBitEncoding ShapeCode.rawBackedBitEncoding natBitEncoding)
    (listBitEncoding bitstringEncoding)

/-- Rearrange `((shape, labels), index)` to `((shape, index), labels)`. -/
private noncomputable def routeSelectedPayload :
    Program ((ShapeCode × List (List Bool)) × ℕ)
      ((ShapeCode × ℕ) × List (List Bool))
      selectedPayloadEncoding routedPayloadEncoding :=
  (associateLeftProduct
    ShapeCode.rawBackedBitEncoding natBitEncoding
    (listBitEncoding bitstringEncoding)).comp
    (((swapProduct
      (listBitEncoding bitstringEncoding) natBitEncoding).mapSecond
        ShapeCode.rawBackedBitEncoding).comp
      (associateRightProduct
        ShapeCode.rawBackedBitEncoding
        (listBitEncoding bitstringEncoding) natBitEncoding))

private theorem routeSelectedPayload_run
    (shape : ShapeCode) (labels : List (List Bool)) (index : ℕ) :
    routeSelectedPayload.run ((shape, labels), index) =
      ((shape, index), labels) := rfl

private def selectedPayload
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (request : SelectedVertexDependent SignatureCode) :
    (ShapeCode × List (List Bool)) × ℕ :=
  (wordFlat signatureEncoding request.code, request.vertex.val)

private theorem selectedPayload_encode
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (request : SelectedVertexDependent SignatureCode) :
    selectedPayloadEncoding.encode
        (selectedPayload signatureEncoding request) =
      (selectedVertexDependentBitEncoding
        signatureEncoding).encode request := by
  exact congrArg
    (fun bits : List Bool =>
      productFirstFrame bits ++
        natBitEncoding.encode request.vertex.val)
    (rawBacked_encode_eq_wordFlat signatureEncoding request.code)

private theorem routedPayload_encode
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (request : SelectedVertexDependent SignatureCode) :
    routedPayloadEncoding.encode
        (routeSelectedPayload.run
          (selectedPayload signatureEncoding request)) =
      (validVertexExcisionInputDependentBitEncoding
        signatureEncoding).encode request.toValidExcision := by
  rw [routeSelectedPayload_run, ← codeWords_validVertexExcisionInput_encode]
  rfl

/-- A standard polynomial-time TM2 repackages an encoded selected host
as the checked input of the dependent-label excision machine. -/
noncomputable def selectedHostExcisionProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program (SelectedVertexDependent SignatureCode)
      (ValidVertexExcisionInputDependent SignatureCode)
      (selectedVertexDependentBitEncoding signatureEncoding)
      (validVertexExcisionInputDependentBitEncoding
        signatureEncoding) where
  run := SelectedVertexDependent.toValidExcision
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := selectedPayload signatureEncoding)
      (function := SelectedVertexDependent.toValidExcision)
      (raw := routeSelectedPayload.outputSize)
    · exact selectedPayload_encode signatureEncoding
    · exact routedPayload_encode signatureEncoding
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := selectedPayload signatureEncoding)
      (function := SelectedVertexDependent.toValidExcision)
      (raw := routeSelectedPayload.polytime)
    · exact selectedPayload_encode signatureEncoding
    · exact routedPayload_encode signatureEncoding

end Undec.Core.Holant.Diagram.LabelledCode
