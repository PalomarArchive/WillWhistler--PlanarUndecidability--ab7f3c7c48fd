module

public import Undec.Core.Holant.Diagram.CodeLabelledSelectedHostMachine
public import Undec.Core.Holant.Diagram.RawGlueMachineFields
public import Undec.Core.Holant.Complexity.Structured.FramedListLookup

/-!
# Read insertion layout counts from a selected labelled host

The raw-backed shape contains the boundary count and arity table. The
selected vertex index follows the labelled-code word in binary. The two
field selectors below read only these shape fields, leaving the label
payload opaque.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

private abbrev rawPayloadEncoding :
    BitEncoding (RawShapeCode × List (List Bool)) :=
  prodBitEncoding RawShapeCode.bitEncoding
    (listBitEncoding bitstringEncoding)

private abbrev rawSelectedEncoding :
    BitEncoding ((RawShapeCode × List (List Bool)) × ℕ) :=
  prodBitEncoding rawPayloadEncoding natBitEncoding

private noncomputable def rawBoundaryCountProgram :
    Program ((RawShapeCode × List (List Bool)) × ℕ) ℕ
      rawSelectedEncoding natBitEncoding :=
  (RawShapeCode.scalarNaturalProgram 2).comp
    ((projectFirst RawShapeCode.bitEncoding
      (listBitEncoding bitstringEncoding)).comp
        (projectFirst rawPayloadEncoding natBitEncoding))

private theorem rawBoundaryCountProgram_run
    (shape : RawShapeCode) (labels : List (List Bool))
    (index : ℕ) :
    rawBoundaryCountProgram.run ((shape, labels), index) =
      shape.boundaryCount := by
  simp [rawBoundaryCountProgram, RawShapeCode.serialise]

private noncomputable def rawSelectedArityProgram :
    Program ((RawShapeCode × List (List Bool)) × ℕ) ℕ
      rawSelectedEncoding natBitEncoding := by
  let shapeIndex :=
    (projectFirst RawShapeCode.bitEncoding
      (listBitEncoding bitstringEncoding)).mapFirst
        natBitEncoding
  let arityRow :=
    (RawShapeCode.fixedNaturalRowProgram 6).mapFirst
      natBitEncoding
  let swap :=
    swapProduct (listBitEncoding natBitEncoding) natBitEncoding
  exact (selectFramedListGetD natBitEncoding 0).comp
    (swap.comp (arityRow.comp shapeIndex))

private theorem rawSelectedArityProgram_run
    (shape : RawShapeCode) (labels : List (List Bool))
    (index : ℕ) :
    rawSelectedArityProgram.run ((shape, labels), index) =
      shape.arity[index]?.getD 0 := by
  simp [rawSelectedArityProgram, RawShapeCode.serialise]

private noncomputable def rawLayoutCountsProgram :
    Program ((RawShapeCode × List (List Bool)) × ℕ)
      (ℕ × ℕ) rawSelectedEncoding
      (prodBitEncoding natBitEncoding natBitEncoding) :=
  rawBoundaryCountProgram.fanout rawSelectedArityProgram

private def rawSelectedPayload
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (request : SelectedVertexDependent SignatureCode) :
    (RawShapeCode × List (List Bool)) × ℕ :=
  ((RawShapeCode.ofShapeCode request.code.shape,
      encodedWords signatureEncoding request.code),
    request.vertex.val)

private theorem rawSelectedPayload_encode
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (request : SelectedVertexDependent SignatureCode) :
    rawSelectedEncoding.encode
        (rawSelectedPayload signatureEncoding request) =
      (selectedVertexDependentBitEncoding
        signatureEncoding).encode request := by
  rfl

private theorem rawLayoutCounts_eq
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (request : SelectedVertexDependent SignatureCode) :
    rawLayoutCountsProgram.run
        (rawSelectedPayload signatureEncoding request) =
      (request.code.shape.boundaryCount,
        request.code.shape.arity request.vertex) := by
  simp [rawLayoutCountsProgram, rawBoundaryCountProgram_run,
    rawSelectedArityProgram_run, rawSelectedPayload,
    RawShapeCode.ofShapeCode]

/-- A standard polynomial-time TM2 reads both layout counts required by
oriented insertion from the actual encoded selected host. -/
noncomputable def selectedLayoutCountsProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program (SelectedVertexDependent SignatureCode)
      (ℕ × ℕ)
      (selectedVertexDependentBitEncoding signatureEncoding)
      (prodBitEncoding natBitEncoding natBitEncoding) where
  run request :=
    (request.code.shape.boundaryCount,
      request.code.shape.arity request.vertex)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := rawSelectedPayload signatureEncoding)
      (function := fun request : SelectedVertexDependent SignatureCode =>
        (request.code.shape.boundaryCount,
          request.code.shape.arity request.vertex))
      (raw := rawLayoutCountsProgram.outputSize)
    · exact rawSelectedPayload_encode signatureEncoding
    · intro request
      exact congrArg _ (rawLayoutCounts_eq signatureEncoding request)
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := rawSelectedPayload signatureEncoding)
      (function := fun request : SelectedVertexDependent SignatureCode =>
        (request.code.shape.boundaryCount,
          request.code.shape.arity request.vertex))
      (raw := rawLayoutCountsProgram.polytime)
    · exact rawSelectedPayload_encode signatureEncoding
    · intro request
      exact congrArg _ (rawLayoutCounts_eq signatureEncoding request)

@[simp]
theorem selectedLayoutCountsProgramRawBacked_run
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (request : SelectedVertexDependent SignatureCode) :
    (selectedLayoutCountsProgramRawBacked signatureEncoding).run
      request =
      (request.code.shape.boundaryCount,
        request.code.shape.arity request.vertex) := rfl

end Undec.Core.Holant.Diagram.LabelledCode
