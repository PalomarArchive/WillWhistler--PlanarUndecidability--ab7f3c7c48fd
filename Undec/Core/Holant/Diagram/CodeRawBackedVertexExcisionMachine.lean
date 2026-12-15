module

public import Undec.Core.Holant.Diagram.CodeRawBackedVertexExcisionSize
public import Undec.Core.Holant.Diagram.RawVertexExcisionMachine
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# Typed vertex excision under the raw-backed encoding

The input packages a well-formed dependent shape and an in-range vertex.
Its exact bit encoding is the raw-backed shape word paired with the canonical
vertex index.  The raw machine computes the same output tables, and the
raw-backed dependent output encoding has exactly those bytes.  This file
therefore transports the complete raw finite TM2 to typed excision.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- Decodable encoding of a valid shape with one selected vertex.  The
encoder ignores proof fields; the decoder reconstructs them by validation. -/
noncomputable def validVertexExcisionInputBitEncoding :
    BitEncoding ValidVertexExcisionInput := by
  classical
  exact
    { encode input :=
        (prodBitEncoding rawBackedBitEncoding natBitEncoding).encode
          (input.code, input.removed.val)
      decode bits := do
        let (code, index) ←
          (prodBitEncoding rawBackedBitEncoding natBitEncoding).decode bits
        if hwell : code.WellFormed then
          if hindex : index < code.vertexCount then
            some
              { code := code
                wellFormed := hwell
                removed := ⟨index, hindex⟩ }
          else none
        else none
      decode_encode input := by
        rcases input with ⟨code, hwell, removed⟩
        simp [hwell, removed.isLt] }

/-- Exact raw input bytes for the chosen valid typed vertex. -/
theorem rawBacked_exciseVertex_input_encode
    (input : ValidVertexExcisionInput) :
    RawShapeCode.exciseVertexInputBitEncoding.encode
        (RawShapeCode.ofShapeCode input.code,
          input.removed.val) =
      validVertexExcisionInputBitEncoding.encode input := by
  rfl

/-- Exact output bytes under the raw-backed dependent shape encoding. -/
theorem rawBacked_exciseVertex_output_encode
    (input : ValidVertexExcisionInput) :
    RawShapeCode.bitEncoding.encode
        (RawShapeCode.exciseVertexFromInput
          (RawShapeCode.ofShapeCode input.code,
            input.removed.val)) =
      rawBackedBitEncoding.encode
        (input.code.exciseVertex input.wellFormed input.removed) := by
  rw [rawBackedBitEncoding_encode,
    RawShapeCode.ofShapeCode_exciseVertex]
  rfl

/-- Typed well-formed vertex excision has a concrete finite polynomial-time
TM2 under the decodable raw-backed input and output encodings. -/
theorem exciseVertex_polytime_rawBacked :
    Undec.Core.Holant.Complexity.PolytimeComputable
      validVertexExcisionInputBitEncoding rawBackedBitEncoding
      (fun input : ValidVertexExcisionInput =>
        input.code.exciseVertex input.wellFormed input.removed) := by
  exact Undec.Core.Holant.Complexity.PolytimeComputable.transport_encoding
    (inputMap := fun input : ValidVertexExcisionInput =>
      (RawShapeCode.ofShapeCode input.code, input.removed.val))
    (function := fun input : ValidVertexExcisionInput =>
      input.code.exciseVertex input.wellFormed input.removed)
    rawBacked_exciseVertex_input_encode
    rawBacked_exciseVertex_output_encode
    RawShapeCode.exciseVertex_polytime

/-- The same representation transport gives polynomial encoded-output
growth in the complete public input word. -/
theorem exciseVertex_polynomialOutputSize_rawBackedInput :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      validVertexExcisionInputBitEncoding rawBackedBitEncoding
      (fun input : ValidVertexExcisionInput =>
        input.code.exciseVertex input.wellFormed input.removed) := by
  exact Undec.Core.Holant.Complexity.PolynomialOutputSize.transport_encoding
    (inputMap := fun input : ValidVertexExcisionInput =>
      (RawShapeCode.ofShapeCode input.code, input.removed.val))
    (function := fun input : ValidVertexExcisionInput =>
      input.code.exciseVertex input.wellFormed input.removed)
    rawBacked_exciseVertex_input_encode
    rawBacked_exciseVertex_output_encode
    RawShapeCode.exciseVertex_polynomialOutputSize

/-- Proof-carrying typed excision program for the ordered gadget calculus. -/
noncomputable def exciseVertexProgramRawBacked :
    Undec.Core.Holant.Complexity.Structured.Program
      ValidVertexExcisionInput ShapeCode
      validVertexExcisionInputBitEncoding rawBackedBitEncoding where
  run input := input.code.exciseVertex input.wellFormed input.removed
  outputSize := exciseVertex_polynomialOutputSize_rawBackedInput
  polytime := exciseVertex_polytime_rawBacked

end Undec.Core.Holant.Diagram.ShapeCode
