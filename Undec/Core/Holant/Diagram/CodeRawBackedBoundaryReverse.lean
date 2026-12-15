module

public import Undec.Core.Holant.Diagram.CodeRawBackedEncoding
public import Undec.Core.Holant.Diagram.RawBoundaryReverseComplexity
public import Undec.Core.Holant.Diagram.RawBoundaryReverseCorrectness
public import Undec.Core.Holant.Diagram.RawBoundaryReverseSize

/-!
# Typed boundary reversal under the raw-backed encoding

The complete raw boundary-reversal TM2 also computes the dependent
`ShapeCode.reverseBoundary`: raw serialization commutes literally with that
operation, and the raw-backed encoding uses exactly those serialized bits.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- The typed input has exactly the raw machine's input word. -/
theorem rawBacked_reverseBoundary_input_encode (code : ShapeCode) :
    RawShapeCode.bitEncoding.encode (RawShapeCode.ofShapeCode code) =
      rawBackedBitEncoding.encode code :=
  rfl

/-- The raw machine's output word is exactly the raw-backed encoding of
dependent boundary reversal. -/
theorem rawBacked_reverseBoundary_output_encode (code : ShapeCode) :
    RawShapeCode.bitEncoding.encode
        (RawShapeCode.ofShapeCode code).reverseBoundary =
      rawBackedBitEncoding.encode code.reverseBoundary := by
  rw [← RawShapeCode.ofShapeCode_reverseBoundary]
  rfl

/-- Concrete polynomial-time TM2 for reversing the boundary of a typed
shape, including arbitrary malformed shapes. -/
theorem reverseBoundary_polytime_rawBacked :
    Undec.Core.Holant.Complexity.PolytimeComputable
      rawBackedBitEncoding rawBackedBitEncoding
      reverseBoundary := by
  exact Undec.Core.Holant.Complexity.PolytimeComputable.transport_encoding
    (inputMap := RawShapeCode.ofShapeCode)
    (function := reverseBoundary)
    rawBacked_reverseBoundary_input_encode
    rawBacked_reverseBoundary_output_encode
    RawShapeCode.reverseBoundary_polytime

theorem reverseBoundary_polynomialOutputSize_rawBacked :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      rawBackedBitEncoding rawBackedBitEncoding
      reverseBoundary := by
  exact Undec.Core.Holant.Complexity.PolynomialOutputSize.transport_encoding
    (inputMap := RawShapeCode.ofShapeCode)
    (function := reverseBoundary)
    rawBacked_reverseBoundary_input_encode
    rawBacked_reverseBoundary_output_encode
    RawShapeCode.reverseBoundary_polynomialOutputSize

noncomputable def reverseBoundaryProgramRawBacked :
    Undec.Core.Holant.Complexity.Structured.Program
      ShapeCode ShapeCode
      rawBackedBitEncoding rawBackedBitEncoding where
  run := reverseBoundary
  outputSize := reverseBoundary_polynomialOutputSize_rawBacked
  polytime := reverseBoundary_polytime_rawBacked

end Undec.Core.Holant.Diagram.ShapeCode
