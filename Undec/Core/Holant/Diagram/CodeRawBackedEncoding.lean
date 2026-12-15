module

public import Undec.Core.Holant.Diagram.RawOperations
public import Undec.Core.Holant.Diagram.RawDisjointComplexity
public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.Structured.Definition

/-!
# Raw-backed encoding and machine for typed disjoint union

The proof-free raw table encoding is also a decodable representation of
every dependent `ShapeCode`: serialising a typed code always passes the
first-stage table checks, and parsing those tables recovers the code.
Under this representation, the complete raw disjoint-union machine computes
typed `ShapeCode.disjointUnion` with literally the same input and output bits.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- An alternative complete encoding of dependent numeric shapes whose
bitstring is exactly the proof-free nested-table representation. -/
def rawBackedBitEncoding : BitEncoding ShapeCode where
  encode code :=
    RawShapeCode.bitEncoding.encode (RawShapeCode.ofShapeCode code)
  decode bits :=
    RawShapeCode.bitEncoding.decode bits >>= fun raw =>
      if h : raw.TablesWellSized then some (raw.toShapeCode h) else none
  decode_encode code := by
    rw [RawShapeCode.bitEncoding.decode_encode]
    change (if h : (RawShapeCode.ofShapeCode code).TablesWellSized then
      some ((RawShapeCode.ofShapeCode code).toShapeCode h) else none) = some code
    rw [dite_eq_left (RawShapeCode.ofShapeCode_tablesWellSized code),
      RawShapeCode.toShapeCode_ofShapeCode]

@[simp]
theorem rawBackedBitEncoding_encode (code : ShapeCode) :
    rawBackedBitEncoding.encode code =
      RawShapeCode.bitEncoding.encode
        (RawShapeCode.ofShapeCode code) :=
  rfl

/-- Typed and raw disjoint-union inputs have identical serialized words. -/
theorem rawBacked_disjointUnion_input_encode
    (input : ShapeCode × ShapeCode) :
    RawShapeCode.disjointUnionInputBitEncoding.encode
        (RawShapeCode.ofShapeCode input.1,
          RawShapeCode.ofShapeCode input.2) =
      (prodBitEncoding rawBackedBitEncoding rawBackedBitEncoding).encode
        input := by
  rcases input with ⟨first, second⟩
  rfl

/-- The raw disjoint-union output is exactly the typed result's raw-backed
encoding, with no representation change. -/
theorem rawBacked_disjointUnion_output_encode
    (input : ShapeCode × ShapeCode) :
    RawShapeCode.bitEncoding.encode
        (RawShapeCode.disjointUnionFromInput
          (RawShapeCode.ofShapeCode input.1,
            RawShapeCode.ofShapeCode input.2)) =
      rawBackedBitEncoding.encode
        (input.1.disjointUnion input.2) := by
  rcases input with ⟨first, second⟩
  simp only [RawShapeCode.disjointUnionFromInput,
    rawBackedBitEncoding_encode,
    RawShapeCode.ofShapeCode_disjointUnion]

/-- Concrete polynomial-time TM2 endpoint for dependent shape-code
disjoint union under its raw-backed decodable encoding. -/
theorem disjointUnion_polytime_rawBacked :
    Undec.Core.Holant.Complexity.PolytimeComputable
      (prodBitEncoding rawBackedBitEncoding rawBackedBitEncoding)
      rawBackedBitEncoding
      (fun input : ShapeCode × ShapeCode =>
        input.1.disjointUnion input.2) := by
  exact Undec.Core.Holant.Complexity.PolytimeComputable.transport_encoding
    (inputMap := fun input : ShapeCode × ShapeCode =>
      (RawShapeCode.ofShapeCode input.1,
        RawShapeCode.ofShapeCode input.2))
    (function := fun input : ShapeCode × ShapeCode =>
      input.1.disjointUnion input.2)
    rawBacked_disjointUnion_input_encode
    rawBacked_disjointUnion_output_encode
    RawShapeCode.disjointUnion_polytime

theorem disjointUnion_polynomialOutputSize_rawBacked :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      (prodBitEncoding rawBackedBitEncoding rawBackedBitEncoding)
      rawBackedBitEncoding
      (fun input : ShapeCode × ShapeCode =>
        input.1.disjointUnion input.2) := by
  exact Undec.Core.Holant.Complexity.PolynomialOutputSize.transport_encoding
    (inputMap := fun input : ShapeCode × ShapeCode =>
      (RawShapeCode.ofShapeCode input.1,
        RawShapeCode.ofShapeCode input.2))
    (function := fun input : ShapeCode × ShapeCode =>
      input.1.disjointUnion input.2)
    rawBacked_disjointUnion_input_encode
    rawBacked_disjointUnion_output_encode
    RawShapeCode.disjointUnion_polynomialOutputSize

noncomputable def disjointUnionProgramRawBacked :
    Undec.Core.Holant.Complexity.Structured.Program
      (ShapeCode × ShapeCode) ShapeCode
      (prodBitEncoding rawBackedBitEncoding rawBackedBitEncoding)
      rawBackedBitEncoding where
  run input := input.1.disjointUnion input.2
  outputSize := disjointUnion_polynomialOutputSize_rawBacked
  polytime := disjointUnion_polytime_rawBacked

end Undec.Core.Holant.Diagram.ShapeCode
