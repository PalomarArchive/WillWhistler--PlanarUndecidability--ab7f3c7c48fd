module

public import Undec.Core.Holant.Diagram.CodeRawBackedSize
public import Undec.Core.Holant.Diagram.RawVertexExcisionCorrectness
public import Undec.Core.Holant.Diagram.RawVertexExcisionSize

/-!
# Typed vertex-excision size under raw-backed encoding

The raw operation and dependent operation have identical tables on valid
shape codes. The raw cubic output-size theorem therefore transfers to valid
dependent vertex excision, with a uniform bound in the shape's encoded length.
This module isolates output-size accounting. The finite TM2 and typed
raw-backed machine endpoints live in the separate machine modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- A valid dependent shape together with a vertex selected for excision. -/
structure ValidVertexExcisionInput where
  code : ShapeCode
  wellFormed : code.WellFormed
  removed : Fin code.vertexCount

/-- Valid dependent vertex excision has polynomial raw-backed output length,
uniformly in the shape and the selected vertex. -/
theorem exciseVertex_polynomialOutputSize_rawBacked :
    Undec.Core.Holant.Complexity.PolynomiallyBoundedBy
      (fun input : ValidVertexExcisionInput =>
        rawBackedBitEncoding.size
          (input.code.exciseVertex input.wellFormed input.removed))
      (fun input : ValidVertexExcisionInput =>
        rawBackedBitEncoding.size input.code) := by
  rcases RawShapeCode.exciseVertex_polynomialOutputSize with
    ⟨constant, exponent, hraw⟩
  refine ⟨constant * 5 ^ exponent, exponent, ?_⟩
  intro input
  rcases input with ⟨code, hwell, removed⟩
  let raw := RawShapeCode.ofShapeCode code
  let length := rawBackedBitEncoding.size code
  have hcount : code.vertexCount ≤ length := by
    have h :=
      (RawShapeCode.ofShapeCode_tablesWellSized code).vertexCount_le_bitSize
    change code.vertexCount ≤ length at h
    exact h
  have hindex : natBitEncoding.size removed.val ≤ length := by
    rw [natBitEncoding_size_eq_natSize]
    exact (natSize_le_self removed.val).trans
      ((Nat.le_of_lt removed.isLt).trans hcount)
  have hinput :
      RawShapeCode.exciseVertexInputBitEncoding.size
          (raw, removed.val) + 1 ≤
        5 * (length + 1) := by
    simp only [RawShapeCode.exciseVertexInputBitEncoding,
      prodBitEncoding_size]
    change 2 * length + 1 + natBitEncoding.size removed.val + 1 ≤
      5 * (length + 1)
    omega
  have houtput :
      rawBackedBitEncoding.size
          (code.exciseVertex hwell removed) =
        RawShapeCode.bitEncoding.size
          (RawShapeCode.exciseVertexFromInput (raw, removed.val)) := by
    change RawShapeCode.bitEncoding.size
        (RawShapeCode.ofShapeCode
          (code.exciseVertex hwell removed)) = _
    rw [RawShapeCode.ofShapeCode_exciseVertex]
    rfl
  calc
    rawBackedBitEncoding.size
        (code.exciseVertex hwell removed) =
          RawShapeCode.bitEncoding.size
            (RawShapeCode.exciseVertexFromInput (raw, removed.val)) :=
      houtput
    _ ≤ constant *
          (RawShapeCode.exciseVertexInputBitEncoding.size
            (raw, removed.val) + 1) ^ exponent :=
      hraw (raw, removed.val)
    _ ≤ constant * (5 * (length + 1)) ^ exponent := by
      gcongr
    _ = (constant * 5 ^ exponent) *
          (rawBackedBitEncoding.size code + 1) ^ exponent := by
      simp [length, mul_pow, Nat.mul_assoc]

/-- The same valid-excision size bound holds for the original dependent-field
shape encoding. -/
theorem exciseVertex_polynomialOutputSize_direct :
    Undec.Core.Holant.Complexity.PolynomiallyBoundedBy
      (fun input : ValidVertexExcisionInput =>
        bitEncoding.size
          (input.code.exciseVertex input.wellFormed input.removed))
      (fun input : ValidVertexExcisionInput =>
        bitEncoding.size input.code) := by
  have houtput : Undec.Core.Holant.Complexity.PolynomiallyBoundedBy
      (fun input : ValidVertexExcisionInput =>
        bitEncoding.size
          (input.code.exciseVertex input.wellFormed input.removed))
      (fun input : ValidVertexExcisionInput =>
        rawBackedBitEncoding.size
          (input.code.exciseVertex input.wellFormed input.removed)) :=
    ⟨125000, 3, fun input =>
      direct_size_le_rawBacked_cubic
        (input.code.exciseVertex input.wellFormed input.removed)⟩
  have hinput : Undec.Core.Holant.Complexity.PolynomiallyBoundedBy
      (fun input : ValidVertexExcisionInput =>
        rawBackedBitEncoding.size input.code)
      (fun input : ValidVertexExcisionInput =>
        bitEncoding.size input.code) :=
    ⟨1000, 3, fun input =>
      rawBacked_size_le_direct_cubic input.code⟩
  exact
    (houtput.trans exciseVertex_polynomialOutputSize_rawBacked).trans
      hinput

end Undec.Core.Holant.Diagram.ShapeCode
