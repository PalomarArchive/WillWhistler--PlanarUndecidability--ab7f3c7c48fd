module

public import Undec.Core.Holant.Diagram.CodeLabelledEncoding
public import Undec.Core.Holant.Complexity.SizeRelation

/-!
# Size bounds for labelled numeric shapes

For a fixed finite palette, every vertex-label code has a uniform size
bound. The shape encoding already pays for every vertex, so adding those
bounded labels increases encoded length only linearly. The statements here
are generic over the label types and their arity-dependent encodings.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

/-- A labelled encoding contains its complete shape encoding. -/
theorem shape_bitEncoding_size_le
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    ShapeCode.bitEncoding.size code.shape ≤
      (bitEncoding signatureEncoding).size code := by
  rw [bitEncoding_size]
  omega

/-- Uniformly bounded vertex-label codes give a linear bit-size bound in
the encoded shape length. -/
theorem bitEncoding_size_le_linear_shape
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) (labelBound : ℕ)
    (hlabels : ∀ vertex : Fin code.shape.vertexCount,
      (signatureEncoding (code.shape.arity vertex)).size
        (code.signatureCode vertex) ≤ labelBound) :
    (bitEncoding signatureEncoding).size code ≤
      (2 * labelBound + 5) *
        (ShapeCode.bitEncoding.size code.shape + 1) := by
  have htable := finitePiBitEncoding_size_le
    (fun vertex : Fin code.shape.vertexCount =>
      signatureEncoding (code.shape.arity vertex))
    code.signatureCode labelBound hlabels
  have hvertex :=
    ShapeCode.tableItemCount_le_bitEncoding_size code.shape
  have hvertexCount : code.shape.vertexCount ≤
      ShapeCode.bitEncoding.size code.shape := by omega
  have hvertexMul := Nat.mul_le_mul_right
    (labelBound + 1) hvertexCount
  rw [bitEncoding_size]
  nlinarith

/-- To certify polynomial encoded output size for a fixed-palette code
operation, it suffices to bound the output shape polynomially and the size
of each output vertex label uniformly. -/
theorem polynomialOutputSize_of_shapeBound
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (run : LabelledCode SignatureCode → LabelledCode SignatureCode)
    (labelBound : ℕ)
    (hlabels : ∀ (input : LabelledCode SignatureCode)
      (vertex : Fin (run input).shape.vertexCount),
      (signatureEncoding ((run input).shape.arity vertex)).size
        ((run input).signatureCode vertex) ≤ labelBound)
    (hshape : Undec.Core.Holant.Complexity.PolynomiallyBoundedBy
      (fun input => ShapeCode.bitEncoding.size (run input).shape)
      (fun input => ShapeCode.bitEncoding.size input.shape)) :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      (bitEncoding signatureEncoding)
      (bitEncoding signatureEncoding) run := by
  have hlinear : Undec.Core.Holant.Complexity.PolynomiallyBoundedBy
      (fun input => (bitEncoding signatureEncoding).size (run input))
      (fun input => ShapeCode.bitEncoding.size (run input).shape) := by
    refine ⟨2 * labelBound + 5, 1, ?_⟩
    intro input
    simpa only [pow_one] using
      bitEncoding_size_le_linear_shape signatureEncoding
        (run input) labelBound (hlabels input)
  apply (hlinear.trans hshape).monoInput
  intro input
  exact shape_bitEncoding_size_le signatureEncoding input

end Undec.Core.Holant.Diagram.LabelledCode
