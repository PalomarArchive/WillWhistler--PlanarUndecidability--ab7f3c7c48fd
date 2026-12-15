module

public import Undec.Core.Holant.Diagram.CodeRawBackedSize
public import Undec.Core.Holant.Diagram.RawGlueFoldCorrectness
public import Undec.Core.Holant.Diagram.RawGlueFoldSize

/-!
# Typed interface-fold size under raw-backed encoding

The complete raw interface fold has one polynomial size bound independent of
the number of glued pairs. Literal raw/dependent equality transfers that
bound to proof-carrying typed interface codes. This does not assert a TM2
machine for the fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- A valid interface code with its outer and paired-port counts bundled
for uniform size statements. -/
structure ValidInterfaceGlueInput where
  outer : ℕ
  arity : ℕ
  input : InterfaceCode outer arity

/-- The complete typed interface fold has polynomial raw-backed output
length in the original shape's raw-backed length. -/
theorem glueInterface_polynomialOutputSize_rawBacked :
    Undec.Core.Holant.Complexity.PolynomiallyBoundedBy
      (fun entry : ValidInterfaceGlueInput =>
        rawBackedBitEncoding.size entry.input.glueInterface)
      (fun entry : ValidInterfaceGlueInput =>
        rawBackedBitEncoding.size entry.input.code) := by
  rcases RawShapeCode.glueInterface_polynomialOutputSize with
    ⟨constant, exponent, hraw⟩
  refine ⟨constant * 6 ^ exponent, exponent, ?_⟩
  rintro ⟨outer, arity, input⟩
  let raw := RawShapeCode.ofShapeCode input.code
  let length := rawBackedBitEncoding.size input.code
  have hboundary : input.code.boundaryCount ≤ length := by
    have h :=
      (RawShapeCode.ofShapeCode_tablesWellSized
        input.code).boundaryCount_le_bitSize
    change input.code.boundaryCount ≤ length at h
    exact h
  have houter : natBitEncoding.size outer ≤ length := by
    rw [natBitEncoding_size_eq_natSize]
    have hcount : outer ≤ input.code.boundaryCount := by
      rw [input.boundaryCount_eq]
      unfold interfaceBoundaryCount
      omega
    exact (natSize_le_self outer).trans (hcount.trans hboundary)
  have harity : natBitEncoding.size arity ≤ length := by
    rw [natBitEncoding_size_eq_natSize]
    have hcount : arity ≤ input.code.boundaryCount := by
      rw [input.boundaryCount_eq]
      unfold interfaceBoundaryCount
      omega
    exact (natSize_le_self arity).trans (hcount.trans hboundary)
  have hinput :
      RawShapeCode.glueInterfaceInputBitEncoding.size
          (raw, (outer, arity)) + 1 ≤
        6 * (length + 1) := by
    simp only [RawShapeCode.glueInterfaceInputBitEncoding,
      prodBitEncoding_size]
    change 2 * length + 1 +
      (2 * natBitEncoding.size outer + 1 +
        natBitEncoding.size arity) + 1 ≤
          6 * (length + 1)
    omega
  have houtput :
      rawBackedBitEncoding.size input.glueInterface =
        RawShapeCode.bitEncoding.size
          (RawShapeCode.glueInterfaceFromInput
            (raw, (outer, arity))) := by
    change RawShapeCode.bitEncoding.size
      (RawShapeCode.ofShapeCode input.glueInterface) = _
    rw [← RawShapeCode.glueInterface_ofShapeCode outer arity input]
    rfl
  calc
    rawBackedBitEncoding.size input.glueInterface =
        RawShapeCode.bitEncoding.size
          (RawShapeCode.glueInterfaceFromInput
            (raw, (outer, arity))) := houtput
    _ ≤ constant *
          (RawShapeCode.glueInterfaceInputBitEncoding.size
            (raw, (outer, arity)) + 1) ^ exponent :=
      hraw (raw, (outer, arity))
    _ ≤ constant * (6 * (length + 1)) ^ exponent := by
      gcongr
    _ = (constant * 6 ^ exponent) *
          (rawBackedBitEncoding.size input.code + 1) ^ exponent := by
      simp [length, mul_pow, Nat.mul_assoc]

/-- The same complete-fold bound holds for the original direct dependent
shape encoding. -/
theorem glueInterface_polynomialOutputSize_direct :
    Undec.Core.Holant.Complexity.PolynomiallyBoundedBy
      (fun entry : ValidInterfaceGlueInput =>
        bitEncoding.size entry.input.glueInterface)
      (fun entry : ValidInterfaceGlueInput =>
        bitEncoding.size entry.input.code) := by
  have houtput : Undec.Core.Holant.Complexity.PolynomiallyBoundedBy
      (fun entry : ValidInterfaceGlueInput =>
        bitEncoding.size entry.input.glueInterface)
      (fun entry : ValidInterfaceGlueInput =>
        rawBackedBitEncoding.size entry.input.glueInterface) :=
    ⟨125000, 3, fun entry =>
      direct_size_le_rawBacked_cubic entry.input.glueInterface⟩
  have hinput : Undec.Core.Holant.Complexity.PolynomiallyBoundedBy
      (fun entry : ValidInterfaceGlueInput =>
        rawBackedBitEncoding.size entry.input.code)
      (fun entry : ValidInterfaceGlueInput =>
        bitEncoding.size entry.input.code) :=
    ⟨1000, 3, fun entry =>
      rawBacked_size_le_direct_cubic entry.input.code⟩
  exact
    (houtput.trans glueInterface_polynomialOutputSize_rawBacked).trans
      hinput

end Undec.Core.Holant.Diagram.ShapeCode
