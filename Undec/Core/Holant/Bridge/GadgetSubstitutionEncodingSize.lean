module

public import Undec.Core.Holant.Bridge.GadgetSubstitutionResources
public import Undec.Core.Holant.Diagram.CodeLabelledRawBackedEncoding

/-!
# Encoded shape-size bounds for repeated substitution

The circle counter is binary. Its numerical value can be exponentially
larger than its word, so output-size accounting keeps its bit length
separate from the ordinary shape tables.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Encoding
open Undec.Core.Holant.Complexity

/-- Adding `increment` to a natural increases its canonical binary word
by at most `increment` bits. -/
theorem natBitEncoding_size_add_le
    (value increment : ℕ) :
    natBitEncoding.size (value + increment) ≤
      natBitEncoding.size value + increment := by
  induction increment with
  | zero => simp
  | succ increment ih =>
      calc
        natBitEncoding.size (value + (increment + 1)) =
            natBitEncoding.size ((value + increment) + 1) := by
          simp only [Nat.add_assoc]
        _ ≤ natBitEncoding.size (value + increment) + 1 :=
          natBitEncoding_size_succ_le _
        _ ≤ natBitEncoding.size value + (increment + 1) := by
          omega

/-- Exact binary circle-counter growth is linear in the number of
substituted foreign vertices, regardless of the original counter value. -/
theorem eliminateForeignLabels_circleBits_le
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    natBitEncoding.size
        (eliminateForeignLabels P newLeft newRight
          family host).final.code.shape.circles ≤
      natBitEncoding.size host.code.shape.circles +
        bound * foreignVertexCount P.palette host.code := by
  have hcircle := (eliminateForeignLabels_flags_and_circles_le
    P newLeft newRight family bound hbound host).2
  exact (natBitEncoding_size_mono hcircle).trans
    (natBitEncoding_size_add_le _ _)

/-- The actual non-circle table entries of a closed shape. -/
def shapeTableItems (code : LabelledCode (fun _ => Bool × ℕ)) : ℕ :=
  code.shape.flagCount + code.shape.vertexCount +
    code.shape.boundaryCount + code.shape.portCount

/-- At a closed code, every flag is a vertex port. -/
theorem ClosedPalettePlaneCode.shapeTableItems_eq
    {K : Type} {d : ℕ} {palette : Palette K d}
    (host : ClosedPalettePlaneCode palette) :
    shapeTableItems host.code =
      host.code.shape.vertexCount + 2 * host.code.shape.flagCount := by
  have hports := host.code.shape.portCount_add_boundaryCount_eq_flagCount
    host.plane.wellFormed
  have hclosed := host.closed
  simp only [shapeTableItems]
  omega

/-- The final ordinary shape tables grow linearly in the original
foreign count; the circle counter is excluded. -/
theorem eliminateForeignLabels_shapeTableItems_le
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    shapeTableItems
        (eliminateForeignLabels P newLeft newRight family host).final.code ≤
      shapeTableItems host.code +
        (3 * bound) * foreignVertexCount P.palette host.code := by
  let final := (eliminateForeignLabels P newLeft newRight family host).final
  have hvertex := eliminateForeignLabels_vertexCount_le
    P newLeft newRight family bound
      (hbound.vertexBound P newLeft newRight family bound) host
  have hflag := (eliminateForeignLabels_flags_and_circles_le
    P newLeft newRight family bound hbound host).1
  rw [final.shapeTableItems_eq, host.shapeTableItems_eq]
  change final.code.shape.vertexCount ≤
    host.code.shape.vertexCount +
      bound * foreignVertexCount P.palette host.code at hvertex
  change final.code.shape.flagCount ≤
    host.code.shape.flagCount +
      bound * foreignVertexCount P.palette host.code at hflag
  have hmul : (3 * bound) *
      foreignVertexCount P.palette host.code =
    3 * (bound * foreignVertexCount P.palette host.code) := by
    ring
  rw [hmul]
  omega

/-- The complete shape word of the final code is polynomially bounded by
the input shape word. The bound uses the circle counter's binary length,
so it remains valid when the original counter is numerically huge. -/
theorem eliminateForeignLabels_shapeBitSize_le
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    ShapeCode.bitEncoding.size
        (eliminateForeignLabels P newLeft newRight family host).final.code.shape ≤
      1000 * ((4 * bound + 2) *
        (ShapeCode.bitEncoding.size host.code.shape + 1)) ^ 3 := by
  let final := (eliminateForeignLabels P newLeft newRight family host).final
  let inputBits := ShapeCode.bitEncoding.size host.code.shape
  have htable := eliminateForeignLabels_shapeTableItems_le
    P newLeft newRight family bound hbound host
  have hcircle := eliminateForeignLabels_circleBits_le
    P newLeft newRight family bound hbound host
  have hinput := ShapeCode.tableItemCount_add_circleBits_le_bitEncoding_size
    host.code.shape
  have hcount := foreignVertexCount_le_vertexCount
    P.palette host.code
  have hvertex : host.code.shape.vertexCount ≤ inputBits := by
    dsimp only [inputBits]
    omega
  have hbudget :
      shapeTableItems final.code +
        natBitEncoding.size final.code.shape.circles + 1 ≤
      (4 * bound + 2) * (inputBits + 1) := by
    change shapeTableItems final.code ≤
      shapeTableItems host.code +
        3 * bound * foreignVertexCount P.palette host.code at htable
    change natBitEncoding.size final.code.shape.circles ≤
      natBitEncoding.size host.code.shape.circles +
        bound * foreignVertexCount P.palette host.code at hcircle
    change shapeTableItems host.code +
      natBitEncoding.size host.code.shape.circles ≤ inputBits at hinput
    have hmul : (3 * bound) *
        foreignVertexCount P.palette host.code =
      3 * (bound * foreignVertexCount P.palette host.code) := by
      ring
    rw [hmul] at htable
    have hcountBits : bound * foreignVertexCount P.palette host.code ≤
        bound * inputBits := Nat.mul_le_mul_left bound (hcount.trans hvertex)
    nlinarith
  have hshape := ShapeCode.bitEncoding_size_le_cubic_tableBits
    final.code.shape
  calc
    _ ≤ 1000 * (final.code.shape.flagCount +
          final.code.shape.vertexCount +
          final.code.shape.boundaryCount +
          final.code.shape.portCount +
          natBitEncoding.size final.code.shape.circles + 1) ^ 3 := hshape
    _ = 1000 * (shapeTableItems final.code +
          natBitEncoding.size final.code.shape.circles + 1) ^ 3 := by
      simp only [shapeTableItems]
    _ ≤ 1000 * ((4 * bound + 2) * (inputBits + 1)) ^ 3 := by
      gcongr

/-- A valid fixed-palette label has a uniform bit-size bound, independent
of its vertex arity and of the host instance. -/
theorem closedVertexLabel_size_le_of_supported
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hsupported : PaletteSupported palette code)
    (vertex : Fin code.shape.vertexCount) :
    (closedVertexLabelEncoding (code.shape.arity vertex)).size
        (code.signatureCode vertex) ≤
      palette.left.length + palette.right.length + 6 := by
  obtain ⟨index, hindex, _⟩ := hsupported vertex
  have hnumber : (code.signatureCode vertex).2 <
      palette.left.length + palette.right.length := by
    have hlt := index.isLt
    rw [hindex] at hlt
    cases hside : (code.signatureCode vertex).1 <;>
      simp [paletteSide, hside] at hlt <;> omega
  rcases hlabel : code.signatureCode vertex with ⟨side, number⟩
  simp only [hlabel] at hnumber
  rw [closedVertexLabelEncoding, prodBitEncoding_size]
  simp only [boolBitEncoding_size, natBitEncoding_size_eq_natSize]
  have hsize := natSize_le_self number
  omega

/-- The complete label table of a source-palette code is linear in its
vertex count, with a fixed palette-dependent constant. -/
theorem ClosedPalettePlaneCode.labelTableBitSize_le
    {K : Type} {d : ℕ} {palette : Palette K d}
    (host : ClosedPalettePlaneCode palette) :
    (finitePiBitEncoding
      (fun vertex : Fin host.code.shape.vertexCount =>
        closedVertexLabelEncoding (host.code.shape.arity vertex))).size
          host.code.signatureCode ≤
      2 * (host.code.shape.vertexCount *
        (palette.left.length + palette.right.length + 7) + 1) := by
  exact finitePiBitEncoding_size_le
    (fun vertex : Fin host.code.shape.vertexCount =>
      closedVertexLabelEncoding (host.code.shape.arity vertex))
    host.code.signatureCode
    (palette.left.length + palette.right.length + 6)
    (fun vertex =>
      closedVertexLabel_size_le_of_supported
        palette host.code host.plane.colorConsistent.1 vertex)

/-- The entire final labelled code has polynomial bit length in the
original labelled word, with constants depending only on the fixed
palette and its finite gadget family. This is a size theorem, not a
machine-time theorem. -/
theorem eliminateForeignLabels_labelledBitSize_le
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    closedLabelledBitEncoding.size
        (eliminateForeignLabels P newLeft newRight family host).final.code ≤
      (2 * (P.palette.left.length + P.palette.right.length + 6) + 5) *
        (1000 * ((4 * bound + 2) *
          (closedLabelledBitEncoding.size host.code + 1)) ^ 3 + 1) := by
  let final := (eliminateForeignLabels P newLeft newRight family host).final
  let labelBound := P.palette.left.length + P.palette.right.length + 6
  have hlinear := LabelledCode.bitEncoding_size_le_linear_shape
    closedVertexLabelEncoding final.code labelBound
      (fun vertex =>
        closedVertexLabel_size_le_of_supported
          P.palette final.code final.plane.colorConsistent.1 vertex)
  have hshape := eliminateForeignLabels_shapeBitSize_le
    P newLeft newRight family bound hbound host
  have hinput := LabelledCode.shape_bitEncoding_size_le
    closedVertexLabelEncoding host.code
  change ShapeCode.bitEncoding.size host.code.shape ≤
    closedLabelledBitEncoding.size host.code at hinput
  change closedLabelledBitEncoding.size final.code ≤
    (2 * labelBound + 5) *
      (1000 * ((4 * bound + 2) *
        (closedLabelledBitEncoding.size host.code + 1)) ^ 3 + 1)
  calc
    _ ≤ (2 * labelBound + 5) *
          (ShapeCode.bitEncoding.size final.code.shape + 1) := hlinear
    _ ≤ (2 * labelBound + 5) *
          (1000 * ((4 * bound + 2) *
            (ShapeCode.bitEncoding.size host.code.shape + 1)) ^ 3 + 1) := by
      gcongr
    _ ≤ (2 * labelBound + 5) *
          (1000 * ((4 * bound + 2) *
            (closedLabelledBitEncoding.size host.code + 1)) ^ 3 + 1) := by
      gcongr

/-- The exact semantic output is polynomially bounded under the direct
labelled encoding, uniformly over all certified closed host codes. -/
theorem eliminateForeignLabels_polynomialOutputSize_direct
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) :
    PolynomiallyBoundedBy
      (fun host : ClosedPalettePlaneCode
          (P.palette.extend newLeft newRight) =>
        closedLabelledBitEncoding.size
          (eliminateForeignLabels P newLeft newRight
            family host).final.code)
      (fun host => closedLabelledBitEncoding.size host.code) := by
  obtain ⟨bound, hbound⟩ := family.exists_structuralBound
    P newLeft newRight
  let labelFactor :=
    2 * (P.palette.left.length + P.palette.right.length + 6) + 5
  let shapeFactor := 4 * bound + 2
  refine ⟨labelFactor * (1000 * shapeFactor ^ 3 + 1), 3, ?_⟩
  intro host
  let inputLength := closedLabelledBitEncoding.size host.code + 1
  have hpositive : 1 ≤ inputLength ^ 3 := by
    exact Nat.one_le_pow 3 inputLength (by dsimp [inputLength]; omega)
  have hinner :
      1000 * (shapeFactor * inputLength) ^ 3 + 1 ≤
        (1000 * shapeFactor ^ 3 + 1) * inputLength ^ 3 := by
    calc
      _ = (1000 * shapeFactor ^ 3) * inputLength ^ 3 + 1 := by
        ring
      _ ≤ (1000 * shapeFactor ^ 3) * inputLength ^ 3 +
          inputLength ^ 3 := Nat.add_le_add_left hpositive _
      _ = _ := by ring
  have houtput := eliminateForeignLabels_labelledBitSize_le
    P newLeft newRight family bound hbound host
  change closedLabelledBitEncoding.size
      (eliminateForeignLabels P newLeft newRight family host).final.code ≤
    labelFactor * (1000 * (shapeFactor * inputLength) ^ 3 + 1)
      at houtput
  change closedLabelledBitEncoding.size
      (eliminateForeignLabels P newLeft newRight family host).final.code ≤
    (labelFactor * (1000 * shapeFactor ^ 3 + 1)) * inputLength ^ 3
  calc
    _ ≤ labelFactor *
          (1000 * (shapeFactor * inputLength) ^ 3 + 1) := houtput
    _ ≤ labelFactor *
          ((1000 * shapeFactor ^ 3 + 1) * inputLength ^ 3) :=
      Nat.mul_le_mul_left labelFactor hinner
    _ = _ := by ring

/-- The same semantic result has polynomial output length in the
raw-backed labelled encoding used by the physical insertion machine. -/
theorem eliminateForeignLabels_polynomialOutputSize_rawBacked
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) :
    PolynomiallyBoundedBy
      (fun host : ClosedPalettePlaneCode
          (P.palette.extend newLeft newRight) =>
        (LabelledCode.rawBackedBitEncoding
          closedVertexLabelEncoding).size
            (eliminateForeignLabels P newLeft newRight
              family host).final.code)
      (fun host =>
        (LabelledCode.rawBackedBitEncoding
          closedVertexLabelEncoding).size host.code) := by
  let result (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :=
    (eliminateForeignLabels P newLeft newRight family host).final.code
  have hfinal : PolynomiallyBoundedBy
      (fun host : ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight) =>
          (LabelledCode.rawBackedBitEncoding
            closedVertexLabelEncoding).size (result host))
      (fun host => closedLabelledBitEncoding.size (result host)) := by
    refine ⟨2001, 3, ?_⟩
    intro host
    exact LabelledCode.rawBacked_size_le_direct_cubic
      closedVertexLabelEncoding (result host)
  have hmiddle := eliminateForeignLabels_polynomialOutputSize_direct
    P newLeft newRight family
  have hinput : PolynomiallyBoundedBy
      (fun host : ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight) =>
          closedLabelledBitEncoding.size host.code)
      (fun host =>
        (LabelledCode.rawBackedBitEncoding
          closedVertexLabelEncoding).size host.code) := by
    refine ⟨250001, 3, ?_⟩
    intro host
    exact LabelledCode.direct_size_le_rawBacked_cubic
      closedVertexLabelEncoding host.code
  exact hfinal.trans (hmiddle.trans hinput)

end Undec.Core.Holant.Bridge
