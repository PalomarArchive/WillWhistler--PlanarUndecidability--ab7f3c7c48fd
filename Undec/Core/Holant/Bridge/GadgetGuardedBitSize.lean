module

public import Undec.Core.Holant.Bridge.GadgetGuardedResources

/-!
# Encoded size of every guarded substitution prefix

The threaded fold host asks for an intermediate-state bound from every
initial state. The current closed host may differ from the fixed anchor.
The structural counts and binary circle-counter bound nevertheless give
a uniform encoded-word bound for each prefix. The dependence on the
driver length is explicit here; the eventual fold bound pays for that
length in its framed input word.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)
variable (bound : ℕ)
variable (hbound : family.StructuralBound P newLeft newRight bound)

/-- Ordinary shape-table entries in any prefix grow linearly. -/
theorem guardedFactorStateAfter_shapeTableItems_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    shapeTableItems
        (guardedFactorStateAfter P newLeft newRight
          family initial markers).1.2.code ≤
      shapeTableItems initial.1.2.code +
        3 * bound * markers.length := by
  let final := guardedFactorStateAfter P newLeft newRight
    family initial markers
  have hvertex := guardedFactorStateAfter_vertexCount_le
    P newLeft newRight family bound hbound initial markers
  have hflag := guardedFactorStateAfter_flagCount_le
    P newLeft newRight family bound hbound initial markers
  rw [final.1.2.shapeTableItems_eq,
    initial.1.2.shapeTableItems_eq]
  change final.1.2.code.shape.vertexCount ≤
    initial.1.2.code.shape.vertexCount +
      bound * markers.length at hvertex
  change final.1.2.code.shape.flagCount ≤
    initial.1.2.code.shape.flagCount +
      bound * markers.length at hflag
  nlinarith

/-- The complete shape word of every prefix has a cubic bound in the
initial current shape word and the number of consumed markers. -/
theorem guardedFactorStateAfter_shapeBitSize_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    ShapeCode.bitEncoding.size
        (guardedFactorStateAfter P newLeft newRight
          family initial markers).1.2.code.shape ≤
      1000 * ((4 * bound + 2) *
        (ShapeCode.bitEncoding.size initial.1.2.code.shape +
          markers.length + 1)) ^ 3 := by
  let final := guardedFactorStateAfter P newLeft newRight
    family initial markers
  let inputBits := ShapeCode.bitEncoding.size
    initial.1.2.code.shape
  have htable := guardedFactorStateAfter_shapeTableItems_le
    P newLeft newRight family bound hbound initial markers
  have hcircle := guardedFactorStateAfter_circleBits_le
    P newLeft newRight family bound hbound initial markers
  have hinput := ShapeCode.tableItemCount_add_circleBits_le_bitEncoding_size
    initial.1.2.code.shape
  have hbudget :
      shapeTableItems final.1.2.code +
        natBitEncoding.size final.1.2.code.shape.circles + 1 ≤
      (4 * bound + 2) * (inputBits + markers.length + 1) := by
    change shapeTableItems final.1.2.code ≤
      shapeTableItems initial.1.2.code +
        3 * bound * markers.length at htable
    change natBitEncoding.size final.1.2.code.shape.circles ≤
      natBitEncoding.size initial.1.2.code.shape.circles +
        bound * markers.length at hcircle
    change shapeTableItems initial.1.2.code +
      natBitEncoding.size initial.1.2.code.shape.circles ≤
        inputBits at hinput
    nlinarith
  have hshape := ShapeCode.bitEncoding_size_le_cubic_tableBits
    final.1.2.code.shape
  calc
    _ ≤ 1000 * (shapeTableItems final.1.2.code +
          natBitEncoding.size final.1.2.code.shape.circles + 1) ^ 3 := by
      simpa only [shapeTableItems] using hshape
    _ ≤ 1000 * ((4 * bound + 2) *
          (inputBits + markers.length + 1)) ^ 3 := by
      gcongr

/-- The complete directly encoded labelled host at every prefix is
polynomially bounded, with constants depending only on the fixed
extended palette and gadget family. -/
theorem guardedFactorStateAfter_labelledBitSize_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    closedLabelledBitEncoding.size
        (guardedFactorStateAfter P newLeft newRight
          family initial markers).1.2.code ≤
      (2 * ((P.palette.extend newLeft newRight).left.length +
        (P.palette.extend newLeft newRight).right.length + 6) + 5) *
        (1000 * ((4 * bound + 2) *
          (ShapeCode.bitEncoding.size initial.1.2.code.shape +
            markers.length + 1)) ^ 3 + 1) := by
  let final := guardedFactorStateAfter P newLeft newRight
    family initial markers
  let palette := P.palette.extend newLeft newRight
  let labelBound := palette.left.length + palette.right.length + 6
  have hlinear := LabelledCode.bitEncoding_size_le_linear_shape
    closedVertexLabelEncoding final.1.2.code labelBound
      (fun vertex =>
        closedVertexLabel_size_le_of_supported
          palette final.1.2.code
            final.1.2.plane.colorConsistent.1 vertex)
  have hshape := guardedFactorStateAfter_shapeBitSize_le
    P newLeft newRight family bound hbound initial markers
  change closedLabelledBitEncoding.size final.1.2.code ≤
    (2 * labelBound + 5) *
      (ShapeCode.bitEncoding.size final.1.2.code.shape + 1) at hlinear
  exact hlinear.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hshape 1))

/-- For a closed host, the vertex and flag tables and binary circle
counter are each paid for by the raw-backed shape word. -/
theorem ClosedPalettePlaneCode.shapeTableItems_add_circleBits_le_rawShape
    {K : Type} {palette : Palette K d}
    (host : ClosedPalettePlaneCode palette) :
    shapeTableItems host.code +
        natBitEncoding.size host.code.shape.circles ≤
      4 * ShapeCode.rawBackedBitEncoding.size host.code.shape := by
  let raw := RawShapeCode.ofShapeCode host.code.shape
  let length := ShapeCode.rawBackedBitEncoding.size host.code.shape
  have hsize : raw.TablesWellSized :=
    RawShapeCode.ofShapeCode_tablesWellSized host.code.shape
  have hvertices : host.code.shape.vertexCount ≤ length := by
    change raw.vertexCount ≤ RawShapeCode.bitEncoding.size raw
    exact hsize.vertexCount_le_bitSize
  have hflags : host.code.shape.flagCount ≤ length := by
    change raw.flagCount ≤ RawShapeCode.bitEncoding.size raw
    exact hsize.flagCount_le_bitSize
  have hcircles :
      natBitEncoding.size host.code.shape.circles ≤ length := by
    change natBitEncoding.size raw.circles ≤
      RawShapeCode.bitEncoding.size raw
    exact RawShapeCode.circles_bitSize_le raw
  rw [host.shapeTableItems_eq]
  omega

/-- Each prefix shape is cubic in the actual raw-backed input shape word
and the number of processed markers. -/
theorem guardedFactorStateAfter_shapeBitSize_le_rawInput
    (hbound : family.StructuralBound P newLeft newRight bound)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    ShapeCode.bitEncoding.size
        (guardedFactorStateAfter P newLeft newRight
          family initial markers).1.2.code.shape ≤
      1000 * ((4 * bound + 5) *
        (ShapeCode.rawBackedBitEncoding.size
          initial.1.2.code.shape + markers.length + 1)) ^ 3 := by
  let final := guardedFactorStateAfter P newLeft newRight
    family initial markers
  let rawBits := ShapeCode.rawBackedBitEncoding.size
    initial.1.2.code.shape
  have htable := guardedFactorStateAfter_shapeTableItems_le
    P newLeft newRight family bound hbound initial markers
  have hcircle := guardedFactorStateAfter_circleBits_le
    P newLeft newRight family bound hbound initial markers
  have hinput := initial.1.2.shapeTableItems_add_circleBits_le_rawShape
  have hbudget :
      shapeTableItems final.1.2.code +
        natBitEncoding.size final.1.2.code.shape.circles + 1 ≤
      (4 * bound + 5) * (rawBits + markers.length + 1) := by
    change shapeTableItems final.1.2.code ≤
      shapeTableItems initial.1.2.code +
        3 * bound * markers.length at htable
    change natBitEncoding.size final.1.2.code.shape.circles ≤
      natBitEncoding.size initial.1.2.code.shape.circles +
        bound * markers.length at hcircle
    change shapeTableItems initial.1.2.code +
      natBitEncoding.size initial.1.2.code.shape.circles ≤
        4 * rawBits at hinput
    nlinarith
  have hshape := ShapeCode.bitEncoding_size_le_cubic_tableBits
    final.1.2.code.shape
  calc
    _ ≤ 1000 * (shapeTableItems final.1.2.code +
          natBitEncoding.size final.1.2.code.shape.circles + 1) ^ 3 := by
      simpa only [shapeTableItems] using hshape
    _ ≤ 1000 * ((4 * bound + 5) *
          (rawBits + markers.length + 1)) ^ 3 := by
      gcongr

/-- A monomial bound for the entire raw-backed current host word after
every guarded prefix, including all vertex labels. -/
theorem guardedFactorStateAfter_rawBitSize_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    closedLabelledRawBackedBitEncoding.size
        (guardedFactorStateAfter P newLeft newRight
          family initial markers).1.2.code ≤
      (2001 * (((2 *
          ((P.palette.extend newLeft newRight).left.length +
            (P.palette.extend newLeft newRight).right.length + 6) + 5) *
            (1000 * (4 * bound + 5) ^ 3 + 1) + 1) ^ 3)) *
        (ShapeCode.rawBackedBitEncoding.size
          initial.1.2.code.shape + markers.length + 1) ^ 9 := by
  let final := guardedFactorStateAfter P newLeft newRight
    family initial markers
  let palette := P.palette.extend newLeft newRight
  let labelFactor := 2 * (palette.left.length + palette.right.length + 6) + 5
  let shapeFactor := 4 * bound + 5
  let x := ShapeCode.rawBackedBitEncoding.size
    initial.1.2.code.shape + markers.length + 1
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x hx
  have hshape := guardedFactorStateAfter_shapeBitSize_le_rawInput
    P newLeft newRight family bound hbound initial markers
  have hlinear := LabelledCode.bitEncoding_size_le_linear_shape
    closedVertexLabelEncoding final.1.2.code
      (palette.left.length + palette.right.length + 6)
      (fun vertex => closedVertexLabel_size_le_of_supported
        palette final.1.2.code
          final.1.2.plane.colorConsistent.1 vertex)
  have hshape' :
      ShapeCode.bitEncoding.size final.1.2.code.shape ≤
        (1000 * shapeFactor ^ 3) * x ^ 3 := by
    calc
      _ ≤ 1000 * (shapeFactor * x) ^ 3 := hshape
      _ = (1000 * shapeFactor ^ 3) * x ^ 3 := by ring
  have hdirect :
      closedLabelledBitEncoding.size final.1.2.code ≤
        (labelFactor * (1000 * shapeFactor ^ 3 + 1)) * x ^ 3 := by
    change closedLabelledBitEncoding.size final.1.2.code ≤
      labelFactor *
        (ShapeCode.bitEncoding.size final.1.2.code.shape + 1)
      at hlinear
    calc
      _ ≤ labelFactor *
          (ShapeCode.bitEncoding.size final.1.2.code.shape + 1) := hlinear
      _ ≤ labelFactor * ((1000 * shapeFactor ^ 3) * x ^ 3 + 1) := by
        gcongr
      _ ≤ labelFactor * ((1000 * shapeFactor ^ 3 + 1) * x ^ 3) := by
        gcongr
        nlinarith
      _ = (labelFactor * (1000 * shapeFactor ^ 3 + 1)) * x ^ 3 := by
        ring
  have hraw := LabelledCode.rawBacked_size_le_direct_cubic
    closedVertexLabelEncoding final.1.2.code
  change closedLabelledRawBackedBitEncoding.size final.1.2.code ≤
    2001 * (closedLabelledBitEncoding.size final.1.2.code + 1) ^ 3
    at hraw
  calc
    _ ≤ 2001 * (closedLabelledBitEncoding.size final.1.2.code + 1) ^ 3 :=
      hraw
    _ ≤ 2001 *
        ((labelFactor * (1000 * shapeFactor ^ 3 + 1) + 1) * x ^ 3) ^ 3 := by
      gcongr
      calc
        closedLabelledBitEncoding.size final.1.2.code + 1 ≤
            (labelFactor * (1000 * shapeFactor ^ 3 + 1)) * x ^ 3 + 1 := by
          omega
        _ ≤ (labelFactor * (1000 * shapeFactor ^ 3 + 1) + 1) * x ^ 3 := by
          nlinarith
    _ = (2001 * (labelFactor *
          (1000 * shapeFactor ^ 3 + 1) + 1) ^ 3) * x ^ 9 := by
      rw [mul_pow, ← pow_mul]
      norm_num
      ac_rfl

end Undec.Core.Holant.Bridge
