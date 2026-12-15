module

public import Undec.Core.Holant.Statement.LinearFactorCoefficientFoldProgram
public import Undec.Core.Holant.Statement.FieldListProductProgram
public import Undec.Core.Holant.Statement.FieldInverseProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Costed Lagrange coefficient rows from indexed nodes

An indexed node is removed by a one-pass framed-list machine. The
remaining nodes generate both the unnormalized polynomial coefficients
and the node-difference product. One fixed-field inversion normalizes
the entire coefficient row.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Parse an indexed node list into the selected node (defaulting to
zero out of range) and the remaining nodes. -/
noncomputable def Presentation.lagrangeSelectedAndRestProgram :
    Program (ℕ × List P.K) (P.K × List P.K)
      (prodBitEncoding natBitEncoding
        (listBitEncoding P.bitEncoding))
      (prodBitEncoding P.bitEncoding
        (listBitEncoding P.bitEncoding)) := by
  let V := P.bitEncoding
  let R := listBitEncoding V
  let O := optionBitEncoding V
  let selected := selectEraseFramedList V
  let target := (optionGetD V 0).comp
    (projectFirst O R)
  let rest := projectSecond O R
  exact (target.fanout rest).comp selected

@[simp] theorem Presentation.lagrangeSelectedAndRestProgram_run
    (index : ℕ) (nodes : List P.K) :
    P.lagrangeSelectedAndRestProgram.run
      (index, nodes) =
      (nodes[index]?.getD 0, nodes.eraseIdx index) := by
  simp [Presentation.lagrangeSelectedAndRestProgram]

/-- The product of the selected node's differences from every other
node, in the retained physical order. -/
noncomputable def Presentation.lagrangeDifferenceProductProgram :
    Program (ℕ × List P.K) P.K
      (prodBitEncoding natBitEncoding
        (listBitEncoding P.bitEncoding))
      P.bitEncoding :=
  P.fieldListProduct.comp
    ((retainedWordRow P.subtractionProgram).comp
      P.lagrangeSelectedAndRestProgram)

@[simp] theorem Presentation.lagrangeDifferenceProductProgram_run
    (index : ℕ) (nodes : List P.K) :
    P.lagrangeDifferenceProductProgram.run (index, nodes) =
      ((nodes.eraseIdx index).map fun other =>
        nodes[index]?.getD 0 - other).prod := by
  simp [Presentation.lagrangeDifferenceProductProgram]

/-- The unnormalized polynomial coefficients after erasing the
selected index. -/
noncomputable def Presentation.lagrangeUnnormalizedRowProgram :
    Program (ℕ × List P.K) (List P.K)
      (prodBitEncoding natBitEncoding
        (listBitEncoding P.bitEncoding))
      (listBitEncoding P.bitEncoding) := by
  let V := P.bitEncoding
  let R := listBitEncoding V
  let rest := (projectSecond V R).comp
    P.lagrangeSelectedAndRestProgram
  exact P.linearFactorCoefficientRowProgram.comp rest

@[simp] theorem Presentation.lagrangeUnnormalizedRowProgram_run
    (index : ℕ) (nodes : List P.K) :
    P.lagrangeUnnormalizedRowProgram.run (index, nodes) =
      P.linearFactorCoefficientRow (nodes.eraseIdx index) := by
  simp [Presentation.lagrangeUnnormalizedRowProgram]

/-- Multiply every coefficient in a row by one retained field scalar. -/
noncomputable def Presentation.scaleCoefficientRowProgram :
    Program (P.K × List P.K) (List P.K)
      (prodBitEncoding P.bitEncoding
        (listBitEncoding P.bitEncoding))
      (listBitEncoding P.bitEncoding) :=
  retainedWordRow P.multiplicationProgram

@[simp] theorem Presentation.scaleCoefficientRowProgram_run
    (scalar : P.K) (row : List P.K) :
    P.scaleCoefficientRowProgram.run (scalar, row) =
      row.map (scalar * ·) := by
  simp [Presentation.scaleCoefficientRowProgram]

/-- The complete polynomial-time indexed Lagrange coefficient row,
normalized by one product of node differences. -/
noncomputable def Presentation.lagrangeCoefficientRowProgram :
    Program (ℕ × List P.K) (List P.K)
      (prodBitEncoding natBitEncoding
        (listBitEncoding P.bitEncoding))
      (listBitEncoding P.bitEncoding) :=
  P.scaleCoefficientRowProgram.comp
    ((P.inverseProgram.comp
        P.lagrangeDifferenceProductProgram).fanout
      P.lagrangeUnnormalizedRowProgram)

@[simp] theorem Presentation.lagrangeCoefficientRowProgram_run
    (index : ℕ) (nodes : List P.K) :
    P.lagrangeCoefficientRowProgram.run (index, nodes) =
      (P.linearFactorCoefficientRow
        (nodes.eraseIdx index)).map
          (((((nodes.eraseIdx index).map fun other =>
            nodes[index]?.getD 0 - other).prod)⁻¹) * ·) := by
  simp [Presentation.lagrangeCoefficientRowProgram]

end Undec.Core.Holant.Statement
