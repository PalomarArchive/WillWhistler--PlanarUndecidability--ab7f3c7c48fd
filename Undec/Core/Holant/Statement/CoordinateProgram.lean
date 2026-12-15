module

public import Undec.Core.Holant.Complexity.Structured.FixedRationalCircuit
public import Undec.Core.Holant.Statement.CoordinateArithmetic
public import Mathlib.Tactic

/-!
# Standard-machine multiplication in a fixed number-field presentation

The structure constants of one presentation are fixed rational values.
Every product coordinate is compiled as a finite sum of rational products
of two selected input coordinates and one structure constant. The circuit
is fixed once the presentation is fixed, and every gate has a proved
standard TM2 polynomial-time certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity.Structured

local notation:max "coordinateEncoding" P:arg => rationalVectorEncoding (Presentation.dimension P)
local notation:max "coordinatePairEncoding" P:arg =>
  prodBitEncoding (coordinateEncoding P) (coordinateEncoding P)

/-- One `left[j] * right[k] * structureCoeff[i,j,k]` circuit gate. -/
noncomputable def Presentation.coordinateProductTermProgram
    {d : ℕ} (P : Presentation d)
    (i j k : Fin P.dimension) :
    Program
      ((Fin P.dimension → ℚ) ×
        (Fin P.dimension → ℚ))
      ℚ
      (coordinatePairEncoding P)
      ratBitEncoding := by
  let left :=
    projectFirst
      (coordinateEncoding P)
      (coordinateEncoding P)
  let right :=
    projectSecond
      (coordinateEncoding P)
      (coordinateEncoding P)
  let leftValue :=
    (rationalVectorGet P.dimension j).comp left
  let rightValue :=
    (rationalVectorGet P.dimension k).comp right
  let product :=
    rationalMultiplication.comp
      (leftValue.fanout rightValue)
  let coefficient :=
    constant (coordinatePairEncoding P)
      ratBitEncoding (P.structureCoeff i j k)
  exact
    (rationalMultiplication.comp
      (product.fanout coefficient)).transport
        (fun input =>
          input.1 j * input.2 k *
            P.structureCoeff i j k)
        (by rintro ⟨leftVector, rightVector⟩;
            simp [left, right, leftValue,
              rightValue, product,
              coefficient])

@[simp] theorem Presentation.coordinateProductTermProgram_run
    {d : ℕ} (P : Presentation d)
    (i j k : Fin P.dimension)
    (left right : Fin P.dimension → ℚ) :
    (P.coordinateProductTermProgram i j k).run
        (left, right) =
      left j * right k *
        P.structureCoeff i j k :=
  rfl

/-- Sum the finitely many `k` terms for one `(i,j)` pair. -/
noncomputable def Presentation.coordinateInnerProgram
    {d : ℕ} (P : Presentation d)
    (i j : Fin P.dimension) :
    Program
      ((Fin P.dimension → ℚ) ×
        (Fin P.dimension → ℚ))
      ℚ
      (coordinatePairEncoding P)
      ratBitEncoding :=
  sumFixedRationalPrograms
    (coordinatePairEncoding P)
    (List.ofFn fun k : Fin P.dimension =>
      P.coordinateProductTermProgram i j k)

@[simp] theorem Presentation.coordinateInnerProgram_run
    {d : ℕ} (P : Presentation d)
    (i j : Fin P.dimension)
    (left right : Fin P.dimension → ℚ) :
    (P.coordinateInnerProgram i j).run
        (left, right) =
      ∑ k : Fin P.dimension,
        left j * right k *
          P.structureCoeff i j k := by
  simp only [Presentation.coordinateInnerProgram,
    sumFixedRationalPrograms_run,
    List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  exact P.coordinateProductTermProgram_run
    i j k left right

/-- Sum the finitely many `j` rows for one output coordinate. -/
noncomputable def Presentation.coordinateOutputProgram
    {d : ℕ} (P : Presentation d)
    (i : Fin P.dimension) :
    Program
      ((Fin P.dimension → ℚ) ×
        (Fin P.dimension → ℚ))
      ℚ
      (coordinatePairEncoding P)
      ratBitEncoding :=
  sumFixedRationalPrograms
    (coordinatePairEncoding P)
    (List.ofFn fun j : Fin P.dimension =>
      P.coordinateInnerProgram i j)

@[simp] theorem Presentation.coordinateOutputProgram_run
    {d : ℕ} (P : Presentation d)
    (i : Fin P.dimension)
    (left right : Fin P.dimension → ℚ) :
    (P.coordinateOutputProgram i).run
        (left, right) =
      P.coordinateMul left right i := by
  simp only [Presentation.coordinateOutputProgram,
    sumFixedRationalPrograms_run,
    List.map_ofFn, List.sum_ofFn,
    Presentation.coordinateMul]
  apply Finset.sum_congr rfl
  intro j _
  exact P.coordinateInnerProgram_run
    i j left right

/-- The bilinear coordinate formula of one fixed presentation is a
polynomial-time standard TM2. -/
noncomputable def Presentation.coordinateMultiplicationProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((Fin P.dimension → ℚ) ×
        (Fin P.dimension → ℚ))
      (Fin P.dimension → ℚ)
      (coordinatePairEncoding P)
      (coordinateEncoding P) :=
  (vectorFixedRationalPrograms
    (coordinatePairEncoding P)
    P.dimension
    (fun i => P.coordinateOutputProgram i)).transport
      (fun input =>
        P.coordinateMul input.1 input.2)
      (by
        rintro ⟨left, right⟩
        funext i
        simp)

@[simp] theorem Presentation.coordinateMultiplicationProgram_run
    {d : ℕ} (P : Presentation d)
    (left right : Fin P.dimension → ℚ) :
    P.coordinateMultiplicationProgram.run
        (left, right) =
      P.coordinateMul left right :=
  rfl

end Undec.Core.Holant.Statement
