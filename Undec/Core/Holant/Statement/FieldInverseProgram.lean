module

public import Undec.Core.Holant.Complexity.Structured.FixedRationalDeterminant
public import Undec.Core.Holant.Statement.FieldInverseSemantics
public import Mathlib.Tactic

/-!
# Determinant circuits for fixed-field inversion

The multiplication matrix entries are linear rational-coordinate circuits.
The fixed-size determinant host compiles both the matrix determinant and
each Cramer numerator. Dividing these rational values yields the inverse
coordinate vector, including the zero input convention.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Matrix

/-- Read one rational coordinate from a canonically encoded field value. -/
noncomputable def Presentation.coordinateReadProgram
    {d : ℕ} (P : Presentation d)
    (index : Fin P.dimension) :
    Program P.K ℚ
      P.bitEncoding ratBitEncoding := by
  let raw :=
    rationalVectorGet P.dimension index
  exact
    {
      run := fun value =>
        P.coordinates value index
      outputSize :=
        PolynomialOutputSize.transport_encoding
          P.coordinates
          (fun value =>
            P.coordinates value index)
          (by intro value; rfl)
          (by intro value; rfl)
          raw.outputSize
      polytime :=
        PolytimeComputable.transport_encoding
          P.coordinates
          (fun value =>
            P.coordinates value index)
          (by intro value; rfl)
          (by intro value; rfl)
          raw.polytime
    }

@[simp] theorem Presentation.coordinateReadProgram_run
    {d : ℕ} (P : Presentation d)
    (index : Fin P.dimension)
    (value : P.K) :
    (P.coordinateReadProgram index).run value =
      P.coordinates value index :=
  rfl

/-- One product in the rational linear formula for a multiplication
matrix entry. -/
noncomputable def Presentation.mulCoeffTermProgram
    {d : ℕ} (P : Presentation d)
    (row column basis : Fin P.dimension) :
    Program P.K ℚ
      P.bitEncoding ratBitEncoding :=
  (rationalMultiplication.comp
    ((P.coordinateReadProgram basis).fanout
      (constant P.bitEncoding ratBitEncoding
        (P.structureCoeff row basis column)))).transport
          (fun value =>
            P.coordinates value basis *
              P.structureCoeff row basis column)
          (by intro value; rfl)

@[simp] theorem Presentation.mulCoeffTermProgram_run
    {d : ℕ} (P : Presentation d)
    (row column basis : Fin P.dimension)
    (value : P.K) :
    (P.mulCoeffTermProgram
      row column basis).run value =
        P.coordinates value basis *
          P.structureCoeff row basis column :=
  rfl

/-- Compute one multiplication-matrix entry by a fixed rational sum. -/
noncomputable def Presentation.mulCoeffEntryProgram
    {d : ℕ} (P : Presentation d)
    (row column : Fin P.dimension) :
    Program P.K ℚ
      P.bitEncoding ratBitEncoding := by
  classical
  exact
    (sumFixedFinsetPrograms
      P.bitEncoding Finset.univ
      (P.mulCoeffTermProgram row column)).transport
        (fun value =>
          P.mulCoeff value row column)
        (by
          intro value
          simp only [sumFixedFinsetPrograms_run,
            P.mulCoeffTermProgram_run]
          exact
            (P.mulCoeff_eq_structure_sum
              value row column).symm)

@[simp] theorem Presentation.mulCoeffEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (row column : Fin P.dimension)
    (value : P.K) :
    (P.mulCoeffEntryProgram
      row column).run value =
        P.mulCoeff value row column :=
  rfl

/-- The determinant of the left-multiplication matrix is computed by a
fixed rational determinant circuit. -/
noncomputable def Presentation.leftMulDeterminantProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K ℚ
      P.bitEncoding ratBitEncoding :=
  (fixedRationalDeterminantProgram
    P.bitEncoding P.dimension
    P.mulCoeffEntryProgram).transport
      (fun value =>
        (P.leftMulMatrix value).det)
      (by
        intro value
        rw [fixedRationalDeterminantProgram_run]
        congr 1)

@[simp] theorem Presentation.leftMulDeterminantProgram_run
    {d : ℕ} (P : Presentation d)
    (value : P.K) :
    P.leftMulDeterminantProgram.run value =
      (P.leftMulMatrix value).det :=
  rfl

/-- One entry of the matrix with a fixed column replaced by the
coordinate vector of one. -/
noncomputable def Presentation.cramerEntryProgram
    {d : ℕ} (P : Presentation d)
    (target row column : Fin P.dimension) :
    Program P.K ℚ
      P.bitEncoding ratBitEncoding :=
  if column = target then
    constant P.bitEncoding ratBitEncoding
      (P.coordinates 1 row)
  else
    P.mulCoeffEntryProgram row column

@[simp] theorem Presentation.cramerEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (target row column : Fin P.dimension)
    (value : P.K) :
    (P.cramerEntryProgram target row column).run
        value =
      if column = target then
        P.coordinates 1 row
      else P.mulCoeff value row column := by
  by_cases h : column = target <;>
    simp [Presentation.cramerEntryProgram, h]

/-- The Cramer numerator for one coordinate is a fixed determinant
circuit. -/
noncomputable def Presentation.cramerNumeratorProgram
    {d : ℕ} (P : Presentation d)
    (target : Fin P.dimension) :
    Program P.K ℚ
      P.bitEncoding ratBitEncoding :=
  (fixedRationalDeterminantProgram
    P.bitEncoding P.dimension
    (P.cramerEntryProgram target)).transport
      (fun value =>
        (P.leftMulMatrix value).cramer
          (P.coordinates 1) target)
      (by
        intro value
        rw [fixedRationalDeterminantProgram_run,
          Matrix.cramer_apply]
        congr 1
        ext row column
        simp [Presentation.leftMulMatrix,
          Matrix.updateCol_apply])

@[simp] theorem Presentation.cramerNumeratorProgram_run
    {d : ℕ} (P : Presentation d)
    (target : Fin P.dimension)
    (value : P.K) :
    (P.cramerNumeratorProgram target).run
        value =
      (P.leftMulMatrix value).cramer
        (P.coordinates 1) target :=
  rfl

/-- Cramer determinants and rational division compute the coordinates of
the field inverse, including zero. -/
noncomputable def Presentation.inverseCoordinatesProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K (Fin P.dimension → ℚ)
      P.bitEncoding
      (rationalVectorEncoding P.dimension) :=
  (vectorFixedRationalPrograms
    P.bitEncoding P.dimension
    (fun index =>
      rationalDivision.comp
        ((P.cramerNumeratorProgram index).fanout
          P.leftMulDeterminantProgram))).transport
      (fun value => P.coordinates value⁻¹)
      (by
        intro value
        funext index
        change
          (P.cramerNumeratorProgram index).run value /
              P.leftMulDeterminantProgram.run value =
            P.coordinates value⁻¹ index
        rw [P.cramerNumeratorProgram_run,
          P.leftMulDeterminantProgram_run]
        by_cases hzero : value = 0
        · subst value
          rw [P.leftMulMatrix_det_zero]
          simp
        · exact
            (P.inverse_coordinate_eq_cramer_div_det
              value hzero index).symm)

@[simp] theorem Presentation.inverseCoordinatesProgram_run
    {d : ℕ} (P : Presentation d)
    (value : P.K) :
    P.inverseCoordinatesProgram.run value =
      P.coordinates value⁻¹ :=
  rfl

/-- Inversion in every fixed presented field is a polynomial-time
standard TM2 under the canonical rational-coordinate encoding. -/
noncomputable def Presentation.inverseProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K P.K
      P.bitEncoding P.bitEncoding where
  run := fun value => value⁻¹
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (id : P.K → P.K)
      (fun value => value⁻¹)
      (by intro value; rfl)
      (by intro value;
          rw [P.inverseCoordinatesProgram_run];
          rfl)
      P.inverseCoordinatesProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (id : P.K → P.K)
      (fun value => value⁻¹)
      (by intro value; rfl)
      (by intro value;
          rw [P.inverseCoordinatesProgram_run];
          rfl)
      P.inverseCoordinatesProgram.polytime

@[simp] theorem Presentation.inverseProgram_run
    {d : ℕ} (P : Presentation d)
    (value : P.K) :
    P.inverseProgram.run value = value⁻¹ :=
  rfl

/-- Exact division in a fixed presented field is multiplication by the
proved inverse program. -/
noncomputable def Presentation.divisionProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding P.bitEncoding P.bitEncoding)
      P.bitEncoding := by
  let first :=
    projectFirst P.bitEncoding P.bitEncoding
  let second :=
    projectSecond P.bitEncoding P.bitEncoding
  exact
    (P.multiplicationProgram.comp
      (first.fanout
        (P.inverseProgram.comp second))).transport
          (fun input => input.1 / input.2)
          (by rintro ⟨left, right⟩;
              simp [first, second, div_eq_mul_inv])

@[simp] theorem Presentation.divisionProgram_run
    {d : ℕ} (P : Presentation d)
    (left right : P.K) :
    P.divisionProgram.run (left, right) =
      left / right :=
  rfl

end Undec.Core.Holant.Statement
