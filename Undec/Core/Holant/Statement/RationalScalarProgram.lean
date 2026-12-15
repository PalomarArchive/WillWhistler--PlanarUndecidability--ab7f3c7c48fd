module

public import Undec.Core.Holant.Statement.FieldArithmeticProgram
public import Undec.Core.Holant.Complexity.Structured.FixedRationalCircuit
public import Mathlib.Tactic

/-!
# Rational scalars in a fixed field presentation

The rational inclusion into one fixed presented field is a fixed rational
linear coordinate map. Its constants are the chosen coordinates of one.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

theorem Presentation.coordinates_algebraMap_rat
    (value : ℚ) (index : Fin P.dimension) :
    P.coordinates ((algebraMap ℚ P.K) value) index =
      value * P.coordinates 1 index := by
  have h : (algebraMap ℚ P.K) value = value • (1 : P.K) := by
    simp [Algebra.smul_def]
  rw [h, map_smul]
  rfl

/-- One coordinate of a rational scalar after inclusion in `P.K`. -/
noncomputable def Presentation.rationalScalarCoordinateProgram
    (index : Fin P.dimension) :
    Program ℚ ℚ ratBitEncoding ratBitEncoding :=
  (rationalMultiplication.comp
    ((Program.identity ratBitEncoding).fanout
      (constant ratBitEncoding ratBitEncoding
        (P.coordinates 1 index)))).transport
    (fun value => P.coordinates ((algebraMap ℚ P.K) value) index)
    (by intro value; exact (P.coordinates_algebraMap_rat value index).symm)

@[simp] theorem Presentation.rationalScalarCoordinateProgram_run
    (index : Fin P.dimension) (value : ℚ) :
    (P.rationalScalarCoordinateProgram index).run value =
      P.coordinates ((algebraMap ℚ P.K) value) index := rfl

/-- Polynomial-time rational inclusion under the fixed rational-coordinate
encoding of the target field. -/
noncomputable def Presentation.rationalScalarProgram :
    Program ℚ P.K ratBitEncoding P.bitEncoding := by
  let raw := vectorFixedRationalPrograms
    ratBitEncoding P.dimension P.rationalScalarCoordinateProgram
  exact {
    run := algebraMap ℚ P.K
    outputSize := PolynomialOutputSize.transport_encoding
      (id : ℚ → ℚ) (algebraMap ℚ P.K)
      (by intro value; rfl)
      (by
        intro value
        change (rationalVectorEncoding P.dimension).encode
            (raw.run value) =
          (rationalVectorEncoding P.dimension).encode
            (P.coordinates ((algebraMap ℚ P.K) value))
        congr 1)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (id : ℚ → ℚ) (algebraMap ℚ P.K)
      (by intro value; rfl)
      (by
        intro value
        change (rationalVectorEncoding P.dimension).encode
            (raw.run value) =
          (rationalVectorEncoding P.dimension).encode
            (P.coordinates ((algebraMap ℚ P.K) value))
        congr 1)
      raw.polytime
  }

@[simp] theorem Presentation.rationalScalarProgram_run (value : ℚ) :
    P.rationalScalarProgram.run value = (algebraMap ℚ P.K) value := rfl

end Undec.Core.Holant.Statement
