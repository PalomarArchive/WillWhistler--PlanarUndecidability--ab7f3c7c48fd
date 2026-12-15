module

public import Undec.Core.Holant.Statement.RationalScalarProgram
public import Undec.Core.Holant.Statement.FieldInverseProgram
public import Mathlib.Tactic

/-!
# A costed rational coordinate on a fixed presented field

Choose one nonzero coordinate of the field unit. Dividing that coordinate
by its fixed unit coordinate recovers every rational scalar. For elements
outside the rational subfield the map is merely a rational-linear
functional; no multiplicativity is claimed.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

private theorem Presentation.exists_unit_coordinate_ne_zero :
    ∃ index : Fin P.dimension,
      P.coordinates 1 index ≠ 0 := by
  by_contra h
  push Not at h
  have heq : P.coordinates (1 : P.K) = P.coordinates (0 : P.K) := by
    funext index
    simp [h index]
  exact one_ne_zero (P.coordinates.injective heq)

/-- A coordinate in which the rational unit has nonzero coefficient. -/
@[no_expose]
noncomputable def Presentation.rationalPivot : Fin P.dimension :=
  (P.exists_unit_coordinate_ne_zero).choose

theorem Presentation.rationalPivot_nonzero :
    P.coordinates 1 P.rationalPivot ≠ 0 :=
  (P.exists_unit_coordinate_ne_zero).choose_spec

/-- Fixed rational-linear retraction onto the rational scalar coordinate. -/
noncomputable def Presentation.rationalRetractionProgram :
    Program P.K ℚ P.bitEncoding ratBitEncoding := by
  let coord := P.coordinateReadProgram P.rationalPivot
  let pivotInverse :=
    constant P.bitEncoding ratBitEncoding
      (P.coordinates 1 P.rationalPivot)⁻¹
  exact (rationalMultiplication.comp
    (coord.fanout pivotInverse)).transport
      (fun value =>
        P.coordinates value P.rationalPivot /
          P.coordinates 1 P.rationalPivot)
      (by intro value; simp [coord, pivotInverse, div_eq_mul_inv])

@[simp] theorem Presentation.rationalRetractionProgram_run
    (value : P.K) :
    P.rationalRetractionProgram.run value =
      P.coordinates value P.rationalPivot /
        P.coordinates 1 P.rationalPivot := rfl

/-- The retraction is exact on the rational subfield. -/
theorem Presentation.rationalRetractionProgram_algebraMap
    (value : ℚ) :
    P.rationalRetractionProgram.run
      ((algebraMap ℚ P.K) value) = value := by
  rw [P.rationalRetractionProgram_run,
    P.coordinates_algebraMap_rat]
  exact mul_div_cancel_right₀ value P.rationalPivot_nonzero

end Undec.Core.Holant.Statement
