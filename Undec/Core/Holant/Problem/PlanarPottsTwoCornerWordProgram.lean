module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerFieldsProgram

/-!
# Exact public-word printer for one planar two-corner edge

The physical field writer is followed by the existing serializer for
the official Potts alphabet. For certified distinct corners on one face,
the output bytes are exactly the public word of the enlarged plane map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Complete standard TM2 from two framed sites and old tables to the
exact statement-alphabet word of the updated plane map. -/
noncomputable def twoCornerWord :=
  publicFieldsWord.comp twoCornerFields

@[simp]
theorem twoCornerWord_run (first second : ℕ)
    (tables : List ℕ × List ℕ) :
    twoCornerWord.run ((first, second), tables) =
      encodePair encodeNat (encodeList encodeNat)
        (twoCornerNumericFields first second tables) := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

/-- The literal standard TM2 output is the official public word of the
certified same-face edge insertion. -/
theorem twoCornerWord_correct
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount) (hdistinct : first ≠ second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    twoCornerWord.run
        ((first.val, second.val), numericPottsTables input) =
      encodePlanarPottsInput
        (twoCornerPlanarPottsInput input first second hdistinct hsame) := by
  rw [show twoCornerWord.run
      ((first.val, second.val), numericPottsTables input) =
    publicFieldsWord.run
      (twoCornerFields.run
        ((first.val, second.val), numericPottsTables input)) from rfl]
  rw [twoCornerFields_correct input first second hdistinct hsame]
  exact publicFieldsWord_input
    (twoCornerPlanarPottsInput input first second hdistinct hsame)

end Undec.Core.Holant.Problem.Potts
