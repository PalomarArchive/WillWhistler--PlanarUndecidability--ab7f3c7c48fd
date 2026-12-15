module

public import Undec.Core.Holant.Problem.PottsMedialTurnUniform

/-!
# Elimination of physical medial equality turns

The binary right shore enforces one cable colour per turn. Summing
over all physical edge assignments therefore equals a sum over turn
colours, with the left site rows still evaluated as actual palette
rows.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open scoped Classical BigOperators

theorem rawCode_holant_eq_turnColourSum
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    holant P.palette (rawCode P u R input) =
      ∑ colours : Fin (input.val.dartCount * u) → Fin d,
        ((rawCode P u R input).left.map
          (rowValue P.palette.left
            (edgeColourOfTurns input u colours))).prod := by
  classical
  calc
    holant P.palette (rawCode P u R input) =
      ∑ assignment :
        Fin (rawCode P u R input).edgeCount → Fin d,
          if TurnUniform input u assignment
            then ((rawCode P u R input).left.map
              (rowValue P.palette.left assignment)).prod
            else 0 := by
      unfold holant
      apply Finset.sum_congr rfl
      intro assignment _
      rw [rawCode_rightProduct_eq_turnIndicator]
      split_ifs <;> simp
    _ = _ := sum_turnUniform_eq_sum_turnColours input u
      (fun assignment =>
        ((rawCode P u R input).left.map
          (rowValue P.palette.left assignment)).prod)

end Undec.Core.Holant.Problem.PottsMedial
