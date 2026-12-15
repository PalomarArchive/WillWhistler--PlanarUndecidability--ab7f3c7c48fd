module

public import Undec.Core.Holant.Problem.PottsMedialTurnEquality

/-!
# Product of the binary medial turn weights

Each right-shore row is a binary equality turn. Its product is the
product of one equality test for every source-dart/strand row index.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open scoped BigOperators

@[simp] theorem rawCode_right_length
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    (rawCode P u R input).right.length =
      input.val.dartCount * u := by
  simp [rawCode, rowsFromEquiv]

/-- Recover the source-dart/strand number of a right turn row. -/
noncomputable def turnRowNumber
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (row : Fin (rawCode P u R input).right.length) :
    Fin (input.val.dartCount * u) :=
  Fin.cast (rawCode_right_length P u R input) row

@[simp] theorem rowsFromEquivIndex_turnRowNumber
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (row : Fin (rawCode P u R input).right.length) :
    rowsFromEquivIndex R.turnLabel.val
      (turnRowEdgeEquiv input.val input.property.1 u)
      (turnRowNumber P u R input row) = row := by
  apply Fin.ext
  rfl

/-- The right product is exactly one binary equality test per turn
row, with no additional scalar. -/
theorem rawCode_rightProduct_eq_turnTests
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (assignment : Fin (rawCode P u R input).edgeCount → Fin d) :
    ((rawCode P u R input).right.map
      (rowValue P.palette.right assignment)).prod =
    ∏ row : Fin (rawCode P u R input).right.length,
      if assignment
          (turnRowEdgeEquiv input.val input.property.1 u
            (turnRowNumber P u R input row, 0)) =
         assignment
          (turnRowEdgeEquiv input.val input.property.1 u
            (turnRowNumber P u R input row, 1))
      then (1 : P.K) else 0 := by
  rw [← Fin.prod_univ_fun_getElem]
  apply Finset.prod_congr rfl
  intro row _
  have h := turnRowValue_eq P u R input assignment
    (turnRowNumber P u R input row)
  rw [rowsFromEquivIndex_turnRowNumber] at h
  exact h

end Undec.Core.Holant.Problem.PottsMedial
