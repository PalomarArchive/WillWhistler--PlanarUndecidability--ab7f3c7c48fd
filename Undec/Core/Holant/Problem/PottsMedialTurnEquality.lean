module

public import Undec.Core.Holant.Problem.PottsMedialTurnColouring

/-!
# Values of the binary equality-turn rows

Every right-shore medial turn has the supplied binary equality table.
This reduces its value to a Kronecker test on the two numeric edges
printed from the turn incidence equivalence.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement

/-- The table of one physical equality-turn row is the equality test
on its two numbered incident edges. -/
theorem turnRowValue_eq
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (assignment : Fin (rawCode P u R input).edgeCount → Fin d)
    (row : Fin (input.val.dartCount * u)) :
    rowValue P.palette.right assignment
      ((rawCode P u R input).right.get
        (rowsFromEquivIndex R.turnLabel.val
          (turnRowEdgeEquiv input.val input.property.1 u) row)) =
      if assignment
          (turnRowEdgeEquiv input.val input.property.1 u
            (row, 0)) =
         assignment
          (turnRowEdgeEquiv input.val input.property.1 u
            (row, 1))
      then 1 else 0 := by
  change rowValue P.palette.right assignment
      ((rowsFromEquiv R.turnLabel.val
        (turnRowEdgeEquiv input.val input.property.1 u)).get
          (rowsFromEquivIndex R.turnLabel.val
            (turnRowEdgeEquiv input.val input.property.1 u) row)) = _
  rw [rowsFromEquiv_get]
  let physicalRow : Row (rawCode P u R input).edgeCount :=
    { label := R.turnLabel.val
      ports := (List.finRange 2).map fun port =>
        turnRowEdgeEquiv input.val input.property.1 u
          (row, port) }
  change rowValue P.palette.right assignment physicalRow = _
  have hlabel : physicalRow.label < P.palette.right.length :=
    R.turnLabel.isLt
  have harity : physicalRow.ports.length =
      (P.palette.right.get ⟨physicalRow.label, hlabel⟩).arity := by
    change ((List.finRange 2).map fun port =>
      turnRowEdgeEquiv input.val input.property.1 u
        (row, port)).length =
      (P.palette.right.get R.turnLabel).arity
    simpa using R.turnArity.symm
  have hrow : rowValue P.palette.right assignment physicalRow =
      (P.palette.right.get ⟨physicalRow.label, hlabel⟩).table
        (fun i => assignment
          (physicalRow.ports.get ⟨i.val, by
            simp [harity]⟩)) := by
    simp only [rowValue, dite_eq_left hlabel, dite_eq_left harity]
  rw [hrow]
  have htable := R.turnTable
    (fun i : Fin 2 => assignment
      (turnRowEdgeEquiv input.val input.property.1 u
        (row, i)))
  change (P.palette.right.get R.turnLabel).table
    (fun i => assignment (physicalRow.ports.get
      ⟨i.val, by
        have hi : i.val < 2 := by
          rw [← R.turnArity]
          exact i.isLt
        change i.val < ((List.finRange 2).map fun port =>
          turnRowEdgeEquiv input.val input.property.1 u
            (row, port)).length
        simpa using hi⟩)) = _
  rw [← htable]
  congr 1
  funext i
  let j : Fin 2 := Fin.cast R.turnArity i
  have hij : i = Fin.cast R.turnArity.symm j := by
    simp [j]
  rw [hij]
  have hport (port : Fin 2) :
      assignment
        ((List.finRange 2).map fun column =>
          turnRowEdgeEquiv input.val input.property.1 u
            (row, column))[port.val] =
      assignment
        (turnRowEdgeEquiv input.val input.property.1 u
          (row, port)) := by
    fin_cases port <;> simp
  exact hport j

end Undec.Core.Holant.Problem.PottsMedial
