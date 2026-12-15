module

public import Undec.Core.Holant.Problem.PottsMedialRawValueTurnSum
public import Undec.Core.Holant.Problem.PottsMedialNumericSiteTensor

/-!
# Values of the four-bundle medial site rows

The left-shore palette table is read through the exact numeric site
port schedule. This connects physical row evaluation to the reversed
site tensor before applying the cable-label interpretation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open scoped BigOperators

theorem siteRowValue_eq
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (assignment : Fin (rawCode P u R input).edgeCount → Fin d)
    (row : Fin input.val.edgeCount) :
    rowValue P.palette.left assignment
      ((rawCode P u R input).left.get
        (rowsFromEquivIndex R.siteLabel.val
          (siteRowEdgeEquiv input.val input.property.1 u) row)) =
      pottsReversedSiteTensor (K := P.K) d u
        (fun port =>
          assignment
            (siteRowEdgeEquiv input.val input.property.1 u
              (row, port))) := by
  change rowValue P.palette.left assignment
      ((rowsFromEquiv R.siteLabel.val
        (siteRowEdgeEquiv input.val input.property.1 u)).get
          (rowsFromEquivIndex R.siteLabel.val
            (siteRowEdgeEquiv input.val input.property.1 u) row)) = _
  rw [rowsFromEquiv_get]
  let physicalRow : Row (rawCode P u R input).edgeCount :=
    { label := R.siteLabel.val
      ports := (List.finRange (4 * u)).map fun port =>
        siteRowEdgeEquiv input.val input.property.1 u
          (row, port) }
  change rowValue P.palette.left assignment physicalRow = _
  have hlabel : physicalRow.label < P.palette.left.length :=
    R.siteLabel.isLt
  have harity : physicalRow.ports.length =
      (P.palette.left.get ⟨physicalRow.label, hlabel⟩).arity := by
    change ((List.finRange (4 * u)).map fun port =>
      siteRowEdgeEquiv input.val input.property.1 u
        (row, port)).length =
      (P.palette.left.get R.siteLabel).arity
    simpa using R.siteArity.symm
  have hrow : rowValue P.palette.left assignment physicalRow =
      (P.palette.left.get ⟨physicalRow.label, hlabel⟩).table
        (fun i => assignment
          (physicalRow.ports.get ⟨i.val, by
            simp [harity]⟩)) := by
    simp only [rowValue, dite_eq_left hlabel, dite_eq_left harity]
  rw [hrow]
  have htable := R.siteTable
    (fun i : Fin (4 * u) => assignment
      (siteRowEdgeEquiv input.val input.property.1 u
        (row, i)))
  change (P.palette.left.get R.siteLabel).table
    (fun i => assignment (physicalRow.ports.get
      ⟨i.val, by
        have hi : i.val < 4 * u := by
          rw [← R.siteArity]
          exact i.isLt
        change i.val < ((List.finRange (4 * u)).map fun port =>
          siteRowEdgeEquiv input.val input.property.1 u
            (row, port)).length
        simpa using hi⟩)) = _
  rw [← htable]
  congr 1
  funext i
  let j : Fin (4 * u) := Fin.cast R.siteArity i
  have hij : i = Fin.cast R.siteArity.symm j := by
    simp [j]
  rw [hij]
  have hport (port : Fin (4 * u)) :
      assignment
        ((List.finRange (4 * u)).map fun column =>
          siteRowEdgeEquiv input.val input.property.1 u
            (row, column))[port.val] =
      assignment
        (siteRowEdgeEquiv input.val input.property.1 u
          (row, port)) := by
    simp
  exact hport j

@[simp] theorem rawCode_left_length
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    (rawCode P u R input).left.length =
      input.val.edgeCount := by
  simp [rawCode, rowsFromEquiv]

/-- Recover the source-edge site number of a left row. -/
noncomputable def siteRowNumber
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (row : Fin (rawCode P u R input).left.length) :
    Fin input.val.edgeCount :=
  Fin.cast (rawCode_left_length P u R input) row

@[simp] theorem rowsFromEquivIndex_siteRowNumber
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (row : Fin (rawCode P u R input).left.length) :
    rowsFromEquivIndex R.siteLabel.val
      (siteRowEdgeEquiv input.val input.property.1 u)
      (siteRowNumber P u R input row) = row := by
  apply Fin.ext
  rfl

/-- The left product is the product of its actual four-bundle site
tensor values, in the printed site-row order. -/
theorem rawCode_leftProduct_eq_siteTensorProduct
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (assignment : Fin (rawCode P u R input).edgeCount → Fin d) :
    ((rawCode P u R input).left.map
      (rowValue P.palette.left assignment)).prod =
    ∏ row : Fin (rawCode P u R input).left.length,
      pottsReversedSiteTensor (K := P.K) d u
        (fun port =>
          assignment
            (siteRowEdgeEquiv input.val input.property.1 u
              (siteRowNumber P u R input row, port))) := by
  rw [← Fin.prod_univ_fun_getElem]
  apply Finset.prod_congr rfl
  intro row _
  have h := siteRowValue_eq P u R input assignment
    (siteRowNumber P u R input row)
  rw [rowsFromEquivIndex_siteRowNumber] at h
  exact h

end Undec.Core.Holant.Problem.PottsMedial
