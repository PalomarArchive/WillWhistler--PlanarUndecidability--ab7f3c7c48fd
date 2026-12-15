module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
public import Mathlib.Tactic

/-!
# Connectivity of the lower-triangular cell adjacency graph

Every cell `(row,column)` reaches the root `(1,0)` by first moving
left along its row through east requests, then moving up column zero
through south requests. Diagonal turns are additional joins and are
not needed for this abstract connectivity claim.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellAdjacency

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule

/-- A directed checked shared-side request. Its equivalence closure
forgets the orientation of the printed join. -/
def SharedSide (n : ℕ) (first second : ℕ × ℕ) : Prop :=
  (first, second) ∈ southJoins n ∨
    (first, second) ∈ eastJoins n

theorem columnZero_reaches_root
    (n row : ℕ)
    (hrow : 1 ≤ row ∧ row < n) :
    Relation.EqvGen (SharedSide n) (1, 0) (row, 0) := by
  have haux : ∀ k, k + 1 ≤ row →
      Relation.EqvGen (SharedSide n) (1, 0) (k + 1, 0) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact Relation.EqvGen.refl _
    | succ k ih =>
        intro hk
        have hbefore := ih (by omega)
        have hjoin : ((k + 1, 0), (k + 2, 0)) ∈ southJoins n :=
          (southJoins_mem_iff n (k + 1) 0).mpr
            ⟨by omega, by omega⟩
        exact Relation.EqvGen.trans (1, 0) (k + 1, 0)
          (k + 2, 0) hbefore
          (Relation.EqvGen.rel _ _ (Or.inl hjoin))
  simpa only [Nat.sub_add_cancel hrow.1] using
    haux (row - 1) (by omega)

theorem row_reaches_columnZero
    (n row column : ℕ)
    (hcell : column < row ∧ row < n) :
    Relation.EqvGen (SharedSide n)
      (row, 0) (row, column) := by
  have haux : ∀ k, k ≤ column →
      Relation.EqvGen (SharedSide n) (row, 0) (row, k) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact Relation.EqvGen.refl _
    | succ k ih =>
        intro hk
        have hbefore := ih (by omega)
        have hjoin : ((row, k), (row, k + 1)) ∈ eastJoins n :=
          (eastJoins_mem_iff n row k).mpr
            ⟨by omega, hcell.2⟩
        exact Relation.EqvGen.trans (row, 0) (row, k)
          (row, k + 1) hbefore
          (Relation.EqvGen.rel _ _ (Or.inr hjoin))
  exact haux column (Nat.le_refl _)

/-- Every valid cell is in the one shared-side adjacency component
containing `(1,0)`. -/
theorem validCell_reaches_root
    (n row column : ℕ)
    (hcell : (row, column) ∈ halfMatrixCells n) :
    Relation.EqvGen (SharedSide n)
      (row, column) (1, 0) := by
  have hvalid := (halfMatrixCells_mem_iff n row column).mp hcell
  have hcolumn := columnZero_reaches_root n row
    ⟨by omega, hvalid.2⟩
  have hrow := row_reaches_columnZero n row column hvalid
  exact (Relation.EqvGen.trans (1, 0) (row, 0)
    (row, column) hcolumn hrow).symm

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellAdjacency
