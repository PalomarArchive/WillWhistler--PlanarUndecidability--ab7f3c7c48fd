module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule

/-!
# The ordered south packet is acyclic by a column cut

The source list is row-major. Before a south request from (i,j) to
(i+1,j), every earlier request either lies in another column or
stays above the cut after row i in column j. This is the arithmetic
fact used by the physical component invariant.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule

open NumberedThreeColouringHalfMatrixSchedule

def rowMajorBefore (first second : ℕ × ℕ) : Prop :=
  first.1 < second.1 ∨
    first.1 = second.1 ∧ first.2 < second.2

theorem halfMatrixCells_pairwise_rowMajorBefore (n : ℕ) :
    (halfMatrixCells n).Pairwise rowMajorBefore := by
  unfold halfMatrixCells
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact List.Pairwise.map (fun j => (i, j))
      (fun _ _ hij => Or.inr ⟨rfl, hij⟩)
      (List.pairwise_lt_range (n := n))
  · refine List.Pairwise.imp (fun {i j} hij => ?_)
      (List.pairwise_lt_range (n := n))
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl hij

theorem southJoins_pairwise_rowMajorBefore (n : ℕ) :
    (southJoins n).Pairwise
      (fun first second => rowMajorBefore first.1 second.1) := by
  unfold southJoins
  exact List.Pairwise.map (fun cell => (cell, south cell))
    (fun _ _ h => h)
    ((halfMatrixCells_pairwise_rowMajorBefore n).filter _)

theorem southJoins_second_eq_south
    (n : ℕ) (pair : (ℕ × ℕ) × (ℕ × ℕ))
    (hpair : pair ∈ southJoins n) :
    pair.2 = south pair.1 := by
  obtain ⟨cell, _, hcell⟩ :=
    List.mem_map.mp (show pair ∈ southJoins n from hpair)
  rcases hcell with rfl
  rfl

theorem southJoins_earlier_rowMajorBefore
    (n : ℕ) (first second : Fin (southJoins n).length)
    (hbefore : first < second) :
    rowMajorBefore (southJoins n)[first.val].1
      (southJoins n)[second.val].1 := by
  exact (List.pairwise_iff_getElem.mp
    (southJoins_pairwise_rowMajorBefore n))
      first.val second.val first.isLt second.isLt hbefore

def southColumnCut (column row : ℕ) (cell : ℕ × ℕ) : Prop :=
  cell.2 = column ∧ cell.1 ≤ row

private theorem southColumnCut_same_of_rowMajorBefore
    (previous current : ℕ × ℕ)
    (horder : rowMajorBefore previous current) :
    southColumnCut current.2 current.1 previous ↔
      southColumnCut current.2 current.1 (south previous) := by
  rcases previous with ⟨i, j⟩
  rcases current with ⟨k, l⟩
  simp only [rowMajorBefore, southColumnCut, south] at horder ⊢
  omega

/-- The two cells of any earlier south request lie on the same side
of the column cut associated to the current request. -/
theorem southJoins_earlier_same_columnCut
    (n : ℕ) (first second : Fin (southJoins n).length)
    (hbefore : first < second) :
    let previous := (southJoins n)[first.val]
    let current := (southJoins n)[second.val]
    southColumnCut current.1.2 current.1.1 previous.1 ↔
      southColumnCut current.1.2 current.1.1 previous.2 := by
  let previous := (southJoins n)[first.val]
  let current := (southJoins n)[second.val]
  have horder : rowMajorBefore previous.1 current.1 :=
    southJoins_earlier_rowMajorBefore n first second hbefore
  have hprevious : previous.2 = south previous.1 :=
    southJoins_second_eq_south n previous
      (List.getElem_mem _)
  change southColumnCut current.1.2 current.1.1 previous.1 ↔
    southColumnCut current.1.2 current.1.1 previous.2
  rw [hprevious]
  exact southColumnCut_same_of_rowMajorBefore previous.1 current.1 horder

private theorem southColumnCut_crosses (cell : ℕ × ℕ) :
    southColumnCut cell.2 cell.1 cell ∧
      ¬southColumnCut cell.2 cell.1 (south cell) := by
  rcases cell with ⟨i, j⟩
  simp [southColumnCut, south]

/-- The current south edge crosses its own column cut. -/
theorem southJoins_current_crosses_columnCut
    (n : ℕ) (index : Fin (southJoins n).length) :
    let current := (southJoins n)[index.val]
    southColumnCut current.1.2 current.1.1 current.1 ∧
      ¬southColumnCut current.1.2 current.1.1 current.2 := by
  let current := (southJoins n)[index.val]
  have hcurrent : current.2 = south current.1 :=
    southJoins_second_eq_south n current (List.getElem_mem _)
  change southColumnCut current.1.2 current.1.1 current.1 ∧
    ¬southColumnCut current.1.2 current.1.1 current.2
  rw [hcurrent]
  exact southColumnCut_crosses current.1

end Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
