module

public import Undec.Network.FiniteIndexSwitch
public import Undec.SingleConstraint.FiveCycleGrid
public import Undec.SingleConstraint.OpenConstraintDiagram

/-! Square grids prove that the vanishing arity-ten tensor is not inert. -/

@[expose] public section

namespace Undec.SingleConstraint

/-- A square of side length `L` uses `L²` copies of the arity-ten tensor
and has `10L` dangling legs. Some assignment gives it nonzero value. -/
theorem fiveCycleSquare_grid_gadget (L : ℕ) (positive : 0 < L) :
    ∃ c : Code, c.WellFormed (cspPalette fiveCycleTensor) ∧ c.IsPlane ∧
      c.left.length = L * L ∧ c.legs.length = 10 * L ∧
      ∃ x : Fin c.legs.length → Fin 5, gadgetValue (cspPalette fiveCycleTensor) c x ≠ 0 := by
  obtain ⟨g, plane, copies, x, value⟩ := FiveCycleGrid.exists_square L positive
  exact openCode_of_exactDiagram fiveCycleTensor g plane copies.exact x value

/-- The square-grid copy count grows quadratically in its boundary length. -/
theorem fiveCycleSquare_not_inert : ¬ (cspPalette fiveCycleTensor).Inert (fun i => i == 0) := by
  intro inert
  obtain ⟨C, nonnegative, bound⟩ := inert.bounded
  obtain ⟨L, large⟩ := exists_nat_gt (10 * C)
  have positive : 0 < L := by
    exact_mod_cast (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 10 * C) large)
  obtain ⟨c, wf, plane, copies, legs, x, value⟩ := fiveCycleSquare_grid_gadget L positive
  have label (row : Row c.edgeCount) (mem : row ∈ c.left) : row.label = 0 := by
    have h := (wf.1 row mem).choose
    change row.label < 1 at h
    omega
  have selected : c.left.countP ((fun i => i == 0) ∘ Row.label) = c.left.length := by
    rw [List.countP_eq_length_filter, List.filter_eq_self.mpr]
    intro row hr
    simp [label row hr]
  have upper := bound c wf plane x value
  rw [selected, copies, legs] at upper
  push_cast at upper
  have lower := mul_lt_mul_of_pos_right large (Nat.cast_pos.mpr positive : (0 : ℝ) < L)
  nlinarith only [upper, lower]

end Undec.SingleConstraint
