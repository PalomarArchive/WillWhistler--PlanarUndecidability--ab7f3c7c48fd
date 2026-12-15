module

public import Undec.Core.Holant.Problem.PlanarPottsParallelTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsSeriesNumericSchedule

/-!
# Exact numeric all-edge parallel fold

The total table operation follows the original-dart schedule of the
certified public parallel writer. This is the semantic specification
for the capped physical table fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

/-- Total raw-table fold over numeric original-dart sites. -/
def parallelNumericRun : List ℕ → (List ℕ × List ℕ) →
    List ℕ × List ℕ
  | [], tables => tables
  | site :: rest, tables =>
      parallelNumericRun rest (parallelNumericTables site tables)

@[simp] theorem parallelNumericRun_nil (tables : List ℕ × List ℕ) :
    parallelNumericRun [] tables = tables := rfl

@[simp] theorem parallelNumericRun_cons (site : ℕ)
    (rest : List ℕ) (tables : List ℕ × List ℕ) :
    parallelNumericRun (site :: rest) tables =
      parallelNumericRun rest (parallelNumericTables site tables) := rfl

theorem parallelNumericRun_correct_state {root : PlanarPottsInput}
    (state : OriginalParallelState root)
    (sites : List (Fin root.val.dartCount)) :
    parallelNumericRun (sites.map Fin.val)
        (numericPottsTables state.input) =
      numericPottsTables (OriginalParallelState.run sites state).input := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      simp only [List.map_cons, parallelNumericRun_cons,
        OriginalParallelState.run_cons]
      have hsite : site.val = (state.oldDart site).val :=
        (state.oldDart_val site).symm
      rw [hsite, parallelNumericTables_correct]
      exact ih (OriginalParallelState.step state site)

/-- The numeric fold over the sorted original-edge schedule prints
exactly the two official output tables. -/
theorem parallelNumericRun_correct
    (input : PlanarPottsInput) (k : ℕ) :
    parallelNumericRun
        ((seriesSubdivisionSites input k).map Fin.val)
        (numericPottsTables input) =
      numericPottsTables
        (parallelThickenAllPlanarPottsInput input k) := by
  exact parallelNumericRun_correct_state
    (OriginalParallelState.initial input)
    (seriesSubdivisionSites input k)

end Undec.Core.Holant.Problem.Potts
