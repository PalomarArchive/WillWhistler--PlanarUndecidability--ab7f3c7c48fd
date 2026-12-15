module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesFieldsProgram
public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideAll

/-!
# Exact numeric all-edge series fold

The total numeric one-step operation follows the certified all-edge
writer's original-dart schedule. This gives the semantic equality for
the eventual capped standard-TM2 fold without treating its schedule
as an oracle.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

/-- Total raw-table fold over numeric original-dart sites. -/
def seriesNumericRun : List ℕ → (List ℕ × List ℕ) →
    List ℕ × List ℕ
  | [], tables => tables
  | site :: rest, tables =>
      seriesNumericRun rest (seriesNumericTables site tables)

@[simp] theorem seriesNumericRun_nil (tables : List ℕ × List ℕ) :
    seriesNumericRun [] tables = tables := rfl

@[simp] theorem seriesNumericRun_cons (site : ℕ)
    (rest : List ℕ) (tables : List ℕ × List ℕ) :
    seriesNumericRun (site :: rest) tables =
      seriesNumericRun rest (seriesNumericTables site tables) := rfl

theorem seriesNumericRun_correct_state {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n)) :
    seriesNumericRun (sites.map Fin.val)
        (numericPottsTables state.input) =
      numericPottsTables (OriginalSeriesState.run sites state).input := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      simp only [List.map_cons, seriesNumericRun_cons,
        OriginalSeriesState.run_cons]
      have hsite : site.val = (state.oldDart site).val :=
        (state.oldDart_val site).symm
      rw [hsite, seriesNumericTables_correct]
      exact ih (OriginalSeriesState.step state site)

/-- The numeric fold over the actual sorted original-site schedule
has exactly the two official output tables. -/
theorem seriesNumericRun_correct
    (input : PlanarPottsInput) (k : ℕ) :
    seriesNumericRun
        ((seriesSubdivisionSites input k).map Fin.val)
        (numericPottsTables input) =
      numericPottsTables
        (seriesSubdivideAllPlanarPottsInput input k) := by
  exact seriesNumericRun_correct_state
    (OriginalSeriesState.initial input)
    (seriesSubdivisionSites input k)

end Undec.Core.Holant.Problem.Potts
