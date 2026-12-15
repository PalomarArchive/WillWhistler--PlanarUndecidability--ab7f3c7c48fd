module

public import Undec.Core.Holant.Problem.PlanarPottsIteratedSelectedSeriesQuotient
public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputRotation

/-!
# Darts selected by an iterated series subdivision

Every previously existing dart retains its selection status. Every
dart appended during the run is selected, independently of the site
list. The latter fact is a numeric statement about the actual final
dart enumeration.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.OriginalSeriesState

open scoped Classical

/-- Selection of any dart already present in a state is preserved
through the remaining subdivisions. -/
theorem runSelectedDarts_existing_iff {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (selected : Finset (Fin state.input.val.dartCount))
    (dart : Fin state.input.val.dartCount) :
    runExistingDart state sites dart ∈
      runSelectedDarts state sites selected ↔ dart ∈ selected := by
  induction sites generalizing state selected with
  | nil => exact Iff.rfl
  | cons site rest ih =>
      have hsame : runExistingDart state (site :: rest) dart =
          runExistingDart (state.step site) rest
            (pendantOldDart state.input.val dart) := by
        apply Fin.ext
        rfl
      rw [hsame, runSelectedDarts_cons]
      exact (ih (state.step site)
        (oneSubdivisionSelectedDarts state.input
          (state.oldDart site) selected)
        (pendantOldDart state.input.val dart)).trans
        (oneSubdivisionSelectedDarts_old state.input
          (state.oldDart site) dart selected)

/-- Every dart appended after the initial state is in the iterated
selected-dart set. -/
theorem runSelectedDarts_mem_of_initial_dartCount_le {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (selected : Finset (Fin state.input.val.dartCount))
    (dart : Fin (run sites state).input.val.dartCount)
    (hnew : state.input.val.dartCount ≤ dart.val) :
    dart ∈ runSelectedDarts state sites selected := by
  induction sites generalizing state selected with
  | nil =>
      have hlt := dart.isLt
      simp only [run_nil] at hlt
      omega
  | cons site rest ih =>
      let nextSelected := oneSubdivisionSelectedDarts state.input
        (state.oldDart site) selected
      change dart ∈ runSelectedDarts (state.step site) rest nextSelected
      by_cases hlate : (state.step site).input.val.dartCount ≤ dart.val
      · exact ih (state.step site) nextSelected dart hlate
      · have hmid : dart.val < (state.step site).input.val.dartCount := by
          omega
        let mid : Fin (state.step site).input.val.dartCount :=
          ⟨dart.val, hmid⟩
        have hselected : mid ∈ nextSelected := by
          rcases pendantDart_cases state.input.val mid with
            ⟨old, heq⟩ | heq | heq
          · have hv := congrArg Fin.val heq
            change dart.val = old.val at hv
            omega
          · rw [heq]
            exact oneSubdivisionSelectedDarts_root state.input
              (state.oldDart site) selected
          · rw [heq]
            exact oneSubdivisionSelectedDarts_leaf state.input
              (state.oldDart site) selected
        have hretained := (runSelectedDarts_existing_iff
          (state.step site) rest nextSelected mid).mpr hselected
        have hdart : dart = runExistingDart (state.step site) rest mid := by
          apply Fin.ext
          rfl
        rw [hdart]
        exact hretained

end Undec.Core.Holant.Problem.OriginalSeriesState
