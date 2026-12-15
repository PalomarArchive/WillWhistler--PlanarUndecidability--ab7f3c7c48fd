module

public import Undec.Core.Holant.Problem.PlanarPottsOneSubdivisionSelectedQuotient
public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideAll

/-!
# Selected components through a list of series subdivisions

The selected-dart set grows by retaining every old selected dart and
selecting the two appended darts. A schedule records that each current
site is selected, so the one-step quotient equivalence composes over
the complete `OriginalSeriesState.run` recurrence.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.OriginalSeriesState

open scoped Classical

def runSelectedDarts {n : ℕ} (state : OriginalSeriesState n) :
    (sites : List (Fin n)) →
    Finset (Fin state.input.val.dartCount) →
    Finset (Fin (OriginalSeriesState.run sites state).input.val.dartCount)
  | [], selected => selected
  | site :: rest, selected =>
      runSelectedDarts (state.step site) rest
        (oneSubdivisionSelectedDarts state.input (state.oldDart site) selected)

def SelectedSchedule {n : ℕ} (state : OriginalSeriesState n)
    (selected : Finset (Fin state.input.val.dartCount)) :
    List (Fin n) → Prop
  | [] => True
  | site :: rest =>
      state.oldDart site ∈ selected ∧
        SelectedSchedule (state.step site)
          (oneSubdivisionSelectedDarts state.input (state.oldDart site) selected) rest

@[simp] theorem runSelectedDarts_nil {n : ℕ}
    (state : OriginalSeriesState n)
    (selected : Finset (Fin state.input.val.dartCount)) :
    runSelectedDarts state [] selected = selected := rfl

@[simp] theorem runSelectedDarts_cons {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n)
    (rest : List (Fin n))
    (selected : Finset (Fin state.input.val.dartCount)) :
    runSelectedDarts state (site :: rest) selected =
      runSelectedDarts (state.step site) rest
        (oneSubdivisionSelectedDarts state.input (state.oldDart site) selected) := rfl

@[simp] theorem selectedSchedule_nil {n : ℕ}
    (state : OriginalSeriesState n)
    (selected : Finset (Fin state.input.val.dartCount)) :
    SelectedSchedule state selected [] := True.intro

theorem selectedSchedule_cons_iff {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n)
    (rest : List (Fin n))
    (selected : Finset (Fin state.input.val.dartCount)) :
    SelectedSchedule state selected (site :: rest) ↔
      state.oldDart site ∈ selected ∧
        SelectedSchedule (state.step site)
          (oneSubdivisionSelectedDarts state.input (state.oldDart site) selected)
          rest := Iff.rfl

/-- Every original dart keeps exactly its initial selection status
through the list of selected subdivisions. -/
theorem runSelectedDarts_oldDart_iff {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (selected : Finset (Fin state.input.val.dartCount))
    (dart : Fin n) :
    (OriginalSeriesState.run sites state).oldDart dart ∈
      runSelectedDarts state sites selected ↔
        state.oldDart dart ∈ selected := by
  induction sites generalizing state selected with
  | nil => exact Iff.rfl
  | cons site rest ih =>
      change (OriginalSeriesState.run rest (state.step site)).oldDart dart ∈
          runSelectedDarts (state.step site) rest
            (oneSubdivisionSelectedDarts state.input
              (state.oldDart site) selected) ↔ _
      exact (ih (state.step site)
        (oneSubdivisionSelectedDarts state.input
          (state.oldDart site) selected)).trans
        (oneSubdivisionSelectedDarts_old state.input
          (state.oldDart site) (state.oldDart dart) selected)

/-- It is enough to select every original site in the starting map;
later occurrences stay selected automatically. -/
theorem selectedSchedule_of_sites_selected {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (selected : Finset (Fin state.input.val.dartCount))
    (hselected : ∀ site ∈ sites, state.oldDart site ∈ selected) :
    SelectedSchedule state selected sites := by
  induction sites generalizing state selected with
  | nil => exact True.intro
  | cons site rest ih =>
      rw [selectedSchedule_cons_iff]
      constructor
      · exact hselected site (List.mem_cons_self ..)
      · apply ih
        intro later hlater
        have hold : state.oldDart later ∈ selected :=
          hselected later (List.mem_cons_of_mem _ hlater)
        change pendantOldDart state.input.val (state.oldDart later) ∈
          oneSubdivisionSelectedDarts state.input
            (state.oldDart site) selected
        exact (oneSubdivisionSelectedDarts_old state.input
          (state.oldDart site) (state.oldDart later) selected).mpr hold

/-- The exact selected-component quotient after an arbitrary list of
selected original-site subdivisions. -/
noncomputable def runSelectedComponentEquiv {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (selected : Finset (Fin state.input.val.dartCount))
    (hselected : SelectedSchedule state selected sites) :
    Quotient (pottsSubsetSetoid
      (OriginalSeriesState.run sites state).input
      (runSelectedDarts state sites selected)) ≃
    Quotient (pottsSubsetSetoid state.input selected) := by
  induction sites generalizing state selected with
  | nil =>
      exact Equiv.refl _
  | cons site rest ih =>
      have hsite : state.oldDart site ∈ selected := hselected.1
      have hrest : SelectedSchedule (state.step site)
          (oneSubdivisionSelectedDarts state.input
            (state.oldDart site) selected) rest := hselected.2
      exact (ih (state.step site)
        (oneSubdivisionSelectedDarts state.input
          (state.oldDart site) selected) hrest).trans
        (oneSubdivisionSelectedComponentEquiv state.input
          (state.oldDart site) selected hsite)

/-- Selected public-map component count is unchanged by a list of
subdivisions at currently selected sites. -/
theorem runSelected_componentCount_eq {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (selected : Finset (Fin state.input.val.dartCount))
    (hselected : SelectedSchedule state selected sites) :
    planarPottsSubsetComponentCount
      (OriginalSeriesState.run sites state).input
      (runSelectedDarts state sites selected) =
    planarPottsSubsetComponentCount state.input selected := by
  classical
  exact Fintype.card_congr
    (runSelectedComponentEquiv state sites selected hselected)

end Undec.Core.Holant.Problem.OriginalSeriesState
