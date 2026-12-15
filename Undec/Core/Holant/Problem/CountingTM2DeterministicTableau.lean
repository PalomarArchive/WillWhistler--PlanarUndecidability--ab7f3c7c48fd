module

public import Undec.Core.Holant.Problem.CountingVerifierTableauResources

/-!
# Deterministic fixed-length computation tableaux

A terminal TM2 configuration stays in place after halting. Thus a run
which ends within a budget has a canonical tableau with exactly that many
transition rows. Local row equations uniquely determine every row from
the initial configuration. This is the semantic parsimonious component
needed by a later Boolean circuit compiler.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2DeterministicTableau

/-- Extend a partial deterministic transition to a total transition by
holding a halting configuration fixed. -/
def totalStep {State : Type*} (step : State → Option State)
    (state : State) : State :=
  (step state).getD state

theorem totalStep_of_halt {State : Type*}
    (step : State → Option State) (state : State)
    (hhalt : step state = none) :
    totalStep step state = state := by
  simp [totalStep, hhalt]

/-- The canonical row indexed by `i` is the state after exactly `i`
totalized transitions. -/
def rows {State : Type*} (step : State → Option State)
    (initial : State) (time : ℕ) : Fin (time + 1) → State :=
  fun index => (totalStep step)^[index.val] initial

/-- Initial row and all adjacent row equations. -/
def Consistent {State : Type*} (step : State → Option State)
    (initial : State) (time : ℕ)
    (tableau : Fin (time + 1) → State) : Prop :=
  tableau ⟨0, Nat.zero_lt_succ _⟩ = initial ∧
    ∀ index : Fin time,
      tableau ⟨index.val + 1, by omega⟩ =
        totalStep step (tableau ⟨index.val, by omega⟩)

theorem rows_consistent {State : Type*}
    (step : State → Option State) (initial : State) (time : ℕ) :
    Consistent step initial time (rows step initial time) := by
  constructor
  · rfl
  · intro index
    simp only [rows]
    rw [Function.iterate_succ_apply']

/-- Local transition constraints have one and only one tableau. -/
theorem eq_rows_of_consistent {State : Type*}
    (step : State → Option State) (initial : State) (time : ℕ)
    (tableau : Fin (time + 1) → State)
    (hconsistent : Consistent step initial time tableau) :
    tableau = rows step initial time := by
  funext index
  have hpoint : ∀ n : ℕ, ∀ i : Fin (time + 1),
      i.val = n → tableau i = rows step initial time i := by
    intro n
    induction n with
    | zero =>
        intro i hi
        have hieq : i = ⟨0, Nat.zero_lt_succ time⟩ := Fin.ext hi
        subst i
        exact hconsistent.1
    | succ n ih =>
        intro i hi
        have hn : n < time := by omega
        let j : Fin time := ⟨n, hn⟩
        have hprev := ih (⟨n, by omega⟩ : Fin (time + 1)) rfl
        have hnext := hconsistent.2 j
        have hieq : i = ⟨n + 1, by omega⟩ := Fin.ext hi
        rw [hieq]
        change tableau ⟨n + 1, by omega⟩ =
          rows step initial time ⟨n + 1, by omega⟩
        rw [hnext, hprev]
        simp only [rows]
        rw [Function.iterate_succ_apply']
  exact hpoint index.val index rfl

theorem consistent_iff_eq_rows {State : Type*}
    (step : State → Option State) (initial : State) (time : ℕ)
    (tableau : Fin (time + 1) → State) :
    Consistent step initial time tableau ↔
      tableau = rows step initial time := by
  constructor
  · exact eq_rows_of_consistent step initial time tableau
  · intro h
    subst tableau
    exact rows_consistent step initial time

/-- A successful partial run agrees with the totalized run up to its
last successful step. -/
theorem iterate_totalStep_of_optional_run {State : Type*}
    (step : State → Option State) (initial result : State)
    (steps : ℕ)
    (hrun : (flip bind step)^[steps] (some initial) = some result) :
    (totalStep step)^[steps] initial = result := by
  induction steps generalizing result with
  | zero =>
      simp at hrun
      subst result
      rfl
  | succ steps ih =>
      rw [Function.iterate_succ_apply'] at hrun
      change (flip bind step)
        ((flip bind step)^[steps] (some initial)) = some result at hrun
      cases hmiddle : (flip bind step)^[steps] (some initial) with
      | none =>
          rw [hmiddle] at hrun
          change none = some result at hrun
          cases hrun
      | some middle =>
          have hstep : step middle = some result := by
            rw [hmiddle] at hrun
            change step middle = some result at hrun
            exact hrun
          rw [Function.iterate_succ_apply', ih middle hmiddle]
          simp [totalStep, hstep]

theorem iterate_totalStep_of_halt {State : Type*}
    (step : State → Option State) (result : State)
    (hhalt : step result = none) (extra : ℕ) :
    (totalStep step)^[extra] result = result := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
      rw [Function.iterate_succ_apply', ih]
      exact totalStep_of_halt step result hhalt

/-- A run that halts within the time budget is exactly the final row
of the fixed-length tableau. -/
theorem final_row_of_evalsToInTime {State : Type*}
    (step : State → Option State) (initial result : State)
    (time : ℕ)
    (hrun : StateTransition.EvalsToInTime step initial
      (some result) time)
    (hhalt : step result = none) :
    rows step initial time ⟨time, by omega⟩ = result := by
  have hprefix := iterate_totalStep_of_optional_run step
    initial result hrun.steps hrun.evals_in_steps
  have hrest := iterate_totalStep_of_halt step result
    hhalt (time - hrun.steps)
  have hbudget := hrun.steps_le_m
  have htime : (time - hrun.steps) + hrun.steps = time := by
    omega
  change (totalStep step)^[time] initial = result
  rw [← htime, Function.iterate_add_apply, hprefix, hrest]

/-- Mathlib's final TM2 configuration is stationary under the
totalized transition. -/
theorem haltList_step_none (tm : Turing.FinTM2)
    (output : List (tm.Γ tm.k₁)) :
    tm.step (Turing.haltList tm output) = none := by
  simp [Turing.FinTM2.step, Turing.TM2.step, Turing.haltList]
  rfl

theorem haltList_injective (tm : Turing.FinTM2) :
    Function.Injective (Turing.haltList tm) := by
  intro first second heq
  have hstack := congrArg
    (fun cfg : tm.Cfg => cfg.stk tm.k₁) heq
  simpa [Turing.haltList] using hstack

/-- Specialized final-row equality for an actual TM2 output run. -/
theorem tm2_final_row {tm : Turing.FinTM2}
    (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (time : ℕ)
    (hrun : Turing.TM2OutputsInTime tm input (some output) time) :
    rows tm.step (Turing.initList tm input) time
      ⟨time, by omega⟩ = Turing.haltList tm output := by
  exact final_row_of_evalsToInTime tm.step
    (Turing.initList tm input) (Turing.haltList tm output)
    time hrun (haltList_step_none tm output)

end Undec.Core.Holant.Problem.TM2DeterministicTableau
