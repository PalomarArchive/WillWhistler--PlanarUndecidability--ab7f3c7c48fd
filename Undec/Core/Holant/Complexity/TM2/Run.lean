module

public import Mathlib.Computability.TuringMachine.Computable

/-!
# Small exact-run combinators for TM2 proofs

This module contains machine-independent constructors for bounded
state-transition runs.  It knows nothing about a particular TM2 program,
encoding, polynomial, or Undec.Core.Holant application.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2Run

/-- Package one successful transition as an exact one-step bounded run. -/
def evalsToInTime_one
    {State : Type}
    (transition : State → Option State)
    {start finish : State}
    (step : transition start = some finish) :
    StateTransition.EvalsToInTime
      transition start (some finish) 1 where
  steps := 1
  evals_in_steps := by
    simpa [Function.iterate_one,
      Function.flip_def] using step
  steps_le_m := le_rfl

/-- Widen the public time allowance of a bounded run without changing its
actual execution trace. -/
def EvalsToInTime.mono
    {State : Type}
    {transition : State → Option State}
    {start : State}
    {finish : Option State}
    {firstBound secondBound : ℕ}
    (run :
      StateTransition.EvalsToInTime
        transition start finish firstBound)
    (hle : firstBound ≤ secondBound) :
    StateTransition.EvalsToInTime
      transition start finish secondBound where
  steps := run.steps
  evals_in_steps := run.evals_in_steps
  steps_le_m := run.steps_le_m.trans hle

end Undec.Core.Holant.Complexity.TM2Run
