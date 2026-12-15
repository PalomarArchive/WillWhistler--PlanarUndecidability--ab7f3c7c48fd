module

public import Undec.Core.Holant.Complexity.TM2.Subroutine

/-!
# Two independently callable TM2 alternatives

A concrete host occasionally needs two previously audited machines as
subroutines, with the branch chosen by the host rather than by encoded input.
This module reuses the disjoint two-machine layout from TM2 composition but
replaces its transfer phase by a halt.  The resulting finite machine has two
independent entry regions:

* a first-machine run reaches a private halt after one administrative step;
* a second-machine run reaches a private halt with no overhead.

Embedding this alternative machine once through `TM2Subroutine` therefore
gives a caller access to both programs without merging their transition
systems or reproving either run.  The public input and output stacks of the
alternative machine are irrelevant to that use: callers enter the selected
label and address its disjoint stacks directly.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2Alternative

open Turing

variable {InputAlphabet SharedAlphabet OutputAlphabet : Type}
variable
    (first :
      Turing.TM2ComputableAux
        InputAlphabet SharedAlphabet)
    (second :
      Turing.TM2ComputableAux
        SharedAlphabet OutputAlphabet)

/-- Every unused composition-transfer label halts immediately. -/
def haltTransfer :
    TM2Composition.TransferLabel
        (second.tm.Γ second.tm.k₀) →
      Turing.TM2.Stmt
        (TM2Composition.Layout.StackAlphabet
          first second)
        (TM2Composition.Layout.Label first second)
        (TM2Composition.Layout.State first second) :=
  fun _ => .halt

/-- Disjoint finite machine containing two independently callable regions. -/
abbrev machine : Turing.FinTM2 :=
  TM2Composition.Layout.machine first second
    (haltTransfer first second)

/-- Regard one disjoint alternative as a subroutine package.  Its public
input and output stacks are merely the layout endpoints; callers of a
nested alternative enter a selected descendant region directly.

This packaging carries no semantic-composition claim.  It exists so a
finite collection of independently audited clients can be arranged as a
balanced binary tree without flattening or duplicating their machines. -/
abbrev asAux :
    Turing.TM2ComputableAux
      InputAlphabet OutputAlphabet where
  tm := machine first second
  inputAlphabet := first.inputAlphabet
  outputAlphabet := second.outputAlphabet

/-- A halted first-machine configuration remains resident in the first
stack region while the alternative machine itself is halted. -/
def firstReturnCfg
    (configuration :
      Turing.TM2.Cfg first.tm.Γ
        first.tm.Λ first.tm.σ) :
    Turing.TM2.Cfg
      (TM2Composition.Layout.StackAlphabet
        first second)
      (TM2Composition.Layout.Label first second)
      (TM2Composition.Layout.State first second) :=
  { TM2Composition.Layout.liftFirstCfg
      first second configuration with
    l := none }

/-- Every successful first-machine step is reproduced exactly in the first
alternative region. -/
theorem first_step_simulation
    {start finish :
      Turing.TM2.Cfg first.tm.Γ
        first.tm.Λ first.tm.σ}
    (step :
      first.tm.step start = some finish) :
    (machine first second).step
        (TM2Composition.Layout.liftFirstCfg
          first second start) =
      some
        (TM2Composition.Layout.liftFirstCfg
          first second finish) := by
  cases start with
  | mk label state sourceStacks =>
      cases label with
      | none =>
          simp [Turing.FinTM2.step,
            Turing.TM2.step] at step
      | some label =>
          unfold Turing.FinTM2.step at step
          change
            Turing.TM2.step
                (TM2Composition.Layout.program
                  first second
                  (haltTransfer first second))
                (TM2Composition.Layout.liftFirstCfg
                  first second
                  { l := some label
                    var := state
                    stk := sourceStacks }) =
              some
                (TM2Composition.Layout.liftFirstCfg
                  first second finish)
          rw [TM2Composition.Layout.step_liftFirst_some
            first second
            (haltTransfer first second)
            label state sourceStacks]
          rw [step]
          rfl

/-- Every successful second-machine step is reproduced exactly in the
second alternative region. -/
theorem second_step_simulation
    {start finish :
      Turing.TM2.Cfg second.tm.Γ
        second.tm.Λ second.tm.σ}
    (step :
      second.tm.step start = some finish) :
    (machine first second).step
        (TM2Composition.Layout.liftSecondCfg
          first second start) =
      some
        (TM2Composition.Layout.liftSecondCfg
          first second finish) := by
  unfold Turing.FinTM2.step at step
  change
    Turing.TM2.step
        (TM2Composition.Layout.program
          first second
          (haltTransfer first second))
        (TM2Composition.Layout.liftSecondCfg
          first second start) =
      some
        (TM2Composition.Layout.liftSecondCfg
          first second finish)
  rw [TM2Composition.Layout.step_liftSecond
    first second
    (haltTransfer first second) start]
  rw [step]
  rfl

/-- A first-machine halt is converted to an actual alternative-machine halt
in one administrative step. -/
theorem step_first_return
    (configuration :
      Turing.TM2.Cfg first.tm.Γ
        first.tm.Λ first.tm.σ)
    (halted : configuration.l = none) :
    (machine first second).step
        (TM2Composition.Layout.liftFirstCfg
          first second configuration) =
      some
        (firstReturnCfg first second
          configuration) := by
  cases configuration with
  | mk label state sourceStacks =>
      cases label with
      | none =>
          simp [TM2Composition.Layout.liftFirstCfg,
            machine, TM2Composition.Layout.machine,
            TM2Composition.Layout.program,
            haltTransfer, firstReturnCfg,
            Turing.FinTM2.step, Turing.TM2.step,
            Turing.TM2.stepAux]
          rfl
      | some label =>
          simp at halted

/-- A complete bounded first-machine run transports to the alternative
layout with exactly one return step of overhead. -/
def first_evalsInTime
    {start finish :
      Turing.TM2.Cfg first.tm.Γ
        first.tm.Λ first.tm.σ}
    {time : ℕ}
    (run :
      StateTransition.EvalsToInTime
        first.tm.step start
        (some finish) time)
    (halted : finish.l = none) :
    StateTransition.EvalsToInTime
      (machine first second).step
      (TM2Composition.Layout.liftFirstCfg
        first second start)
      (some
        (firstReturnCfg first second finish))
      (time + 1) := by
  have lifted :
      StateTransition.EvalsToInTime
        (machine first second).step
        (TM2Composition.Layout.liftFirstCfg
          first second start)
        (some
          (TM2Composition.Layout.liftFirstCfg
            first second finish))
        time :=
    TM2Composition.transportEvalsToInTime
      first.tm.step
      (machine first second).step
      (TM2Composition.Layout.liftFirstCfg
        first second)
      (first_step_simulation first second)
      run
  have returned :
      StateTransition.EvalsToInTime
        (machine first second).step
        (TM2Composition.Layout.liftFirstCfg
          first second finish)
        (some
          (firstReturnCfg first second finish))
        1 :=
    TM2Run.evalsToInTime_one
      (machine first second).step
      (step_first_return first second
        finish halted)
  exact
    StateTransition.EvalsToInTime.trans
      (machine first second).step
      time 1
      (TM2Composition.Layout.liftFirstCfg
        first second start)
      (TM2Composition.Layout.liftFirstCfg
        first second finish)
      (some
        (firstReturnCfg first second finish))
      lifted returned
    |> fun run => by
      simpa [Nat.add_comm] using run

/-- A complete bounded second-machine run transports with no time
overhead. -/
def second_evalsInTime
    {start finish :
      Turing.TM2.Cfg second.tm.Γ
        second.tm.Λ second.tm.σ}
    {time : ℕ}
    (run :
      StateTransition.EvalsToInTime
        second.tm.step start
        (some finish) time) :
    StateTransition.EvalsToInTime
      (machine first second).step
      (TM2Composition.Layout.liftSecondCfg
        first second start)
      (some
        (TM2Composition.Layout.liftSecondCfg
          first second finish))
      time :=
  TM2Composition.transportEvalsToInTime
    second.tm.step
    (machine first second).step
    (TM2Composition.Layout.liftSecondCfg
      first second)
    (second_step_simulation first second)
    run

end Undec.Core.Holant.Complexity.TM2Alternative
