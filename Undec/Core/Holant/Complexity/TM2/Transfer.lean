module

public import Undec.Core.Holant.Complexity.TM2.Embedding
public import Undec.Core.Holant.Complexity.TM2.Run

/-!
# Linear transfer between two embedded TM2 machines

This module implements the private two-pass transfer used by Undec.Core.Holant's
standard-machine composition theorem.  It first reverses the first
machine's output onto a private stack, then reverses that stack onto the
second machine's input stack.

Correctness and the exact linear step count live here.  Polynomial
arithmetic, simulation of complete source-machine runs, and the public
composition theorem remain separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2Composition

open Turing
open Undec.Core.Holant.Complexity.TM2Run

namespace Transfer

variable {inputAlphabet middleAlphabet outputAlphabet : Type}
variable
    (first : Turing.TM2ComputableAux
      inputAlphabet middleAlphabet)
    (second : Turing.TM2ComputableAux
      middleAlphabet outputAlphabet)

/-- Translate one symbol from the first machine's output stack to the
second machine's input-stack alphabet through the common external
intermediate alphabet. -/
def translateSymbol
    (value : first.tm.Γ first.tm.k₁) :
    second.tm.Γ second.tm.k₀ :=
  second.inputAlphabet.invFun
    (first.outputAlphabet value)

/-- Embed a private transfer label in the combined program namespace. -/
def privateLabel
    (label :
      TransferLabel
        (second.tm.Γ second.tm.k₀)) :
    Layout.Label first second :=
  .inr (.inr label)

/-- Clear the one-symbol buffer without changing either source machine's
finite control state. -/
def clearBuffer
    (state : Layout.State first second) :
    Layout.State first second :=
  (state.1, (state.2.1, none))

/-- Store a symbol popped from the first output stack, translating it to
the second input alphabet. -/
def storeFirstOutput
    (state : Layout.State first second)
    (value :
      Option (first.tm.Γ first.tm.k₁)) :
    Layout.State first second :=
  (state.1,
    (state.2.1,
      value.map (translateSymbol first second)))

/-- Store a symbol popped from the private stack. -/
def storePrivate
    (state : Layout.State first second)
    (value :
      Option (second.tm.Γ second.tm.k₀)) :
    Layout.State first second :=
  (state.1, (state.2.1, value))

/-- The complete private transfer program.

The symbol-carrying push labels make both push statements total even when
the intermediate alphabet is empty: no arbitrary default symbol is ever
chosen. -/
def program :
    TransferLabel
        (second.tm.Γ second.tm.k₀) →
      Turing.TM2.Stmt
        (Layout.StackAlphabet first second)
        (Layout.Label first second)
        (Layout.State first second)
  | .inl .reverse =>
      .pop (Layout.firstOutputStack first second)
        (storeFirstOutput first second)
        (.goto fun state =>
          match state.2.2 with
          | none =>
              privateLabel first second
                TransferLabel.forward
          | some value =>
              privateLabel first second
                (TransferLabel.pushPrivate value))
  | .inl .forward =>
      .pop (Layout.transferStack first second)
        (storePrivate first second)
        (.goto fun state =>
          match state.2.2 with
          | none =>
              .inr (.inl second.tm.main)
          | some value =>
              privateLabel first second
                (TransferLabel.pushInput value))
  | .inr (.privateStack, value) =>
      .push (Layout.transferStack first second)
        (fun _ => value)
        (.load (clearBuffer first second)
          (.goto fun _ =>
            privateLabel first second
              TransferLabel.reverse))
  | .inr (.secondInput, value) =>
      .push (Layout.secondInputStack first second)
        (fun _ => value)
        (.load (clearBuffer first second)
          (.goto fun _ =>
            privateLabel first second
              TransferLabel.forward))

/-- The finite composite machine equipped with the private transfer
program. -/
abbrev machine : Turing.FinTM2 :=
  Layout.machine first second
    (program first second)

/-- The complete stack invariant during transfer.  Only the first output,
private transfer, and second input stacks may be nonempty. -/
def transferStacks
    (firstOutput :
      List (first.tm.Γ first.tm.k₁))
    (privateWords :
      List (second.tm.Γ second.tm.k₀))
    (secondInput :
      List (second.tm.Γ second.tm.k₀)) :
    ∀ stack : Layout.Stack first second,
      List (Layout.StackAlphabet first second stack)
  | .inl stack =>
      @dite (List (first.tm.Γ stack))
        (stack = first.tm.k₁)
        (first.tm.kDecidableEq
          stack first.tm.k₁)
        (fun h => by
          rw [h]
          exact firstOutput)
        (fun _ => [])
  | .inr (.inl stack) =>
      @dite (List (second.tm.Γ stack))
        (stack = second.tm.k₀)
        (second.tm.kDecidableEq
          stack second.tm.k₀)
        (fun h => by
          rw [h]
          exact secondInput)
        (fun _ => [])
  | .inr (.inr _) =>
      privateWords

@[simp]
theorem transferStacks_firstOutput
    (firstOutput :
      List (first.tm.Γ first.tm.k₁))
    (privateWords secondInput :
      List (second.tm.Γ second.tm.k₀)) :
    transferStacks first second firstOutput
        privateWords
        secondInput
        (Layout.firstOutputStack first second) =
      firstOutput := by
  simp [transferStacks,
    Layout.firstOutputStack]

@[simp]
theorem transferStacks_private
    (firstOutput :
      List (first.tm.Γ first.tm.k₁))
    (privateWords secondInput :
      List (second.tm.Γ second.tm.k₀)) :
    transferStacks first second firstOutput
        privateWords
        secondInput
        (Layout.transferStack first second) =
      privateWords :=
  rfl

@[simp]
theorem transferStacks_secondInput
    (firstOutput :
      List (first.tm.Γ first.tm.k₁))
    (privateWords secondInput :
      List (second.tm.Γ second.tm.k₀)) :
    transferStacks first second firstOutput
        privateWords
        secondInput
        (Layout.secondInputStack first second) =
      secondInput := by
  simp [transferStacks,
    Layout.secondInputStack]

/-- Updating the first-output region of the transfer invariant only changes
its named first-output parameter. -/
@[simp]
theorem transferStacks_update_firstOutput
    [DecidableEq (Layout.Stack first second)]
    (firstOutput replacement :
      List (first.tm.Γ first.tm.k₁))
    (privateWords secondInput :
      List (second.tm.Γ second.tm.k₀)) :
    Function.update
        (transferStacks first second
          firstOutput privateWords secondInput)
        (Layout.firstOutputStack first second)
        replacement =
      transferStacks first second replacement
        privateWords secondInput := by
  funext target
  cases target with
  | inl target =>
      by_cases h : target = first.tm.k₁
      · subst target
        simp only [Layout.firstOutputStack,
          Function.update_self,
          transferStacks_firstOutput]
      · rw [Function.update_of_ne]
        · simp [transferStacks, h]
        · intro equality
          exact h (Sum.inl.inj equality)
  | inr target =>
      rw [Function.update_of_ne]
      · cases target <;> rfl
      · intro equality
        cases equality

/-- Updating the private region of the transfer invariant only changes its
named private-stack parameter. -/
@[simp]
theorem transferStacks_update_private
    [DecidableEq (Layout.Stack first second)]
    (firstOutput :
      List (first.tm.Γ first.tm.k₁))
    (privateWords replacement secondInput :
      List (second.tm.Γ second.tm.k₀)) :
    Function.update
        (transferStacks first second
          firstOutput privateWords secondInput)
        (Layout.transferStack first second)
        replacement =
      transferStacks first second firstOutput
        replacement secondInput := by
  funext target
  cases target with
  | inl target =>
      rw [Function.update_of_ne]
      · rfl
      · intro equality
        cases equality
  | inr target =>
      cases target with
      | inl target =>
          rw [Function.update_of_ne]
          · rfl
          · intro equality
            cases equality
      | inr target =>
          cases target
          simp only [Layout.transferStack,
            Function.update_self,
            transferStacks_private]

/-- Updating the second-input region of the transfer invariant only changes
its named second-input parameter. -/
@[simp]
theorem transferStacks_update_secondInput
    [DecidableEq (Layout.Stack first second)]
    (firstOutput :
      List (first.tm.Γ first.tm.k₁))
    (privateWords secondInput replacement :
      List (second.tm.Γ second.tm.k₀)) :
    Function.update
        (transferStacks first second
          firstOutput privateWords secondInput)
        (Layout.secondInputStack first second)
        replacement =
      transferStacks first second firstOutput
        privateWords replacement := by
  funext target
  cases target with
  | inl target =>
      rw [Function.update_of_ne]
      · rfl
      · intro equality
        cases equality
  | inr target =>
      cases target with
      | inl target =>
          by_cases h : target = second.tm.k₀
          · subst target
            simp only [Layout.secondInputStack,
              Function.update_self,
              transferStacks_secondInput]
          · rw [Function.update_of_ne]
            · simp [transferStacks, h]
            · intro equality
              exact h (Sum.inl.inj
                (Sum.inr.inj equality))
      | inr target =>
          rw [Function.update_of_ne]
          · rfl
          · intro equality
            cases equality

/-- Reverse-phase configuration: `remaining` is still on the first output
stack and `stored` is the already reversed prefix on the private stack. -/
def reverseCfg
    (remaining :
      List (first.tm.Γ first.tm.k₁))
    (stored :
      List (second.tm.Γ second.tm.k₀)) :
    (machine first second).Cfg :=
  { l :=
      some (privateLabel first second
        TransferLabel.reverse)
    var :=
      (first.tm.initialState,
        (second.tm.initialState, none))
    stk :=
      transferStacks first second remaining
        stored [] }

/-- Symbol-carrying configuration between a reverse-phase pop and the
corresponding private-stack push. -/
def reversePushCfg
    (remaining :
      List (first.tm.Γ first.tm.k₁))
    (stored :
      List (second.tm.Γ second.tm.k₀))
    (value :
      second.tm.Γ second.tm.k₀) :
    (machine first second).Cfg :=
  { reverseCfg first second remaining stored with
    l :=
      some (privateLabel first second
        (TransferLabel.pushPrivate value))
    var :=
      (first.tm.initialState,
        (second.tm.initialState, some value)) }

/-- Forward-phase configuration: `remaining` is on the private stack and
`written` is the already reconstructed prefix on the second input stack. -/
def forwardCfg
    (remaining :
      List (second.tm.Γ second.tm.k₀))
    (written :
      List (second.tm.Γ second.tm.k₀)) :
    (machine first second).Cfg :=
  { l :=
      some (privateLabel first second
        TransferLabel.forward)
    var :=
      (first.tm.initialState,
        (second.tm.initialState, none))
    stk :=
      transferStacks first second [] remaining
        written }

/-- Symbol-carrying configuration between a forward-phase pop and the
corresponding second-input push. -/
def forwardPushCfg
    (remaining :
      List (second.tm.Γ second.tm.k₀))
    (written :
      List (second.tm.Γ second.tm.k₀))
    (value :
      second.tm.Γ second.tm.k₀) :
    (machine first second).Cfg :=
  { forwardCfg first second remaining written with
    l :=
      some (privateLabel first second
        (TransferLabel.pushInput value))
    var :=
      (first.tm.initialState,
        (second.tm.initialState, some value)) }

/-- Entry configuration of the second machine after transfer. -/
def secondStartCfg
    (input :
      List (second.tm.Γ second.tm.k₀)) :
    (machine first second).Cfg where
  l := some (.inr (.inl second.tm.main))
  var :=
    (first.tm.initialState,
      (second.tm.initialState, none))
  stk :=
    transferStacks first second [] [] input

/-- The reverse scan begins at exactly the embedded first-machine halt
configuration promised by a source computation. -/
theorem reverseCfg_nil_eq_liftFirst_halt
    (word :
      List (first.tm.Γ first.tm.k₁)) :
    reverseCfg first second word [] =
      Layout.liftFirstCfg first second
        (Turing.haltList first.tm word) := by
  unfold reverseCfg Layout.liftFirstCfg
    Layout.liftFirstStacks Turing.haltList
  congr 1
  funext target
  cases target with
  | inl target =>
      rfl
  | inr target =>
      cases target with
      | inl target =>
          simp [transferStacks]
          intro h
          subst target
          rfl
      | inr target =>
          cases target
          rfl

/-- The transfer endpoint is exactly the embedded ordinary initial
configuration of the second machine. -/
theorem secondStartCfg_eq_liftSecond_init
    (word :
      List (second.tm.Γ second.tm.k₀)) :
    secondStartCfg first second word =
      Layout.liftSecondCfg first second
        (Turing.initList second.tm word) := by
  unfold secondStartCfg Layout.liftSecondCfg
    Layout.liftSecondStacks Turing.initList
  congr 1
  funext target
  cases target with
  | inl target =>
      simp [transferStacks]
      intro h
      subst target
      rfl
  | inr target =>
      cases target with
      | inl target =>
          rfl
      | inr target =>
          cases target
          rfl

/-- One reverse scan step on a nonempty first output stack pops and records
its head symbol. -/
theorem step_reverse_cons
    (value :
      first.tm.Γ first.tm.k₁)
    (remaining :
      List (first.tm.Γ first.tm.k₁))
    (stored :
      List (second.tm.Γ second.tm.k₀)) :
    (machine first second).step
        (reverseCfg first second
          (value :: remaining) stored) =
      some
        (reversePushCfg first second
          remaining stored
          (translateSymbol first second value)) := by
  simp [machine, reverseCfg, reversePushCfg,
    Layout.machine, Layout.program, program,
    privateLabel, storeFirstOutput,
    Layout.firstOutputStack,
    Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux]
  rfl

/-- A reverse push action places the recorded symbol on the private stack
and resumes the reverse scan. -/
theorem step_reversePush
    (remaining :
      List (first.tm.Γ first.tm.k₁))
    (stored :
      List (second.tm.Γ second.tm.k₀))
    (value :
      second.tm.Γ second.tm.k₀) :
    (machine first second).step
        (reversePushCfg first second
          remaining stored value) =
      some
        (reverseCfg first second
          remaining (value :: stored)) := by
  simp [machine, reverseCfg, reversePushCfg,
    Layout.machine, Layout.program, program,
    privateLabel, clearBuffer,
    Layout.transferStack,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  rfl

/-- Detecting the empty first output stack switches to the forward scan. -/
theorem step_reverse_nil
    (stored :
      List (second.tm.Γ second.tm.k₀)) :
    (machine first second).step
        (reverseCfg first second [] stored) =
      some
        (forwardCfg first second stored []) := by
  simp [machine, reverseCfg, forwardCfg,
    Layout.machine, Layout.program, program,
    privateLabel, storeFirstOutput,
    Layout.firstOutputStack,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  rfl

/-- One forward scan step on a nonempty private stack pops and records its
head symbol. -/
theorem step_forward_cons
    (value :
      second.tm.Γ second.tm.k₀)
    (remaining written :
      List (second.tm.Γ second.tm.k₀)) :
    (machine first second).step
        (forwardCfg first second
          (value :: remaining) written) =
      some
        (forwardPushCfg first second
          remaining written value) := by
  simp [machine, forwardCfg, forwardPushCfg,
    Layout.machine, Layout.program, program,
    privateLabel, storePrivate,
    Layout.transferStack,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  rfl

/-- A forward push action places the recorded symbol on the second input
stack and resumes the forward scan. -/
theorem step_forwardPush
    (remaining written :
      List (second.tm.Γ second.tm.k₀))
    (value :
      second.tm.Γ second.tm.k₀) :
    (machine first second).step
        (forwardPushCfg first second
          remaining written value) =
      some
        (forwardCfg first second
          remaining (value :: written)) := by
  simp [machine, forwardCfg, forwardPushCfg,
    Layout.machine, Layout.program, program,
    privateLabel, clearBuffer,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  rfl

/-- Detecting the empty private stack enters the second machine at its
ordinary initial configuration. -/
theorem step_forward_nil
    (written :
      List (second.tm.Γ second.tm.k₀)) :
    (machine first second).step
        (forwardCfg first second [] written) =
      some
        (secondStartCfg first second written) := by
  simp [machine, forwardCfg, secondStartCfg,
    Layout.machine, Layout.program, program,
    privateLabel, storePrivate,
    Layout.transferStack,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  rfl

/-- The reverse scan consumes exactly two machine steps per symbol plus one
empty-stack transition.  Its output is the translated reverse of the
remaining first output, prepended to the private stack already built. -/
def reverse_evalsInTime
    (remaining :
      List (first.tm.Γ first.tm.k₁))
    (stored :
      List (second.tm.Γ second.tm.k₀)) :
    StateTransition.EvalsToInTime
      (machine first second).step
      (reverseCfg first second remaining stored)
      (some
        (forwardCfg first second
          ((remaining.map
              (translateSymbol first second)).reverse ++
            stored)
          []))
      (2 * remaining.length + 1) := by
  induction remaining generalizing stored with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine first second).step
          (step_reverse_nil first second stored))
  | cons value remaining ih =>
      let translated :=
        translateSymbol first second value
      have popStep :
          StateTransition.EvalsToInTime
            (machine first second).step
            (reverseCfg first second
              (value :: remaining) stored)
            (some
              (reversePushCfg first second
                remaining stored translated))
            1 :=
        evalsToInTime_one
          (machine first second).step
          (step_reverse_cons first second
            value remaining stored)
      have pushStep :
          StateTransition.EvalsToInTime
            (machine first second).step
            (reversePushCfg first second
              remaining stored translated)
            (some
              (reverseCfg first second
                remaining (translated :: stored)))
            1 :=
        evalsToInTime_one
          (machine first second).step
          (step_reversePush first second
            remaining stored translated)
      have twoSteps :
          StateTransition.EvalsToInTime
            (machine first second).step
            (reverseCfg first second
              (value :: remaining) stored)
            (some
              (reverseCfg first second
                remaining (translated :: stored)))
            (1 + 1) :=
        StateTransition.EvalsToInTime.trans
          (machine first second).step
          1 1
          (reverseCfg first second
            (value :: remaining) stored)
          (reversePushCfg first second
            remaining stored translated)
          (some
            (reverseCfg first second
              remaining (translated :: stored)))
          popStep pushStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine first second).step
          (1 + 1)
          (2 * remaining.length + 1)
          (reverseCfg first second
            (value :: remaining) stored)
          (reverseCfg first second
            remaining (translated :: stored))
          (some
            (forwardCfg first second
              ((remaining.map
                  (translateSymbol first second)).reverse ++
                (translated :: stored))
              []))
          twoSteps
          (ih (translated :: stored))
      convert complete using 1
      all_goals
        simp [translated, List.reverse_cons,
          List.append_assoc]
      all_goals omega

/-- The forward scan consumes exactly two machine steps per symbol plus one
empty-stack transition.  It reverses the private stack onto the second
input stack. -/
def forward_evalsInTime
    (remaining written :
      List (second.tm.Γ second.tm.k₀)) :
    StateTransition.EvalsToInTime
      (machine first second).step
      (forwardCfg first second remaining written)
      (some
        (secondStartCfg first second
          (remaining.reverse ++ written)))
      (2 * remaining.length + 1) := by
  induction remaining generalizing written with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine first second).step
          (step_forward_nil first second written))
  | cons value remaining ih =>
      have popStep :
          StateTransition.EvalsToInTime
            (machine first second).step
            (forwardCfg first second
              (value :: remaining) written)
            (some
              (forwardPushCfg first second
                remaining written value))
            1 :=
        evalsToInTime_one
          (machine first second).step
          (step_forward_cons first second
            value remaining written)
      have pushStep :
          StateTransition.EvalsToInTime
            (machine first second).step
            (forwardPushCfg first second
              remaining written value)
            (some
              (forwardCfg first second
                remaining (value :: written)))
            1 :=
        evalsToInTime_one
          (machine first second).step
          (step_forwardPush first second
            remaining written value)
      have twoSteps :
          StateTransition.EvalsToInTime
            (machine first second).step
            (forwardCfg first second
              (value :: remaining) written)
            (some
              (forwardCfg first second
                remaining (value :: written)))
            (1 + 1) :=
        StateTransition.EvalsToInTime.trans
          (machine first second).step
          1 1
          (forwardCfg first second
            (value :: remaining) written)
          (forwardPushCfg first second
            remaining written value)
          (some
            (forwardCfg first second
              remaining (value :: written)))
          popStep pushStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine first second).step
          (1 + 1)
          (2 * remaining.length + 1)
          (forwardCfg first second
            (value :: remaining) written)
          (forwardCfg first second
            remaining (value :: written))
          (some
            (secondStartCfg first second
              (remaining.reverse ++
                (value :: written))))
          twoSteps
          (ih (value :: written))
      convert complete using 1
      all_goals
        simp [List.reverse_cons,
          List.append_assoc]
      all_goals omega

/-- The complete two-pass transfer preserves word order and consumes exactly
`4n + 2` machine steps for an intermediate word of length `n`. -/
def transfer_evalsInTime
    (word :
      List (first.tm.Γ first.tm.k₁)) :
    StateTransition.EvalsToInTime
      (machine first second).step
      (reverseCfg first second word [])
      (some
        (secondStartCfg first second
          (word.map
            (translateSymbol first second))))
      (4 * word.length + 2) := by
  have reverseRun :=
    reverse_evalsInTime first second word []
  have forwardRun :=
    forward_evalsInTime first second
      (word.map
        (translateSymbol first second)).reverse
      []
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine first second).step
      (2 * word.length + 1)
      (2 *
          (word.map
            (translateSymbol first second)).reverse.length +
        1)
      (reverseCfg first second word [])
      (forwardCfg first second
        (word.map
          (translateSymbol first second)).reverse
        [])
      (some
        (secondStartCfg first second
          ((word.map
              (translateSymbol first second)).reverse.reverse ++
            [])))
      (by simpa using reverseRun)
      forwardRun
  convert complete using 1
  all_goals simp
  all_goals omega

/-- The translated word is exactly the first output decoding followed by
the second input encoding. -/
theorem map_translateSymbol
    (word :
      List (first.tm.Γ first.tm.k₁)) :
    word.map (translateSymbol first second) =
      (word.map first.outputAlphabet).map
        second.inputAlphabet.invFun := by
  simp [translateSymbol, List.map_map,
    Function.comp_def]

/-- Public transfer endpoint in the embedded source-machine vocabulary. -/
def lifted_halt_to_lifted_init
    (word :
      List (first.tm.Γ first.tm.k₁)) :
    StateTransition.EvalsToInTime
      (machine first second).step
      (Layout.liftFirstCfg first second
        (Turing.haltList first.tm word))
      (some
        (Layout.liftSecondCfg first second
          (Turing.initList second.tm
            ((word.map first.outputAlphabet).map
              second.inputAlphabet.invFun))))
      (4 * word.length + 2) := by
  rw [← reverseCfg_nil_eq_liftFirst_halt,
    ← secondStartCfg_eq_liftSecond_init,
    ← map_translateSymbol]
  exact transfer_evalsInTime first second word

end Transfer

end Undec.Core.Holant.Complexity.TM2Composition
