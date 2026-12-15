module

public import Mathlib.Computability.TuringMachine.Computable

/-!
# Disjoint embedding of two finite TM2 machines

This module defines the common stack, label, and finite-state layout used by
Undec.Core.Holant's standard-machine composition theorem.  It embeds the first and
second machine into disjoint namespaces and reserves one private stack plus
a finite private label namespace for the intermediate-word transfer.

Only machine syntax and one-step commutation live here.  The transfer
program, iteration proof, polynomial arithmetic, and public composition
theorem are separate modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2Composition

open Turing

/-- Private control labels used to reverse an intermediate word onto a
temporary stack and then reverse it into the second input stack. -/
inductive TransferPhase
  | reverse
  | forward
  deriving DecidableEq

instance : Fintype TransferPhase where
  elems := {.reverse, .forward}
  complete phase := by
    cases phase <;> simp

/-- Destination of a symbol-carrying private transfer label.  Carrying the
symbol in the finite label makes each push statement total even when the
intermediate alphabet itself is empty. -/
inductive TransferPushTarget
  | privateStack
  | secondInput
  deriving DecidableEq

instance : Fintype TransferPushTarget where
  elems := {.privateStack, .secondInput}
  complete target := by
    cases target <;> simp

/-- Private transfer labels consist of the two scanning phases and
symbol-carrying push actions. -/
abbrev TransferLabel (symbol : Type) :=
  TransferPhase ⊕
    (TransferPushTarget × symbol)

namespace TransferLabel

/-- Scan the first output stack into the private stack. -/
@[simp] def reverse {symbol : Type} :
    TransferLabel symbol :=
  .inl .reverse

/-- Scan the private stack into the second input stack. -/
@[simp] def forward {symbol : Type} :
    TransferLabel symbol :=
  .inl .forward

/-- Push a previously popped symbol onto the private stack. -/
@[simp] def pushPrivate {symbol : Type}
    (value : symbol) :
    TransferLabel symbol :=
  .inr (.privateStack, value)

/-- Push a previously popped symbol onto the second input stack. -/
@[simp] def pushInput {symbol : Type}
    (value : symbol) :
    TransferLabel symbol :=
  .inr (.secondInput, value)

end TransferLabel

namespace Layout

variable {inputAlphabet middleAlphabet outputAlphabet : Type}
variable
    (first : Turing.TM2ComputableAux
      inputAlphabet middleAlphabet)
    (second : Turing.TM2ComputableAux
      middleAlphabet outputAlphabet)

/-- Disjoint stack namespace: first-machine stacks, second-machine stacks,
and one private transfer stack. -/
abbrev Stack :=
  first.tm.K ⊕ (second.tm.K ⊕ Unit)

/-- The private transfer stack uses the second machine's input alphabet, so
its finiteness is already part of the second finite-machine witness. -/
abbrev StackAlphabet : Stack first second → Type
  | .inl stack => first.tm.Γ stack
  | .inr (.inl stack) => second.tm.Γ stack
  | .inr (.inr _) =>
      second.tm.Γ second.tm.k₀

/-- Disjoint program labels plus private transfer phases and symbol-carrying
push actions. -/
abbrev Label :=
  first.tm.Λ ⊕
    (second.tm.Λ ⊕
      TransferLabel
        (second.tm.Γ second.tm.k₀))

/-- Combined finite state.  The optional buffer carries at most one symbol
between a transfer pop and push inside a single TM2 statement. -/
abbrev State :=
  first.tm.σ ×
    (second.tm.σ ×
      Option (second.tm.Γ second.tm.k₀))

/-- Initial combined state, shared by the full initial and final
configurations. -/
def initialState : State first second :=
  (first.tm.initialState,
    (second.tm.initialState, none))

/-- First machine's input stack in the combined namespace. -/
def inputStack : Stack first second :=
  .inl first.tm.k₀

/-- Second machine's output stack in the combined namespace. -/
def outputStack : Stack first second :=
  .inr (.inl second.tm.k₁)

/-- First machine's output stack, which is the source of the private
intermediate-word transfer. -/
abbrev firstOutputStack : Stack first second :=
  .inl first.tm.k₁

/-- Second machine's input stack, which is the destination of the private
intermediate-word transfer. -/
abbrev secondInputStack : Stack first second :=
  .inr (.inl second.tm.k₀)

/-- Private intermediate transfer stack. -/
abbrev transferStack : Stack first second :=
  .inr (.inr ())

/-- Translate one first-machine statement into the combined namespace.
Halting transfers control to the private reverse phase. -/
def liftFirstStmt :
    Turing.TM2.Stmt first.tm.Γ
        first.tm.Λ first.tm.σ →
      Turing.TM2.Stmt
        (StackAlphabet first second)
        (Label first second)
        (State first second)
  | .push stack value next =>
      .push (.inl stack)
        (fun state => value state.1)
        (liftFirstStmt next)
  | .peek stack update next =>
      .peek (.inl stack)
        (fun state value =>
          (update state.1 value, state.2))
        (liftFirstStmt next)
  | .pop stack update next =>
      .pop (.inl stack)
        (fun state value =>
          (update state.1 value, state.2))
        (liftFirstStmt next)
  | .load update next =>
      .load
        (fun state =>
          (update state.1, state.2))
        (liftFirstStmt next)
  | .branch test yes no =>
      .branch (fun state => test state.1)
        (liftFirstStmt yes)
        (liftFirstStmt no)
  | .goto next =>
      .goto fun state =>
        .inl (next state.1)
  | .halt =>
      .goto fun _ =>
        .inr (.inr TransferLabel.reverse)

/-- Translate one second-machine statement into the combined namespace.
Its halt is the halt of the complete composite machine. -/
def liftSecondStmt :
    Turing.TM2.Stmt second.tm.Γ
        second.tm.Λ second.tm.σ →
      Turing.TM2.Stmt
        (StackAlphabet first second)
        (Label first second)
        (State first second)
  | .push stack value next =>
      .push (.inr (.inl stack))
        (fun state => value state.2.1)
        (liftSecondStmt next)
  | .peek stack update next =>
      .peek (.inr (.inl stack))
        (fun state value =>
          (state.1,
            (update state.2.1 value,
              state.2.2)))
        (liftSecondStmt next)
  | .pop stack update next =>
      .pop (.inr (.inl stack))
        (fun state value =>
          (state.1,
            (update state.2.1 value,
              state.2.2)))
        (liftSecondStmt next)
  | .load update next =>
      .load
        (fun state =>
          (state.1,
            (update state.2.1,
              state.2.2)))
        (liftSecondStmt next)
  | .branch test yes no =>
      .branch (fun state => test state.2.1)
        (liftSecondStmt yes)
        (liftSecondStmt no)
  | .goto next =>
      .goto fun state =>
        .inr (.inl (next state.2.1))
  | .halt =>
      .halt

/-- Program assembly with a caller-supplied implementation of the two
private transfer phases. -/
def program
    (transfer :
      TransferLabel
          (second.tm.Γ second.tm.k₀) →
        Turing.TM2.Stmt
          (StackAlphabet first second)
          (Label first second)
          (State first second)) :
    Label first second →
      Turing.TM2.Stmt
        (StackAlphabet first second)
        (Label first second)
        (State first second)
  | .inl label =>
      liftFirstStmt first second
        (first.tm.m label)
  | .inr (.inl label) =>
      liftSecondStmt first second
        (second.tm.m label)
  | .inr (.inr phase) =>
      transfer phase

/-- Finite combined machine layout with a caller-supplied transfer program.
The only required finite stack alphabet is the first input alphabet, exactly
as in `Turing.FinTM2`. -/
abbrev machine
    (transfer :
      TransferLabel
          (second.tm.Γ second.tm.k₀) →
        Turing.TM2.Stmt
          (StackAlphabet first second)
          (Label first second)
          (State first second)) :
    Turing.FinTM2 := by
  letI : DecidableEq first.tm.K :=
    first.tm.kDecidableEq
  letI : DecidableEq second.tm.K :=
    second.tm.kDecidableEq
  letI : Fintype first.tm.K :=
    first.tm.kFin
  letI : Fintype second.tm.K :=
    second.tm.kFin
  letI : Fintype first.tm.Λ :=
    first.tm.ΛFin
  letI : Fintype second.tm.Λ :=
    second.tm.ΛFin
  letI : Fintype first.tm.σ :=
    first.tm.σFin
  letI : Fintype second.tm.σ :=
    second.tm.σFin
  letI : Fintype
      (second.tm.Γ second.tm.k₀) :=
    second.tm.Γk₀Fin
  exact
    { K := Stack first second
      k₀ := inputStack first second
      k₁ := outputStack first second
      Γ := StackAlphabet first second
      Λ := Label first second
      main := .inl first.tm.main
      σ := State first second
      initialState := initialState first second
      m := program first second transfer
      Γk₀Fin := by
        change
          Fintype
            (first.tm.Γ first.tm.k₀)
        exact first.tm.Γk₀Fin }

/-- Embed a first-machine stack family, leaving the second and private
stacks empty. -/
def liftFirstStacks
    (sourceStacks :
      ∀ stack, List (first.tm.Γ stack)) :
    ∀ stack : Stack first second,
      List (StackAlphabet first second stack) :=
  fun stack =>
    match stack with
    | .inl sourceStack =>
        sourceStacks sourceStack
    | .inr _ => []

/-- Embed a second-machine stack family, leaving the first and private
stacks empty. -/
def liftSecondStacks
    (sourceStacks :
      ∀ stack, List (second.tm.Γ stack)) :
    ∀ stack : Stack first second,
      List (StackAlphabet first second stack) :=
  fun stack =>
    match stack with
    | .inl _ => []
    | .inr (.inl sourceStack) =>
        sourceStacks sourceStack
    | .inr (.inr _) => []

/-- Embed a first-machine configuration.  A first-machine halt becomes the
entry label of the private reverse-transfer phase. -/
def liftFirstCfg
    (configuration :
      Turing.TM2.Cfg first.tm.Γ
        first.tm.Λ first.tm.σ) :
    Turing.TM2.Cfg
      (StackAlphabet first second)
      (Label first second)
      (State first second) where
  l :=
    match configuration.l with
    | some label => some (.inl label)
    | none =>
        some (.inr
          (.inr TransferLabel.reverse))
  var :=
    (configuration.var,
      (second.tm.initialState, none))
  stk :=
    liftFirstStacks first second
      configuration.stk

/-- Embed a second-machine configuration as the final phase of the
composite computation. -/
def liftSecondCfg
    (configuration :
      Turing.TM2.Cfg second.tm.Γ
        second.tm.Λ second.tm.σ) :
    Turing.TM2.Cfg
      (StackAlphabet first second)
      (Label first second)
      (State first second) where
  l :=
    configuration.l.map fun label =>
      .inr (.inl label)
  var :=
    (first.tm.initialState,
      (configuration.var, none))
  stk :=
    liftSecondStacks first second
      configuration.stk

/-- Updating a first-machine stack before embedding is the same as updating
the corresponding stack after embedding. -/
theorem liftFirstStacks_update
    (sourceStacks :
      ∀ stack, List (first.tm.Γ stack))
    (stack : first.tm.K)
    (value : List (first.tm.Γ stack)) :
    liftFirstStacks first second
        (Function.update sourceStacks stack value) =
      Function.update
        (liftFirstStacks first second sourceStacks)
        (.inl stack) value := by
  funext target
  cases target with
  | inl target =>
      change
        Function.update sourceStacks stack value target =
          Function.update
            (liftFirstStacks first second sourceStacks)
            (.inl stack) value (.inl target)
      by_cases h : target = stack
      · subst target
        simp only [Function.update_self]
      · rw [Function.update_of_ne h]
        rw [Function.update_of_ne]
        · rfl
        · intro equality
          exact h (Sum.inl.inj equality)
  | inr target =>
      change
        [] =
          Function.update
            (liftFirstStacks first second sourceStacks)
            (.inl stack) value (.inr target)
      rw [Function.update_of_ne]
      · rfl
      · intro equality
        cases equality

/-- Updating a second-machine stack before embedding is the same as
updating the corresponding stack after embedding. -/
theorem liftSecondStacks_update
    (sourceStacks :
      ∀ stack, List (second.tm.Γ stack))
    (stack : second.tm.K)
    (value : List (second.tm.Γ stack)) :
    liftSecondStacks first second
        (Function.update sourceStacks stack value) =
      Function.update
        (liftSecondStacks first second sourceStacks)
        (.inr (.inl stack)) value := by
  funext target
  cases target with
  | inl target =>
      change
        [] =
          Function.update
            (liftSecondStacks first second sourceStacks)
            (.inr (.inl stack)) value (.inl target)
      rw [Function.update_of_ne]
      · rfl
      · intro equality
        cases equality
  | inr target =>
      cases target with
      | inl target =>
          change
            Function.update sourceStacks stack value target =
              Function.update
                (liftSecondStacks first second sourceStacks)
                (.inr (.inl stack)) value
                (.inr (.inl target))
          by_cases h : target = stack
          · subst target
            simp only [Function.update_self]
          · rw [Function.update_of_ne h]
            rw [Function.update_of_ne]
            · rfl
            · intro equality
              exact h (Sum.inl.inj
                (Sum.inr.inj equality))
      | inr target =>
          change
            [] =
              Function.update
                (liftSecondStacks first second sourceStacks)
                (.inr (.inl stack)) value
                (.inr (.inr target))
          rw [Function.update_of_ne]
          · rfl
          · intro equality
            cases equality

/-- A translated first-machine statement commutes with one TM2 statement
evaluation.  The equation includes the deliberate conversion of a source
halt into the reverse-transfer label. -/
theorem stepAux_liftFirst
    (statement :
      Turing.TM2.Stmt first.tm.Γ
        first.tm.Λ first.tm.σ)
    (state : first.tm.σ)
    (sourceStacks :
      ∀ stack, List (first.tm.Γ stack)) :
    Turing.TM2.stepAux
        (liftFirstStmt first second statement)
        (state, (second.tm.initialState, none))
        (liftFirstStacks first second sourceStacks) =
      liftFirstCfg first second
        (Turing.TM2.stepAux statement state
          sourceStacks) := by
  induction statement generalizing state sourceStacks with
  | push stack value next ih =>
      simp only [liftFirstStmt, Turing.TM2.stepAux]
      rw [← liftFirstStacks_update first second]
      exact ih _ _
  | peek stack update next ih =>
      simp only [liftFirstStmt, Turing.TM2.stepAux,
        liftFirstStacks]
      exact ih _ _
  | pop stack update next ih =>
      simp only [liftFirstStmt, Turing.TM2.stepAux,
        liftFirstStacks]
      rw [← liftFirstStacks_update first second]
      exact ih _ _
  | load update next ih =>
      simp only [liftFirstStmt, Turing.TM2.stepAux]
      exact ih _ _
  | branch test yes no yesIH noIH =>
      cases h : test state <;>
        simp [liftFirstStmt, Turing.TM2.stepAux, h,
          yesIH, noIH]
  | goto next =>
      rfl
  | halt =>
      rfl

/-- A translated second-machine statement commutes with one TM2 statement
evaluation, including final halt. -/
theorem stepAux_liftSecond
    (statement :
      Turing.TM2.Stmt second.tm.Γ
        second.tm.Λ second.tm.σ)
    (state : second.tm.σ)
    (sourceStacks :
      ∀ stack, List (second.tm.Γ stack)) :
    Turing.TM2.stepAux
        (liftSecondStmt first second statement)
        (first.tm.initialState, (state, none))
        (liftSecondStacks first second sourceStacks) =
      liftSecondCfg first second
        (Turing.TM2.stepAux statement state
          sourceStacks) := by
  induction statement generalizing state sourceStacks with
  | push stack value next ih =>
      simp only [liftSecondStmt, Turing.TM2.stepAux]
      rw [← liftSecondStacks_update first second]
      exact ih _ _
  | peek stack update next ih =>
      simp only [liftSecondStmt, Turing.TM2.stepAux,
        liftSecondStacks]
      exact ih _ _
  | pop stack update next ih =>
      simp only [liftSecondStmt, Turing.TM2.stepAux,
        liftSecondStacks]
      rw [← liftSecondStacks_update first second]
      exact ih _ _
  | load update next ih =>
      simp only [liftSecondStmt, Turing.TM2.stepAux]
      exact ih _ _
  | branch test yes no yesIH noIH =>
      cases h : test state <;>
        simp [liftSecondStmt, Turing.TM2.stepAux, h,
          yesIH, noIH]
  | goto next =>
      rfl
  | halt =>
      rfl

/-- One full program step from an embedded, non-halting first-machine
configuration is exactly the embedded first-machine step. -/
theorem step_liftFirst_some
    (transfer :
      TransferLabel
          (second.tm.Γ second.tm.k₀) →
        Turing.TM2.Stmt
          (StackAlphabet first second)
          (Label first second)
          (State first second))
    (label : first.tm.Λ)
    (state : first.tm.σ)
    (sourceStacks :
      ∀ stack, List (first.tm.Γ stack)) :
    Turing.TM2.step
        (program first second transfer)
        (liftFirstCfg first second
          { l := some label
            var := state
            stk := sourceStacks }) =
      Option.map (liftFirstCfg first second)
        (Turing.TM2.step first.tm.m
          { l := some label
            var := state
            stk := sourceStacks }) := by
  simp only [liftFirstCfg, Turing.TM2.step,
    program, Option.map_some]
  rw [stepAux_liftFirst first second]
  rfl

/-- One full program step commutes with the second-machine embedding,
including the case where the second machine has halted. -/
theorem step_liftSecond
    (transfer :
      TransferLabel
          (second.tm.Γ second.tm.k₀) →
        Turing.TM2.Stmt
          (StackAlphabet first second)
          (Label first second)
          (State first second))
    (configuration :
      Turing.TM2.Cfg second.tm.Γ
        second.tm.Λ second.tm.σ) :
    Turing.TM2.step
        (program first second transfer)
        (liftSecondCfg first second configuration) =
      Option.map (liftSecondCfg first second)
        (Turing.TM2.step second.tm.m
          configuration) := by
  cases configuration with
  | mk label state sourceStacks =>
      cases label with
      | none =>
          rfl
      | some label =>
          simp only [liftSecondCfg, Turing.TM2.step,
            program, Option.map_some]
          rw [stepAux_liftSecond first second]
          rfl

/-- The combined machine's initial configuration is exactly the embedded
initial configuration of the first machine. -/
theorem initList_machine
    (transfer :
      TransferLabel
          (second.tm.Γ second.tm.k₀) →
        Turing.TM2.Stmt
          (StackAlphabet first second)
          (Label first second)
          (State first second))
    (input :
      List (first.tm.Γ first.tm.k₀)) :
    Turing.initList
        (machine first second transfer) input =
      liftFirstCfg first second
        (Turing.initList first.tm input) := by
  unfold Turing.initList liftFirstCfg
  congr 1
  funext target
  cases target with
  | inl target =>
      by_cases h : target = first.tm.k₀
      · subst target
        simp [machine, inputStack, liftFirstStacks]
        change input = input
        rfl
      · simp [machine, inputStack,
          liftFirstStacks, h]
  | inr target =>
      simp [machine, inputStack, liftFirstStacks]

/-- The combined machine's final configuration is exactly the embedded
final configuration of the second machine. -/
theorem haltList_machine
    (transfer :
      TransferLabel
          (second.tm.Γ second.tm.k₀) →
        Turing.TM2.Stmt
          (StackAlphabet first second)
          (Label first second)
          (State first second))
    (output :
      List (second.tm.Γ second.tm.k₁)) :
    Turing.haltList
        (machine first second transfer) output =
      liftSecondCfg first second
        (Turing.haltList second.tm output) := by
  unfold Turing.haltList liftSecondCfg
  congr 1
  funext target
  cases target with
  | inl target =>
      simp [machine, outputStack, liftSecondStacks]
  | inr target =>
      cases target with
      | inl target =>
          by_cases h : target = second.tm.k₁
          · subst target
            simp [machine, outputStack, liftSecondStacks]
            change output = output
            rfl
          · simp [machine, outputStack,
              liftSecondStacks, h]
      | inr target =>
          simp [machine, outputStack, liftSecondStacks]

end Layout

end Undec.Core.Holant.Complexity.TM2Composition
