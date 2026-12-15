module

public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# Auditable embedding of a finite TM2 as a returning subroutine

An unbounded traversal must be able to invoke an already audited machine
once per frame without reproving that machine's internal transition system.
This module supplies that control-flow bridge.

The caller chooses an outer stack family, outer labels, outer state, and a
return label.  Inner stacks and labels are placed in a disjoint namespace.
Every inner statement preserves the complete outer configuration; an inner
halt is translated to the chosen outer return label.  The exact fixed-time
run transport is proved from one-step commutation.

This is deliberately not a compiler for a free algorithm syntax.  It is a
small finite-machine layout theorem used when a concrete host machine has an
explicit subroutine call site and return invariant.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2Subroutine

open Turing

variable (inner : Turing.FinTM2)
variable {OuterStack OuterLabel OuterState : Type}
variable [DecidableEq OuterStack]

local instance : DecidableEq inner.K :=
  inner.kDecidableEq

/-- Disjoint caller and inner-machine stacks. -/
abbrev Stack (OuterStack : Type) :=
  OuterStack ⊕ inner.K

/-- Caller stacks retain their supplied alphabets; inner stacks retain the
inner machine's exact dependent alphabets. -/
abbrev StackAlphabet
    (outerAlphabet : OuterStack → Type) :
    Stack inner OuterStack → Type
  | .inl stack => outerAlphabet stack
  | .inr stack => inner.Γ stack

/-- Disjoint caller and inner-machine labels. -/
abbrev Label (OuterLabel : Type) :=
  OuterLabel ⊕ inner.Λ

/-- Caller and inner finite states are retained independently. -/
abbrev State (OuterState : Type) :=
  OuterState × inner.σ

/-- Translate an inner statement into the disjoint host layout.  Halting
returns to the supplied outer label. -/
def liftInnerStmt
    (outerAlphabet : OuterStack → Type)
    (returnLabel : OuterLabel) :
    Turing.TM2.Stmt inner.Γ inner.Λ inner.σ →
      Turing.TM2.Stmt
        (StackAlphabet inner outerAlphabet)
        (Label inner OuterLabel)
        (State inner OuterState)
  | .push stack value next =>
      .push (.inr stack)
        (fun state => value state.2)
        (liftInnerStmt outerAlphabet returnLabel next)
  | .peek stack update next =>
      .peek (.inr stack)
        (fun state value =>
          (state.1, update state.2 value))
        (liftInnerStmt outerAlphabet returnLabel next)
  | .pop stack update next =>
      .pop (.inr stack)
        (fun state value =>
          (state.1, update state.2 value))
        (liftInnerStmt outerAlphabet returnLabel next)
  | .load update next =>
      .load
        (fun state =>
          (state.1, update state.2))
        (liftInnerStmt outerAlphabet returnLabel next)
  | .branch test yes no =>
      .branch (fun state => test state.2)
        (liftInnerStmt outerAlphabet returnLabel yes)
        (liftInnerStmt outerAlphabet returnLabel no)
  | .goto next =>
      .goto fun state =>
        .inr (next state.2)
  | .halt =>
      .goto fun _ => .inl returnLabel

/-- Assemble a caller program with the translated inner program. -/
def program
    (outerAlphabet : OuterStack → Type)
    (returnLabel : OuterLabel)
    (outerProgram :
      OuterLabel →
        Turing.TM2.Stmt
          (StackAlphabet inner outerAlphabet)
          (Label inner OuterLabel)
          (State inner OuterState)) :
    Label inner OuterLabel →
      Turing.TM2.Stmt
        (StackAlphabet inner outerAlphabet)
        (Label inner OuterLabel)
        (State inner OuterState)
  | .inl label => outerProgram label
  | .inr label =>
      liftInnerStmt inner outerAlphabet
        returnLabel (inner.m label)

/-- Combine arbitrary caller stacks with an exact inner stack family. -/
def liftStacks
    (outerAlphabet : OuterStack → Type)
    (outerStacks :
      ∀ stack, List (outerAlphabet stack))
    (innerStacks :
      ∀ stack, List (inner.Γ stack)) :
    ∀ stack : Stack inner OuterStack,
      List (StackAlphabet inner outerAlphabet stack)
  | .inl stack => outerStacks stack
  | .inr stack => innerStacks stack

@[simp]
theorem liftStacks_update_outer
    (outerAlphabet : OuterStack → Type)
    (outerStacks :
      ∀ stack, List (outerAlphabet stack))
    (innerStacks :
      ∀ stack, List (inner.Γ stack))
    (stack : OuterStack)
    (replacement : List (outerAlphabet stack)) :
    liftStacks inner outerAlphabet
        (Function.update
          outerStacks stack replacement)
        innerStacks =
      Function.update
        (liftStacks inner outerAlphabet
          outerStacks innerStacks)
        (.inl stack) replacement := by
  funext target
  cases target with
  | inl target =>
      change
        Function.update outerStacks
            stack replacement target =
          Function.update
            (liftStacks inner outerAlphabet
              outerStacks innerStacks)
            (.inl stack) replacement
            (.inl target)
      by_cases htarget : target = stack
      · subst target
        simp only [Function.update_self]
      · rw [Function.update_of_ne htarget]
        rw [Function.update_of_ne]
        · rfl
        · intro equality
          exact htarget (Sum.inl.inj equality)
  | inr target =>
      change
        innerStacks target =
          Function.update
            (liftStacks inner outerAlphabet
              outerStacks innerStacks)
            (.inl stack) replacement
            (.inr target)
      rw [Function.update_of_ne]
      · rfl
      · intro equality
        cases equality

@[simp]
theorem liftStacks_update_inner
    (outerAlphabet : OuterStack → Type)
    (outerStacks :
      ∀ stack, List (outerAlphabet stack))
    (innerStacks :
      ∀ stack, List (inner.Γ stack))
    (stack : inner.K)
    (replacement : List (inner.Γ stack)) :
    liftStacks inner outerAlphabet
        outerStacks
        (Function.update
          innerStacks stack replacement) =
      Function.update
        (liftStacks inner outerAlphabet
          outerStacks innerStacks)
        (.inr stack) replacement := by
  funext target
  cases target with
  | inl target =>
      change
        outerStacks target =
          Function.update
            (liftStacks inner outerAlphabet
              outerStacks innerStacks)
            (.inr stack) replacement
            (.inl target)
      rw [Function.update_of_ne]
      · rfl
      · intro equality
        cases equality
  | inr target =>
      change
        Function.update innerStacks
            stack replacement target =
          Function.update
            (liftStacks inner outerAlphabet
              outerStacks innerStacks)
            (.inr stack) replacement
            (.inr target)
      by_cases htarget : target = stack
      · subst target
        simp only [Function.update_self]
      · rw [Function.update_of_ne htarget]
        rw [Function.update_of_ne]
        · rfl
        · intro equality
          exact htarget (Sum.inr.inj equality)

/-- Embed an inner configuration while retaining an arbitrary caller state
and complete caller stack family.  A halted inner configuration is the
active outer return configuration. -/
def liftCfg
    (outerAlphabet : OuterStack → Type)
    (returnLabel : OuterLabel)
    (outerState : OuterState)
    (outerStacks :
      ∀ stack, List (outerAlphabet stack))
    (configuration :
      Turing.TM2.Cfg inner.Γ
        inner.Λ inner.σ) :
    Turing.TM2.Cfg
      (StackAlphabet inner outerAlphabet)
      (Label inner OuterLabel)
      (State inner OuterState) where
  l :=
    match configuration.l with
    | some label => some (.inr label)
    | none => some (.inl returnLabel)
  var := (outerState, configuration.var)
  stk :=
    liftStacks inner outerAlphabet
      outerStacks configuration.stk

/-- Statement evaluation commutes with the returning inner embedding. -/
theorem stepAux_liftInner
    (outerAlphabet : OuterStack → Type)
    (returnLabel : OuterLabel)
    (statement :
      Turing.TM2.Stmt inner.Γ
        inner.Λ inner.σ)
    (outerState : OuterState)
    (outerStacks :
      ∀ stack, List (outerAlphabet stack))
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack, List (inner.Γ stack)) :
    Turing.TM2.stepAux
        (liftInnerStmt inner outerAlphabet
          returnLabel statement)
        (outerState, innerState)
        (liftStacks inner outerAlphabet
          outerStacks innerStacks) =
      liftCfg inner outerAlphabet returnLabel
        outerState outerStacks
        (Turing.TM2.stepAux statement
          innerState innerStacks) := by
  induction statement generalizing
      innerState innerStacks with
  | push stack value next induction =>
      simp only [liftInnerStmt,
        Turing.TM2.stepAux]
      rw [← liftStacks_update_inner
        inner outerAlphabet]
      exact induction _ _
  | peek stack update next induction =>
      simp only [liftInnerStmt,
        Turing.TM2.stepAux, liftStacks]
      exact induction _ _
  | pop stack update next induction =>
      simp only [liftInnerStmt,
        Turing.TM2.stepAux, liftStacks]
      rw [← liftStacks_update_inner
        inner outerAlphabet]
      exact induction _ _
  | load update next induction =>
      simp only [liftInnerStmt,
        Turing.TM2.stepAux]
      exact induction _ _
  | branch test yes no yesIH noIH =>
      cases htest : test innerState <;>
        simp [liftInnerStmt, Turing.TM2.stepAux,
          htest, yesIH, noIH]
  | goto next =>
      rfl
  | halt =>
      rfl

/-- One active inner-program step is exactly one combined-program step. -/
theorem step_liftInner_some
    (outerAlphabet : OuterStack → Type)
    (returnLabel : OuterLabel)
    (outerProgram :
      OuterLabel →
        Turing.TM2.Stmt
          (StackAlphabet inner outerAlphabet)
          (Label inner OuterLabel)
          (State inner OuterState))
    (label : inner.Λ)
    (outerState : OuterState)
    (outerStacks :
      ∀ stack, List (outerAlphabet stack))
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack, List (inner.Γ stack)) :
    Turing.TM2.step
        (program inner outerAlphabet
          returnLabel outerProgram)
        (liftCfg inner outerAlphabet returnLabel
          outerState outerStacks
          { l := some label
            var := innerState
            stk := innerStacks }) =
      Option.map
        (liftCfg inner outerAlphabet returnLabel
          outerState outerStacks)
        (Turing.TM2.step inner.m
          { l := some label
            var := innerState
            stk := innerStacks }) := by
  simp only [liftCfg, Turing.TM2.step,
    program, Option.map_some]
  rw [stepAux_liftInner inner outerAlphabet]
  rfl

/-- Successful inner steps commute with the complete returning
embedding. -/
theorem step_simulation
    (outerAlphabet : OuterStack → Type)
    (returnLabel : OuterLabel)
    (outerProgram :
      OuterLabel →
        Turing.TM2.Stmt
          (StackAlphabet inner outerAlphabet)
          (Label inner OuterLabel)
          (State inner OuterState))
    (outerState : OuterState)
    (outerStacks :
      ∀ stack, List (outerAlphabet stack))
    {start finish :
      Turing.TM2.Cfg inner.Γ
        inner.Λ inner.σ}
    (step :
      inner.step start = some finish) :
    Turing.TM2.step
        (program inner outerAlphabet
          returnLabel outerProgram)
        (liftCfg inner outerAlphabet returnLabel
          outerState outerStacks start) =
      some
        (liftCfg inner outerAlphabet returnLabel
          outerState outerStacks finish) := by
  cases start with
  | mk label innerState innerStacks =>
      cases label with
      | none =>
          simp [Turing.FinTM2.step,
            Turing.TM2.step] at step
      | some label =>
          change
            Turing.TM2.step inner.m
                { l := some label
                  var := innerState
                  stk := innerStacks } =
              some finish at step
          have commute :=
            step_liftInner_some inner outerAlphabet
              returnLabel outerProgram label
              outerState outerStacks
              innerState innerStacks
          rw [step] at commute
          exact commute

/-- A complete bounded inner run transports with exactly the same step
bound while retaining every caller stack and returning to the chosen
caller label. -/
def evalsInTime
    (outerAlphabet : OuterStack → Type)
    (returnLabel : OuterLabel)
    (outerProgram :
      OuterLabel →
        Turing.TM2.Stmt
          (StackAlphabet inner outerAlphabet)
          (Label inner OuterLabel)
          (State inner OuterState))
    (outerState : OuterState)
    (outerStacks :
      ∀ stack, List (outerAlphabet stack))
    {start finish :
      Turing.TM2.Cfg inner.Γ
        inner.Λ inner.σ}
    {time : ℕ}
    (run :
      StateTransition.EvalsToInTime
        inner.step start
        (some finish) time) :
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (program inner outerAlphabet
          returnLabel outerProgram))
      (liftCfg inner outerAlphabet returnLabel
        outerState outerStacks start)
      (some
        (liftCfg inner outerAlphabet returnLabel
          outerState outerStacks finish))
      time :=
  TM2Composition.transportEvalsToInTime
    inner.step
    (Turing.TM2.step
      (program inner outerAlphabet
        returnLabel outerProgram))
    (liftCfg inner outerAlphabet returnLabel
      outerState outerStacks)
    (step_simulation inner outerAlphabet
      returnLabel outerProgram
      outerState outerStacks)
    run

end Undec.Core.Holant.Complexity.TM2Subroutine
