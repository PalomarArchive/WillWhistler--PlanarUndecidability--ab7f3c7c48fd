module

public import Undec.Core.Holant.Complexity.TM2.ProductMapSecond.Representation

/-!
# Local transitions of the retained-context host

Every caller transition is stated explicitly.  Client transitions are not
reproved here; they cross the returning-subroutine boundary in `Call`.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductMapSecond

open Turing

noncomputable section

variable {Input Output : Type}
variable {inputEncoding : BitEncoding Input}
variable {outputEncoding : BitEncoding Output}
variable {function : Input → Output}

variable (witness :
  ClientWitness inputEncoding outputEncoding function)

/-! ## Product-prefix parsing -/

theorem step_contextToken_payload
    (buffer : OuterState)
    (bit : Bool)
    (remaining contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .contextToken) buffer
          (false :: bit :: remaining)
          contextReverse argumentReverse
          resultReverse output innerState innerStacks) =
      some
        (cfg witness (.inl .contextPayload)
          (some false) (bit :: remaining)
          contextReverse argumentReverse
          resultReverse output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg, storeOuter]
  rfl

theorem step_contextPayload
    (buffer : OuterState)
    (bit : Bool)
    (remaining contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .contextPayload) buffer
          (bit :: remaining)
          contextReverse argumentReverse
          resultReverse output innerState innerStacks) =
      some
        (cfg witness (.inl .contextToken)
          (some bit) remaining
          (bit :: contextReverse) argumentReverse
          resultReverse output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg, storeOuter]
  rfl

theorem step_contextToken_delimiter
    (buffer : OuterState)
    (remaining contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .contextToken) buffer
          (true :: remaining)
          contextReverse argumentReverse
          resultReverse output innerState innerStacks) =
      some
        (cfg witness (.inl .reverseArgument)
          (some true) remaining
          contextReverse argumentReverse
          resultReverse output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg, storeOuter]
  rfl

/-! ## Client-input preparation -/

theorem step_reverseArgument_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .reverseArgument) buffer
          (bit :: remaining)
          contextReverse argumentReverse
          resultReverse output innerState innerStacks) =
      some
        (cfg witness (.inl .reverseArgument)
          (some bit) remaining contextReverse
          (bit :: argumentReverse)
          resultReverse output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg, storeOuter]
  rfl

theorem step_reverseArgument_nil
    (buffer : OuterState)
    (contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .reverseArgument) buffer
          [] contextReverse argumentReverse
          resultReverse output innerState innerStacks) =
      some
        (cfg witness (.inl .restoreArgument)
          none [] contextReverse argumentReverse
          resultReverse output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg, storeOuter]
  rfl

theorem step_restoreArgument_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining contextReverse
      resultReverse output innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .restoreArgument) buffer
          [] contextReverse (bit :: remaining)
          resultReverse output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .restoreArgument)
          (some bit) [] contextReverse remaining
          resultReverse output
          (inner witness).initialState
          (initInnerStacks witness
            (bit :: innerInput))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg, storeOuter]
  rfl

theorem step_restoreArgument_nil
    (buffer : OuterState)
    (contextReverse resultReverse output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .restoreArgument) buffer
          [] contextReverse [] resultReverse output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inr (inner witness).main)
          none [] contextReverse []
          resultReverse output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg]
  rfl

/-! ## Client-output collection -/

theorem step_collect_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining contextReverse resultReverse
      output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .collect) buffer
          [] contextReverse [] resultReverse output
          (inner witness).initialState
          (haltInnerStacks witness
            (bit :: remaining))) =
      some
        (cfg witness (.inl .collect)
          (some bit) [] contextReverse []
          (bit :: resultReverse) output
          (inner witness).initialState
          (haltInnerStacks witness remaining)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg, storeInnerOutput]
  rfl

theorem step_collect_nil
    (buffer : OuterState)
    (contextReverse resultReverse
      output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .collect) buffer
          [] contextReverse [] resultReverse output
          (inner witness).initialState
          (haltInnerStacks witness [])) =
      some
        (cfg witness (.inl .emitResult)
          none [] contextReverse [] resultReverse output
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg, storeInnerOutput,
    emptyInnerStacks]
  rfl

/-! ## Product-output emission -/

theorem step_emitResult_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining contextReverse output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .emitResult) buffer
          [] contextReverse [] (bit :: remaining) output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .emitResult)
          (some bit) [] contextReverse [] remaining
          (bit :: output)
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg]
  rfl

theorem step_emitResult_nil
    (buffer : OuterState)
    (contextReverse output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .emitResult) buffer
          [] contextReverse [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .pushDelimiter)
          none [] contextReverse [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg]
  rfl

theorem step_pushDelimiter
    (buffer : OuterState)
    (contextReverse output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .pushDelimiter) buffer
          [] contextReverse [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .emitContext) buffer
          [] contextReverse [] []
          (true :: output)
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg]
  rfl

theorem step_emitContext_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .emitContext) buffer
          [] (bit :: remaining) [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .emitContext)
          (some bit) [] remaining [] []
          (false :: bit :: output)
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, TM2Subroutine.program,
    outerProgram, cfg]
  rfl

theorem step_emitContext_nil
    (buffer : OuterState)
    (output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .emitContext) buffer
          [] [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (Turing.haltList
          (machine witness) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine,
    TM2Subroutine.program,
    outerProgram, cfg, resetState,
    storeOuter]
  congr 2
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

end

end Undec.Core.Holant.Complexity.TM2ProductMapSecond
