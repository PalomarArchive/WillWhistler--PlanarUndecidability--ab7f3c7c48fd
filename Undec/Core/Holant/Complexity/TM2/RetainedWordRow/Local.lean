module

public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow.Representation

/-!
# Local transitions of the generic retained-value row host

Every caller-visible transition is stated against the full outer/client
stack invariant.  The equations involving client input and output use only
the standard alphabet equivalences and standard initial/halted stack
families from the supplied witness.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2RetainedWordRow

open Turing

noncomputable section

variable {Retained Entry Result : Type}
variable {retainedEncoding : BitEncoding Retained}
variable {entryEncoding : BitEncoding Entry}
variable {resultEncoding : BitEncoding Result}
variable {transform :
  Retained × Entry → Result}

variable (witness :
  EntryWitness retainedEncoding entryEncoding
    resultEncoding transform)

/-! ## Initial configuration and outer framing -/

theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList (machine witness) word =
      cfg witness (.inl .initialise) none
        word [] [] [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness) := by
  unfold Turing.initList cfg rowStacks
    machine emptyInnerStacks
  congr 1
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

theorem step_initialise
    (input : List Bool) :
    (machine witness).step
        (cfg witness (.inl .initialise) none
          input [] [] [] [] []
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .firstToken) none
          input [] [] [] [] [true, true]
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg]
  rfl

theorem step_firstToken_payload
    (buffer : OuterState)
    (bit : Bool)
    (remaining retainedReverse retainedScratch
      entryReverse resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .firstToken) buffer
          (false :: bit :: remaining)
          retainedReverse retainedScratch
          entryReverse resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .firstPayload)
          (some false) (bit :: remaining)
          retainedReverse retainedScratch
          entryReverse resultReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_firstPayload
    (buffer : OuterState)
    (bit : Bool)
    (remaining retainedReverse retainedScratch
      entryReverse resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .firstPayload) buffer
          (bit :: remaining)
          retainedReverse retainedScratch
          entryReverse resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .firstToken) (some bit)
          remaining (bit :: retainedReverse)
          retainedScratch entryReverse resultReverse
          output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_firstToken_delimiter
    (buffer : OuterState)
    (remaining retainedReverse retainedScratch
      entryReverse resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .firstToken) buffer
          (true :: remaining)
          retainedReverse retainedScratch
          entryReverse resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listToken) (some true)
          remaining retainedReverse retainedScratch
          entryReverse resultReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_listToken_payload
    (buffer : OuterState)
    (bit : Bool)
    (remaining retainedReverse retainedScratch
      entryReverse resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listToken) buffer
          (false :: bit :: remaining)
          retainedReverse retainedScratch
          entryReverse resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listPayload)
          (some false) (bit :: remaining)
          retainedReverse retainedScratch
          entryReverse resultReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_listPayload
    (buffer : OuterState)
    (bit : Bool)
    (remaining retainedReverse retainedScratch
      entryReverse resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listPayload) buffer
          (bit :: remaining)
          retainedReverse retainedScratch
          entryReverse resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listToken) (some bit)
          remaining retainedReverse retainedScratch
          (bit :: entryReverse) resultReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_listToken_control
    (buffer : OuterState)
    (second : Bool)
    (remaining retainedReverse retainedScratch
      entryReverse resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listToken) buffer
          (true :: second :: remaining)
          retainedReverse retainedScratch
          entryReverse resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listControl)
          (some true) (second :: remaining)
          retainedReverse retainedScratch
          entryReverse resultReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_listControl_separator
    (buffer : OuterState)
    (remaining retainedReverse entryReverse
      output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .listControl) buffer
          (false :: remaining)
          retainedReverse [] entryReverse [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .moveEntry) (some false)
          remaining retainedReverse [] entryReverse
          [] output (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_listControl_finish
    (buffer : OuterState)
    (retainedReverse output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .listControl) buffer
          [true] retainedReverse [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .dropRetained) (some true)
          [] retainedReverse [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-! ## Client-input preparation -/

theorem step_moveEntry_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input retainedReverse output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .moveEntry) buffer input
          retainedReverse [] (bit :: remaining) []
          output (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .moveEntry) (some bit)
          input retainedReverse [] remaining [] output
          (inner witness).initialState
          (initInnerStacks witness
            (bit :: innerInput))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  congr 3
  exact
    initInnerStacks_push witness bit innerInput

theorem step_moveEntry_nil
    (buffer : OuterState)
    (input retainedReverse output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .moveEntry) buffer input
          retainedReverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .pushDelimiter) none input
          retainedReverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_pushDelimiter
    (buffer : OuterState)
    (input retainedReverse output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .pushDelimiter) buffer input
          retainedReverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .buildRetained) buffer input
          retainedReverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (true :: innerInput))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg]
  congr 3
  exact
    initInnerStacks_push witness true innerInput

theorem step_buildRetained_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input retainedScratch output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .buildRetained) buffer input
          (bit :: remaining) retainedScratch [] []
          output (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .buildRetained) (some bit)
          input remaining (bit :: retainedScratch) [] []
          output (inner witness).initialState
          (initInnerStacks witness
            (false :: bit :: innerInput))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  congr 3
  exact
    initInnerStacks_push_two witness
      false bit innerInput

theorem step_buildRetained_nil
    (buffer : OuterState)
    (input retainedScratch output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .buildRetained) buffer input
          [] retainedScratch [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .restoreRetained) none input
          [] retainedScratch [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_restoreRetained_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input retainedReverse output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .restoreRetained) buffer input
          retainedReverse (bit :: remaining) [] []
          output (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .restoreRetained) (some bit)
          input (bit :: retainedReverse) remaining [] []
          output (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_restoreRetained_nil
    (buffer : OuterState)
    (input retainedReverse output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .restoreRetained) buffer input
          retainedReverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness
          (.inr (inner witness).main) none input
          retainedReverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-! ## Client-output collection and result framing -/

theorem step_collect_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input retainedReverse
      resultReverse output : List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .collect) buffer input
          retainedReverse [] [] resultReverse output
          innerState
          (haltInnerStacks witness
            (bit :: remaining))) =
      some
        (cfg witness (.inl .collect) (some bit) input
          retainedReverse [] []
          (bit :: resultReverse) output innerState
          (haltInnerStacks witness remaining)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg,
    storeInnerOutput]
  rfl

theorem step_collect_nil
    (buffer : OuterState)
    (input retainedReverse resultReverse
      output : List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .collect) buffer input
          retainedReverse [] [] resultReverse output
          innerState (haltInnerStacks witness [])) =
      some
        (cfg witness (.inl .beginFrame) none input
          retainedReverse [] [] resultReverse output
          innerState (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg,
    storeInnerOutput, emptyInnerStacks]
  rfl

theorem step_beginFrame
    (buffer : OuterState)
    (input retainedReverse resultReverse
      output : List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .beginFrame) buffer input
          retainedReverse [] [] resultReverse output
          innerState (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .emitFrame) buffer input
          retainedReverse [] [] resultReverse
          (true :: false :: output)
          innerState (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg]
  rfl

theorem step_emitFrame_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input retainedReverse output :
      List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .emitFrame) buffer input
          retainedReverse [] [] (bit :: remaining)
          output innerState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .emitFrame) (some bit) input
          retainedReverse [] [] remaining
          (false :: bit :: output) innerState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_emitFrame_nil
    (buffer : OuterState)
    (input retainedReverse output : List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .emitFrame) buffer input
          retainedReverse [] [] [] output innerState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .listToken) none input
          retainedReverse [] [] [] output innerState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-! ## Final retained-value cleanup -/

theorem step_dropRetained_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .dropRetained) buffer []
          (bit :: remaining) [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .dropRetained) (some bit) []
          remaining [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_dropRetained_nil
    (buffer : OuterState)
    (output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .dropRetained) buffer []
          [] [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (Turing.haltList (machine witness) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, outerProgram,
    TM2Subroutine.program, cfg, resetState,
    rowStacks, storeOuter]
  congr 2
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

end

end Undec.Core.Holant.Complexity.TM2RetainedWordRow
