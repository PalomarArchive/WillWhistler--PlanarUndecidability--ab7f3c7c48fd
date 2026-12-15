module

public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Representation

/-!
# Local transitions of the indexed retained-row host

Every caller-visible transition is stated against the complete outer/client
stack invariant.  In particular, counter reversal and carry propagation
occupy distinct stacks and labels, so the local equations already expose
that neither private phase can leak into a client call or row boundary.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow

open Turing

noncomputable section

variable {Retained Entry Result : Type}
variable {retainedEncoding : BitEncoding Retained}
variable {entryEncoding : BitEncoding Entry}
variable {resultEncoding : BitEncoding Result}
variable {transform :
  Retained × (ℕ × Entry) → Result}

variable (witness :
  EntryWitness retainedEncoding entryEncoding
    resultEncoding transform)

/-! ## Initial configuration and framing parsers -/

theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList (machine witness) word =
      cfg witness (.inl .initialise) none
        word [] [] [] [] [] [] [] []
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
          input [] [] [] [] [] [] [] []
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .firstToken) none
          input [] [] [] [] [] [] [] [true, true]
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
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .firstToken) buffer
          (false :: bit :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .firstPayload) (some false)
          (bit :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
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
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .firstPayload) buffer
          (bit :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .firstToken) (some bit)
          remaining (bit :: retainedReverse)
          retainedScratch entryReverse index
          indexReverse carry resultReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_firstToken_delimiter
    (buffer : OuterState)
    (remaining retainedReverse retainedScratch
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .firstToken) buffer
          (true :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listToken) (some true)
          remaining retainedReverse retainedScratch
          entryReverse index indexReverse carry
          resultReverse output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_listToken_payload
    (buffer : OuterState)
    (bit : Bool)
    (remaining retainedReverse retainedScratch
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listToken) buffer
          (false :: bit :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listPayload) (some false)
          (bit :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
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
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listPayload) buffer
          (bit :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listToken) (some bit)
          remaining retainedReverse retainedScratch
          (bit :: entryReverse) index indexReverse
          carry resultReverse output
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
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listToken) buffer
          (true :: second :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listControl) (some true)
          (second :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_listControl_separator
    (buffer : OuterState)
    (remaining retainedReverse retainedScratch
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listControl) buffer
          (false :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .moveEntry) (some false)
          remaining retainedReverse retainedScratch
          entryReverse index indexReverse carry
          resultReverse output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_listControl_finish
    (buffer : OuterState)
    (remaining retainedReverse retainedScratch
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listControl) buffer
          (true :: remaining)
          retainedReverse retainedScratch entryReverse
          index indexReverse carry resultReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .dropRetained) (some true)
          remaining retainedReverse retainedScratch
          entryReverse index indexReverse carry
          resultReverse output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-! ## Entry and index input construction -/

theorem step_moveEntry_cons
    (buffer : OuterState)
    (bit : Bool) (stored input retainedReverse
      index output innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .moveEntry) buffer input
          retainedReverse [] (bit :: stored)
          index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .moveEntry) (some bit) input
          retainedReverse [] stored index [] [] []
          output (inner witness).initialState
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
    (input retainedReverse index output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .moveEntry) buffer input
          retainedReverse [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .reverseIndex) none input
          retainedReverse [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_reverseIndex_cons
    (buffer : OuterState)
    (bit : Bool) (bits stored input retainedReverse
      output innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .reverseIndex) buffer input
          retainedReverse [] [] (bit :: bits)
          stored [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .reverseIndex) (some bit) input
          retainedReverse [] [] bits (bit :: stored)
          [] [] output (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_reverseIndex_nil
    (buffer : OuterState)
    (stored input retainedReverse output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .reverseIndex) buffer input
          retainedReverse [] [] [] stored [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .pushIndexDelimiter) none input
          retainedReverse [] [] [] stored [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_pushIndexDelimiter
    (buffer : OuterState)
    (input retainedReverse indexReverse output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .pushIndexDelimiter) buffer
          input retainedReverse [] [] [] indexReverse
          [] [] output (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .buildIndex) buffer
          input retainedReverse [] [] [] indexReverse
          [] [] output (inner witness).initialState
          (initInnerStacks witness
            (true :: innerInput))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg]
  congr 3
  exact
    initInnerStacks_push witness true innerInput

theorem step_buildIndex_cons
    (buffer : OuterState)
    (bit : Bool)
    (stored input retainedReverse index output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .buildIndex) buffer input
          retainedReverse [] [] index (bit :: stored)
          [] [] output (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .buildIndex) (some bit) input
          retainedReverse [] [] (bit :: index) stored
          [] [] output (inner witness).initialState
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

theorem step_buildIndex_nil
    (buffer : OuterState)
    (input retainedReverse index output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .buildIndex) buffer input
          retainedReverse [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .buildRetained) none input
          retainedReverse [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (true :: innerInput))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  congr 3
  exact
    initInnerStacks_push witness true innerInput

theorem step_buildRetained_cons
    (buffer : OuterState)
    (bit : Bool)
    (stored input retainedScratch index output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .buildRetained) buffer input
          (bit :: stored) retainedScratch [] index
          [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .buildRetained) (some bit) input
          stored (bit :: retainedScratch) [] index
          [] [] [] output
          (inner witness).initialState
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
    (input retainedScratch index output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .buildRetained) buffer input
          [] retainedScratch [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .restoreRetained) none input
          [] retainedScratch [] index [] [] [] output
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
    (stored input retainedReverse index output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .restoreRetained) buffer input
          retainedReverse (bit :: stored) [] index
          [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .restoreRetained) (some bit)
          input (bit :: retainedReverse) stored [] index
          [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_restoreRetained_nil
    (buffer : OuterState)
    (input retainedReverse index output
      innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .restoreRetained) buffer input
          retainedReverse [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inr (inner witness).main) none input
          retainedReverse [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-! ## Client result collection and framing -/

theorem step_collect_cons
    (buffer : OuterState)
    (bit : Bool) (bits input retainedReverse index
      stored output : List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .collect) buffer input
          retainedReverse [] [] index [] []
          stored output innerState
          (haltInnerStacks witness (bit :: bits))) =
      some
        (cfg witness (.inl .collect) (some bit) input
          retainedReverse [] [] index [] []
          (bit :: stored) output innerState
          (haltInnerStacks witness bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeInnerOutput]
  rfl

theorem step_collect_nil
    (buffer : OuterState)
    (input retainedReverse index stored output :
      List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .collect) buffer input
          retainedReverse [] [] index [] []
          stored output innerState
          (haltInnerStacks witness [])) =
      some
        (cfg witness (.inl .beginFrame) none input
          retainedReverse [] [] index [] []
          stored output innerState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeInnerOutput,
    emptyInnerStacks]
  rfl

theorem step_beginFrame
    (buffer : OuterState)
    (input retainedReverse index stored output :
      List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .beginFrame) buffer input
          retainedReverse [] [] index [] []
          stored output innerState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .emitFrame) buffer input
          retainedReverse [] [] index [] []
          stored (true :: false :: output)
          innerState (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg]
  rfl

theorem step_emitFrame_cons
    (buffer : OuterState)
    (bit : Bool)
    (stored input retainedReverse index output :
      List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .emitFrame) buffer input
          retainedReverse [] [] index [] []
          (bit :: stored) output innerState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .emitFrame) (some bit) input
          retainedReverse [] [] index [] [] stored
          (false :: bit :: output) innerState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_emitFrame_nil
    (buffer : OuterState)
    (input retainedReverse index output : List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .emitFrame) buffer input
          retainedReverse [] [] index [] [] [] output
          innerState (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .increment) none input
          retainedReverse [] [] index [] [] [] output
          innerState (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-! ## Canonical counter increment -/

theorem step_increment_nil
    (buffer : OuterState)
    (input retainedReverse carry output : List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .increment) buffer input
          retainedReverse [] [] [] [] carry [] output
          innerState (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .restoreCarry) none input
          retainedReverse [] [] [true] [] carry []
          output innerState (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_increment_false
    (buffer : OuterState)
    (bits input retainedReverse carry output :
      List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .increment) buffer input
          retainedReverse [] [] (false :: bits) []
          carry [] output innerState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .restoreCarry) (some false)
          input retainedReverse [] [] (true :: bits) []
          carry [] output innerState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_increment_true
    (buffer : OuterState)
    (bits input retainedReverse carry output :
      List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .increment) buffer input
          retainedReverse [] [] (true :: bits) []
          carry [] output innerState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .increment) (some true) input
          retainedReverse [] [] bits []
          (true :: carry) [] output innerState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_restoreCarry_cons
    (buffer : OuterState)
    (marker : Bool)
    (markers input retainedReverse index output :
      List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .restoreCarry) buffer input
          retainedReverse [] [] index []
          (marker :: markers) [] output innerState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .restoreCarry) (some marker)
          input retainedReverse [] [] (false :: index) []
          markers [] output innerState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_restoreCarry_nil
    (buffer : OuterState)
    (input retainedReverse index output : List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .restoreCarry) buffer input
          retainedReverse [] [] index [] [] [] output
          innerState (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .listToken) none input
          retainedReverse [] [] index [] [] [] output
          innerState (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter, clearOuter]
  rfl

/-! ## Final private-stack cleanup -/

theorem step_dropRetained_cons
    (buffer : OuterState)
    (bit : Bool) (stored index output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .dropRetained) buffer []
          (bit :: stored) [] [] index [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .dropRetained) (some bit) []
          stored [] [] index [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_dropRetained_nil
    (buffer : OuterState)
    (index output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .dropRetained) buffer []
          [] [] [] index [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .dropIndex) none []
          [] [] [] index [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_dropIndex_cons
    (buffer : OuterState)
    (bit : Bool) (stored output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .dropIndex) buffer []
          [] [] [] (bit :: stored) [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .dropIndex) (some bit) []
          [] [] [] stored [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

theorem step_dropIndex_nil
    (buffer : OuterState)
    (output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .dropIndex) buffer []
          [] [] [] [] [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (Turing.haltList (machine witness) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter,
    resetState, rowStacks]
  congr 2
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
