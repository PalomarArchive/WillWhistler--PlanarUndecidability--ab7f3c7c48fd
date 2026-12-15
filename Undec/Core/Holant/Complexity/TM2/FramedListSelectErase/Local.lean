module

public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase.Definition

/-!
# Local transitions for bounded framed-list select/erase

This module exposes every transition used by the canonical run.  The
equations are grouped into index parsing, list selection/copying, binary
predecessor, and final product emission.  No recursive execution or
asymptotic argument occurs here.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

open Turing

@[simp]
theorem selectEraseStacks_update_input
    (input replacement indexReverse index borrow selectedReverse
      erasedReverse output : List Bool) :
    Function.update
        (selectEraseStacks input indexReverse index borrow
          selectedReverse erasedReverse output)
        .input replacement =
      selectEraseStacks replacement indexReverse index borrow
        selectedReverse erasedReverse output := by
  funext stack
  cases stack <;> simp [selectEraseStacks]

@[simp]
theorem selectEraseStacks_update_indexReverse
    (input indexReverse replacement index borrow selectedReverse
      erasedReverse output : List Bool) :
    Function.update
        (selectEraseStacks input indexReverse index borrow
          selectedReverse erasedReverse output)
        .indexReverse replacement =
      selectEraseStacks input replacement index borrow
        selectedReverse erasedReverse output := by
  funext stack
  cases stack <;> simp [selectEraseStacks]

@[simp]
theorem selectEraseStacks_update_index
    (input indexReverse index replacement borrow selectedReverse
      erasedReverse output : List Bool) :
    Function.update
        (selectEraseStacks input indexReverse index borrow
          selectedReverse erasedReverse output)
        .index replacement =
      selectEraseStacks input indexReverse replacement borrow
        selectedReverse erasedReverse output := by
  funext stack
  cases stack <;> simp [selectEraseStacks]

@[simp]
theorem selectEraseStacks_update_borrow
    (input indexReverse index borrow replacement selectedReverse
      erasedReverse output : List Bool) :
    Function.update
        (selectEraseStacks input indexReverse index borrow
          selectedReverse erasedReverse output)
        .borrow replacement =
      selectEraseStacks input indexReverse index replacement
        selectedReverse erasedReverse output := by
  funext stack
  cases stack <;> simp [selectEraseStacks]

@[simp]
theorem selectEraseStacks_update_selectedReverse
    (input indexReverse index borrow selectedReverse replacement
      erasedReverse output : List Bool) :
    Function.update
        (selectEraseStacks input indexReverse index borrow
          selectedReverse erasedReverse output)
        .selectedReverse replacement =
      selectEraseStacks input indexReverse index borrow replacement
        erasedReverse output := by
  funext stack
  cases stack <;> simp [selectEraseStacks]

@[simp]
theorem selectEraseStacks_update_erasedReverse
    (input indexReverse index borrow selectedReverse erasedReverse
      replacement output : List Bool) :
    Function.update
        (selectEraseStacks input indexReverse index borrow
          selectedReverse erasedReverse output)
        .erasedReverse replacement =
      selectEraseStacks input indexReverse index borrow
        selectedReverse replacement output := by
  funext stack
  cases stack <;> simp [selectEraseStacks]

@[simp]
theorem selectEraseStacks_update_output
    (input indexReverse index borrow selectedReverse erasedReverse
      output replacement : List Bool) :
    Function.update
        (selectEraseStacks input indexReverse index borrow
          selectedReverse erasedReverse output)
        .output replacement =
      selectEraseStacks input indexReverse index borrow
        selectedReverse erasedReverse replacement := by
  funext stack
  cases stack <;> simp [selectEraseStacks]

/-- Standard input starts at the first product-frame token with all private
stacks empty. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg .indexToken none word [] [] [] [] [] [] := by
  unfold Turing.initList cfg selectEraseStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-! ## Index-product parsing -/

/-- A framed index payload marker starts one payload read. -/
theorem step_indexToken_payload
    (buffer : State)
    (bit : Bool)
    (remaining indexReverse index borrow selectedReverse
      erasedReverse output : List Bool) :
    machine.step
        (cfg .indexToken buffer
          (false :: bit :: remaining)
          indexReverse index borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .indexPayload (some false)
          (bit :: remaining)
          indexReverse index borrow selectedReverse
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- The product delimiter ends the encoded index. -/
theorem step_indexToken_delimiter
    (buffer : State)
    (remaining indexReverse index borrow selectedReverse
      erasedReverse output : List Bool) :
    machine.step
        (cfg .indexToken buffer
          (true :: remaining)
          indexReverse index borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .restoreIndex (some true)
          remaining indexReverse index borrow selectedReverse
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- One decoded index bit is pushed onto reverse storage. -/
theorem step_indexPayload
    (buffer : State)
    (bit : Bool)
    (remaining indexReverse index borrow selectedReverse
      erasedReverse output : List Bool) :
    machine.step
        (cfg .indexPayload buffer
          (bit :: remaining)
          indexReverse index borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .indexToken (some bit)
          remaining (bit :: indexReverse) index borrow
          selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- One reverse-stored index bit is restored in little-endian order. -/
theorem step_restoreIndex_cons
    (buffer : State)
    (bit : Bool)
    (remaining input index borrow selectedReverse
      erasedReverse output : List Bool) :
    machine.step
        (cfg .restoreIndex buffer input
          (bit :: remaining) index borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .restoreIndex (some bit) input
          remaining (bit :: index) borrow selectedReverse
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- Empty index-reversal storage begins the bounded list scan. -/
theorem step_restoreIndex_nil
    (buffer : State)
    (input index borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .restoreIndex buffer input []
          index borrow selectedReverse erasedReverse output) =
      some
        (cfg .listStart none input []
          index borrow selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-! ## Selection and physical list scanning -/

/-- A positive retained index selects the keep-and-decrement branch. -/
theorem step_listStart_positive
    (buffer : State)
    (head : Bool)
    (input indexTail borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .listStart buffer input []
          (head :: indexTail) borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .keepToken (some head) input []
          (head :: indexTail) borrow selectedReverse
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- A zero retained index seeds the reverse optional-selected word with
the `some` tag and starts payload capture. -/
theorem step_listStart_zero
    (buffer : State)
    (input borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .listStart buffer input [] []
          borrow selectedReverse erasedReverse output) =
      some
        (cfg .takeToken none input [] []
          borrow (true :: selectedReverse)
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- Selected-element payload framing begins one payload read. -/
theorem step_takeToken_payload
    (buffer : State)
    (bit : Bool)
    (remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .takeToken buffer
          (false :: bit :: remaining) [] []
          borrow selectedReverse erasedReverse output) =
      some
        (cfg .takePayload (some false)
          (bit :: remaining) [] [] borrow
          selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- One selected payload bit is captured in reverse order. -/
theorem step_takePayload
    (buffer : State)
    (bit : Bool)
    (remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .takePayload buffer
          (bit :: remaining) [] [] borrow
          selectedReverse erasedReverse output) =
      some
        (cfg .takeToken (some bit)
          remaining [] [] borrow
          (bit :: selectedReverse) erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- A selected control-token marker starts separator-or-finish dispatch. -/
theorem step_takeToken_control
    (buffer : State)
    (second : Bool)
    (remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .takeToken buffer
          (true :: second :: remaining) [] []
          borrow selectedReverse erasedReverse output) =
      some
        (cfg .takeControl (some true)
          (second :: remaining) [] [] borrow
          selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- The selected element's `10` separator starts unconditional suffix
copying and is omitted from the erased list. -/
theorem step_take_separator
    (buffer : State)
    (remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .takeControl buffer
          (false :: remaining) [] [] borrow
          selectedReverse erasedReverse output) =
      some
        (cfg .copyToken (some false)
          remaining [] [] borrow selectedReverse
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- Encountering `11` before a zero-index element removes the provisional
`some` tag and takes the absent-selection route. -/
theorem step_take_finish
    (buffer : State)
    (borrow erasedReverse output : List Bool) :
    machine.step
        (cfg .takeControl buffer [true] [] []
          borrow [true] erasedReverse output) =
      some
        (cfg .beginNone (some true) [] [] []
          borrow [] erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- A retained payload marker is copied to the reverse erased body. -/
theorem step_keepToken_payload
    (buffer : State)
    (bit : Bool)
    (remaining index borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .keepToken buffer
          (false :: bit :: remaining) []
          index borrow selectedReverse erasedReverse output) =
      some
        (cfg .keepPayload (some false)
          (bit :: remaining) [] index borrow selectedReverse
          (false :: erasedReverse) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- One retained payload bit is copied to the reverse erased body. -/
theorem step_keepPayload
    (buffer : State)
    (bit : Bool)
    (remaining index borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .keepPayload buffer
          (bit :: remaining) [] index borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .keepToken (some bit)
          remaining [] index borrow selectedReverse
          (bit :: erasedReverse) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- A retained control marker is delayed until its second bit is known. -/
theorem step_keepToken_control
    (buffer : State)
    (second : Bool)
    (remaining index borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .keepToken buffer
          (true :: second :: remaining) []
          index borrow selectedReverse erasedReverse output) =
      some
        (cfg .keepControl (some true)
          (second :: remaining) [] index borrow selectedReverse
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- A retained `10` separator is copied literally in reverse and starts one
bounded predecessor call. -/
theorem step_keep_separator
    (buffer : State)
    (remaining index borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .keepControl buffer
          (false :: remaining) []
          index borrow selectedReverse erasedReverse output) =
      some
        (cfg .decrement (some false)
          remaining [] index borrow selectedReverse
          (false :: true :: erasedReverse) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- A retained-scan `11` terminator takes the absent-selection route
without copying the list finish token into the erased body. -/
theorem step_keep_finish
    (buffer : State)
    (index borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .keepControl buffer [true] []
          index borrow selectedReverse erasedReverse output) =
      some
        (cfg .beginNone (some true) [] []
          index borrow selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- A suffix payload marker is copied after selection. -/
theorem step_copyToken_payload
    (buffer : State)
    (bit : Bool)
    (remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .copyToken buffer
          (false :: bit :: remaining) [] []
          borrow selectedReverse erasedReverse output) =
      some
        (cfg .copyPayload (some false)
          (bit :: remaining) [] [] borrow selectedReverse
          (false :: erasedReverse) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- One suffix payload bit is copied after selection. -/
theorem step_copyPayload
    (buffer : State)
    (bit : Bool)
    (remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .copyPayload buffer
          (bit :: remaining) [] [] borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .copyToken (some bit)
          remaining [] [] borrow selectedReverse
          (bit :: erasedReverse) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- A suffix control marker is delayed until its second bit is known. -/
theorem step_copyToken_control
    (buffer : State)
    (second : Bool)
    (remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .copyToken buffer
          (true :: second :: remaining) [] []
          borrow selectedReverse erasedReverse output) =
      some
        (cfg .copyControl (some true)
          (second :: remaining) [] [] borrow selectedReverse
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- A suffix `10` separator is copied literally and scanning continues. -/
theorem step_copy_separator
    (buffer : State)
    (remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .copyControl buffer
          (false :: remaining) [] [] borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .copyToken (some false)
          remaining [] [] borrow selectedReverse
          (false :: true :: erasedReverse) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- The suffix `11` terminator starts present-selection emission. -/
theorem step_copy_finish
    (buffer : State)
    (borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .copyControl buffer [true] [] []
          borrow selectedReverse erasedReverse output) =
      some
        (cfg .beginSome (some true) [] [] []
          borrow selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-! ## Canonical in-place predecessor -/

/-- Empty index storage enters borrow restoration. -/
theorem step_decrement_nil
    (buffer : State)
    (input borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .decrement buffer input [] []
          borrow selectedReverse erasedReverse output) =
      some
        (cfg .restoreBorrow none input [] []
          borrow selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- An inactive low-order bit propagates borrow and leaves one restoration
marker. -/
theorem step_decrement_false
    (buffer : State)
    (input bits borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .decrement buffer input []
          (false :: bits) borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .decrement (some false) input []
          bits (true :: borrow) selectedReverse
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- The first active bit ends borrow propagation and starts the
most-significant-zero check. -/
theorem step_decrement_true
    (buffer : State)
    (input bits borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .decrement buffer input []
          (true :: bits) borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .decrementTop (some true) input []
          bits borrow selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- A nonempty high suffix retains the changed inactive bit. -/
theorem step_decrementTop_cons
    (buffer : State)
    (head : Bool)
    (input bits borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .decrementTop buffer input []
          (head :: bits) borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .restoreBorrow (some head) input []
          (false :: head :: bits) borrow selectedReverse
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- An empty high suffix drops the inactive most-significant bit, so one
decrements to the canonical empty zero word. -/
theorem step_decrementTop_nil
    (buffer : State)
    (input borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .decrementTop buffer input [] []
          borrow selectedReverse erasedReverse output) =
      some
        (cfg .restoreBorrow none input [] []
          borrow selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- One borrow marker restores one active low-order bit. -/
theorem step_restoreBorrow_cons
    (buffer : State)
    (marker : Bool)
    (input index borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .restoreBorrow buffer input []
          index (marker :: borrow) selectedReverse
          erasedReverse output) =
      some
        (cfg .restoreBorrow (some marker) input []
          (true :: index) borrow selectedReverse
          erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- Empty borrow storage returns to the next physical frame. -/
theorem step_restoreBorrow_nil
    (buffer : State)
    (input index selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .restoreBorrow buffer input []
          index [] selectedReverse erasedReverse output) =
      some
        (cfg .listStart none input []
          index [] selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-! ## Output product emission -/

/-- Absent selection stores the reversed `none` word and seeds the erased
list's `11` terminator. -/
theorem step_beginNone
    (buffer : State)
    (index borrow erasedReverse output : List Bool) :
    machine.step
        (cfg .beginNone buffer [] []
          index borrow [] erasedReverse output) =
      some
        (cfg .clearIndex buffer [] []
          index borrow [false] erasedReverse
          (true :: true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- Present selection retains its reverse optional word and seeds the
erased list's `11` terminator. -/
theorem step_beginSome
    (buffer : State)
    (index borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .beginSome buffer [] []
          index borrow selectedReverse erasedReverse output) =
      some
        (cfg .clearIndex buffer [] []
          index borrow selectedReverse erasedReverse
          (true :: true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- One residual out-of-range index bit is discarded before output
emission. -/
theorem step_clearIndex_cons
    (buffer : State)
    (bit : Bool)
    (remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    machine.step
        (cfg .clearIndex buffer [] []
          (bit :: remaining) borrow selectedReverse
          erasedReverse output) =
      some
        (cfg .clearIndex (some bit) [] []
          remaining borrow selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- Empty residual index storage starts output emission. -/
theorem step_clearIndex_nil
    (buffer : State)
    (borrow selectedReverse erasedReverse output : List Bool) :
    machine.step
        (cfg .clearIndex buffer [] [] []
          borrow selectedReverse erasedReverse output) =
      some
        (cfg .emitErased none [] [] []
          borrow selectedReverse erasedReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- One reverse erased-body bit is emitted in original order. -/
theorem step_emitErased_cons
    (buffer : State)
    (bit : Bool)
    (remaining index borrow selectedReverse output : List Bool) :
    machine.step
        (cfg .emitErased buffer [] []
          index borrow selectedReverse (bit :: remaining)
          output) =
      some
        (cfg .emitErased (some bit) [] []
          index borrow selectedReverse remaining
          (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- Empty erased-body storage prepends the product delimiter. -/
theorem step_emitErased_nil
    (buffer : State)
    (index borrow selectedReverse output : List Bool) :
    machine.step
        (cfg .emitErased buffer [] []
          index borrow selectedReverse [] output) =
      some
        (cfg .emitSelected none [] []
          index borrow selectedReverse []
          (true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- One reverse selected-word bit emits one product payload token. -/
theorem step_emitSelected_cons
    (buffer : State)
    (bit : Bool)
    (remaining index borrow output : List Bool) :
    machine.step
        (cfg .emitSelected buffer [] []
          index borrow (bit :: remaining) [] output) =
      some
        (cfg .emitSelected (some bit) [] []
          index borrow remaining []
          (false :: bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, selectEraseStacks]
  rfl

/-- Empty selected-word storage halts once every private stack is empty. -/
theorem step_emitSelected_nil
    (buffer : State)
    (output : List Bool) :
    machine.step
        (cfg .emitSelected buffer [] [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, cfg,
    selectEraseStacks]
  congr 2
  funext stack
  cases stack <;> rfl

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
