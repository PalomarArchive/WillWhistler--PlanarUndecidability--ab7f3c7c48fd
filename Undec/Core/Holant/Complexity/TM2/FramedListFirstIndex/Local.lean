module

public import Undec.Core.Holant.Complexity.TM2.FramedListFirstIndex.Definition

/-!
# Local transitions for framed-list first index

This module exposes every transition used by the canonical run.  Product
parsing, physical framing, exact word comparison, target restoration,
counter increment, and both terminal cleanup routes remain independent of
recursive execution and asymptotic bounds.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListFirstIndex

open Turing

@[simp]
theorem firstIndexStacks_update_input
    (input replacement targetReverse targetRestore elementReverse carry
      output : List Bool) :
    Function.update
        (firstIndexStacks input targetReverse targetRestore elementReverse
          carry output)
        .input replacement =
      firstIndexStacks replacement targetReverse targetRestore
        elementReverse carry output := by
  funext stack
  cases stack <;> simp [firstIndexStacks]

@[simp]
theorem firstIndexStacks_update_targetReverse
    (input targetReverse replacement targetRestore elementReverse carry
      output : List Bool) :
    Function.update
        (firstIndexStacks input targetReverse targetRestore elementReverse
          carry output)
        .targetReverse replacement =
      firstIndexStacks input replacement targetRestore
        elementReverse carry output := by
  funext stack
  cases stack <;> simp [firstIndexStacks]

@[simp]
theorem firstIndexStacks_update_targetRestore
    (input targetReverse targetRestore replacement elementReverse carry
      output : List Bool) :
    Function.update
        (firstIndexStacks input targetReverse targetRestore elementReverse
          carry output)
        .targetRestore replacement =
      firstIndexStacks input targetReverse replacement
        elementReverse carry output := by
  funext stack
  cases stack <;> simp [firstIndexStacks]

@[simp]
theorem firstIndexStacks_update_elementReverse
    (input targetReverse targetRestore elementReverse replacement carry
      output : List Bool) :
    Function.update
        (firstIndexStacks input targetReverse targetRestore elementReverse
          carry output)
        .elementReverse replacement =
      firstIndexStacks input targetReverse targetRestore
        replacement carry output := by
  funext stack
  cases stack <;> simp [firstIndexStacks]

@[simp]
theorem firstIndexStacks_update_carry
    (input targetReverse targetRestore elementReverse carry replacement
      output : List Bool) :
    Function.update
        (firstIndexStacks input targetReverse targetRestore elementReverse
          carry output)
        .carry replacement =
      firstIndexStacks input targetReverse targetRestore
        elementReverse replacement output := by
  funext stack
  cases stack <;> simp [firstIndexStacks]

@[simp]
theorem firstIndexStacks_update_output
    (input targetReverse targetRestore elementReverse carry output
      replacement : List Bool) :
    Function.update
        (firstIndexStacks input targetReverse targetRestore elementReverse
          carry output)
        .output replacement =
      firstIndexStacks input targetReverse targetRestore
        elementReverse carry replacement := by
  funext stack
  cases stack <;> simp [firstIndexStacks]

/-- Standard input starts at the target product frame with empty private
stacks and the empty canonical counter. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg .targetToken initialState word [] [] [] [] [] := by
  unfold Turing.initList cfg firstIndexStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-! ## Target-product parsing -/

theorem step_targetToken_payload
    (state : State)
    (bit : Bool)
    (remaining targetReverse targetRestore elementReverse carry output :
      List Bool) :
    machine.step
        (cfg .targetToken state (false :: bit :: remaining)
          targetReverse targetRestore elementReverse carry output) =
      some
        (cfg .targetPayload
          (storeElement state (some false))
          (bit :: remaining) targetReverse targetRestore
          elementReverse carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_targetToken_delimiter
    (state : State)
    (remaining targetReverse targetRestore elementReverse carry output :
      List Bool) :
    machine.step
        (cfg .targetToken state (true :: remaining)
          targetReverse targetRestore elementReverse carry output) =
      some
        (cfg .listToken initialState remaining
          targetReverse targetRestore elementReverse carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_targetPayload
    (state : State)
    (bit : Bool)
    (remaining targetReverse targetRestore elementReverse carry output :
      List Bool) :
    machine.step
        (cfg .targetPayload state (bit :: remaining)
          targetReverse targetRestore elementReverse carry output) =
      some
        (cfg .targetToken
          (storeElement state (some bit))
          remaining (bit :: targetReverse) targetRestore
          elementReverse carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

/-! ## Physical list framing -/

theorem step_listToken_payload
    (state : State)
    (bit : Bool)
    (remaining targetReverse targetRestore elementReverse carry output :
      List Bool) :
    machine.step
        (cfg .listToken state (false :: bit :: remaining)
          targetReverse targetRestore elementReverse carry output) =
      some
        (cfg .listPayload
          (storeElement state (some false))
          (bit :: remaining) targetReverse targetRestore
          elementReverse carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_listPayload
    (state : State)
    (bit : Bool)
    (remaining targetReverse targetRestore elementReverse carry output :
      List Bool) :
    machine.step
        (cfg .listPayload state (bit :: remaining)
          targetReverse targetRestore elementReverse carry output) =
      some
        (cfg .listToken
          (storeElement state (some bit))
          remaining targetReverse targetRestore
          (bit :: elementReverse) carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_listToken_control
    (state : State)
    (second : Bool)
    (remaining targetReverse targetRestore elementReverse carry output :
      List Bool) :
    machine.step
        (cfg .listToken state (true :: second :: remaining)
          targetReverse targetRestore elementReverse carry output) =
      some
        (cfg .listControl
          (storeElement state (some true))
          (second :: remaining) targetReverse targetRestore
          elementReverse carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_list_separator
    (state : State)
    (remaining targetReverse targetRestore elementReverse carry output :
      List Bool) :
    machine.step
        (cfg .listControl state (false :: remaining)
          targetReverse targetRestore elementReverse carry output) =
      some
        (cfg .compareElement initialState remaining
          targetReverse targetRestore elementReverse carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_list_finish
    (state : State)
    (targetReverse targetRestore elementReverse carry output :
      List Bool) :
    machine.step
        (cfg .listControl state [true]
          targetReverse targetRestore elementReverse carry output) =
      some
        (cfg .cleanupTarget
          (storeElement state (some true))
          [] targetReverse targetRestore elementReverse carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

/-! ## Reversed literal comparison -/

theorem step_compareElement_cons
    (state : State)
    (bit : Bool)
    (input targetReverse targetRestore remaining carry output :
      List Bool) :
    machine.step
        (cfg .compareElement state input
          targetReverse targetRestore (bit :: remaining) carry output) =
      some
        (cfg .compareTarget
          (storeElement state (some bit))
          input targetReverse targetRestore remaining carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_compareElement_nil_target_cons
    (state : State)
    (bit : Bool)
    (input remaining targetRestore carry output : List Bool) :
    machine.step
        (cfg .compareElement state input
          (bit :: remaining) targetRestore [] carry output) =
      some
        (cfg .drainTarget
          (storeTarget (storeElement state none) (some bit))
          input (bit :: remaining) targetRestore [] carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_compareElement_nil_target_nil_match
    (state : State)
    (hequal : state.equal = true)
    (input targetRestore carry output : List Bool) :
    machine.step
        (cfg .compareElement state input
          [] targetRestore [] carry output) =
      some
        (cfg .cleanupMatchedTarget
          (storeTarget (storeElement state none) none)
          input [] targetRestore [] carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks,
    storeElement, storeTarget, hequal]
  rfl

theorem step_compareElement_nil_target_nil_mismatch
    (state : State)
    (hequal : state.equal = false)
    (input targetRestore carry output : List Bool) :
    machine.step
        (cfg .compareElement state input
          [] targetRestore [] carry output) =
      some
        (cfg .restoreTarget
          (storeTarget (storeElement state none) none)
          input [] targetRestore [] carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks,
    storeElement, storeTarget, hequal]
  rfl

theorem step_compareTarget_cons
    (state : State)
    (bit : Bool)
    (input remaining targetRestore elementReverse carry output :
      List Bool) :
    machine.step
        (cfg .compareTarget state input
          (bit :: remaining) targetRestore elementReverse carry output) =
      some
        (cfg .compareElement
          (advanceEquality (storeTarget state (some bit)))
          input remaining (bit :: targetRestore)
          elementReverse carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_compareTarget_nil
    (state : State)
    (input targetRestore elementReverse carry output : List Bool) :
    machine.step
        (cfg .compareTarget state input
          [] targetRestore elementReverse carry output) =
      some
        (cfg .drainElement
          (storeTarget state none)
          input [] targetRestore elementReverse carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_drainElement_cons
    (state : State)
    (bit : Bool)
    (input targetRestore remaining carry output : List Bool) :
    machine.step
        (cfg .drainElement state input
          [] targetRestore (bit :: remaining) carry output) =
      some
        (cfg .drainElement
          (storeElement state (some bit))
          input [] targetRestore remaining carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_drainElement_nil
    (state : State)
    (input targetRestore carry output : List Bool) :
    machine.step
        (cfg .drainElement state input
          [] targetRestore [] carry output) =
      some
        (cfg .restoreTarget
          (storeElement state none)
          input [] targetRestore [] carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_drainTarget_cons
    (state : State)
    (bit : Bool)
    (input remaining targetRestore carry output : List Bool) :
    machine.step
        (cfg .drainTarget state input
          (bit :: remaining) targetRestore [] carry output) =
      some
        (cfg .drainTarget
          (storeTarget state (some bit))
          input remaining (bit :: targetRestore) [] carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_drainTarget_nil
    (state : State)
    (input targetRestore carry output : List Bool) :
    machine.step
        (cfg .drainTarget state input
          [] targetRestore [] carry output) =
      some
        (cfg .restoreTarget
          (storeTarget state none)
          input [] targetRestore [] carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_restoreTarget_cons
    (state : State)
    (bit : Bool)
    (input targetReverse remaining carry output : List Bool) :
    machine.step
        (cfg .restoreTarget state input
          targetReverse (bit :: remaining) [] carry output) =
      some
        (cfg .restoreTarget
          (storeTarget state (some bit))
          input (bit :: targetReverse) remaining [] carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_restoreTarget_nil
    (state : State)
    (input targetReverse carry output : List Bool) :
    machine.step
        (cfg .restoreTarget state input
          targetReverse [] [] carry output) =
      some
        (cfg .increment
          (storeTarget state none)
          input targetReverse [] [] carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

/-! ## Canonical counter increment -/

theorem step_increment_nil
    (state : State)
    (input targetReverse targetRestore elementReverse carry :
      List Bool) :
    machine.step
        (cfg .increment state input
          targetReverse targetRestore elementReverse carry []) =
      some
        (cfg .restoreCarry
          (storeElement state none)
          input targetReverse targetRestore elementReverse
          carry [true]) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_increment_false
    (state : State)
    (input targetReverse targetRestore elementReverse carry bits :
      List Bool) :
    machine.step
        (cfg .increment state input
          targetReverse targetRestore elementReverse carry
          (false :: bits)) =
      some
        (cfg .restoreCarry
          (storeElement state (some false))
          input targetReverse targetRestore elementReverse
          carry (true :: bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_increment_true
    (state : State)
    (input targetReverse targetRestore elementReverse carry bits :
      List Bool) :
    machine.step
        (cfg .increment state input
          targetReverse targetRestore elementReverse carry
          (true :: bits)) =
      some
        (cfg .increment
          (storeElement state (some true))
          input targetReverse targetRestore elementReverse
          (true :: carry) bits) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_restoreCarry_cons
    (state : State)
    (marker : Bool)
    (input targetReverse targetRestore elementReverse remaining output :
      List Bool) :
    machine.step
        (cfg .restoreCarry state input
          targetReverse targetRestore elementReverse
          (marker :: remaining) output) =
      some
        (cfg .restoreCarry
          (storeElement state (some marker))
          input targetReverse targetRestore elementReverse
          remaining (false :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_restoreCarry_nil
    (state : State)
    (input targetReverse targetRestore elementReverse output :
      List Bool) :
    machine.step
        (cfg .restoreCarry state input
          targetReverse targetRestore elementReverse [] output) =
      some
        (cfg .listToken initialState input
          targetReverse targetRestore elementReverse [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

/-! ## Terminal cleanup -/

theorem step_cleanupTarget_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg .cleanupTarget state []
          (bit :: remaining) [] [] [] output) =
      some
        (cfg .cleanupTarget
          (storeTarget state (some bit))
          [] remaining [] [] [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_cleanupTarget_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .cleanupTarget state [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, cfg,
    firstIndexStacks, initialState, storeTarget]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_cleanupMatchedTarget_cons
    (state : State)
    (bit : Bool)
    (input remaining output : List Bool) :
    machine.step
        (cfg .cleanupMatchedTarget state input
          [] (bit :: remaining) [] [] output) =
      some
        (cfg .cleanupMatchedTarget
          (storeTarget state (some bit))
          input [] remaining [] [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_cleanupMatchedTarget_nil
    (state : State)
    (input output : List Bool) :
    machine.step
        (cfg .cleanupMatchedTarget state input
          [] [] [] [] output) =
      some
        (cfg .discardInput
          (storeTarget state none)
          input [] [] [] [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_discardInput_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg .discardInput state (bit :: remaining)
          [] [] [] [] output) =
      some
        (cfg .discardInput
          (storeElement state (some bit))
          remaining [] [] [] [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, firstIndexStacks]
  rfl

theorem step_discardInput_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .discardInput state [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, cfg,
    firstIndexStacks, initialState, storeElement]
  congr 2
  funext stack
  cases stack <;> rfl

end Undec.Core.Holant.Complexity.TM2FramedListFirstIndex
