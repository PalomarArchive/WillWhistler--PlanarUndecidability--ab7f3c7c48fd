module

public import Undec.Core.Holant.Complexity.TM2.FramedListFirstIndex.Parse

/-!
# Exact literal comparison for framed-list first index

The current element and retained target are compared from reverse storage.
On equality, the retained comparison copy is discarded and control moves to
public-suffix cleanup.  On inequality, every target bit is restored
literally and control moves to canonical counter increment.

The failure theorem covers all three causes uniformly: an earlier bit
mismatch, an element longer than the target, or a target longer than the
element.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListFirstIndex

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Comparison-boundary state with empty bit buffers. -/
def comparisonState (equal : Bool) : State where
  element := none
  target := none
  equal := equal

/-- Equality flag after pairing bits until either reverse word ends. -/
def pairedEqual : Bool → List Bool → List Bool → Bool
  | equal, element :: elements, target :: targets =>
      pairedEqual
        (equal && decide (element = target))
        elements targets
  | equal, _, _ => equal

/-- Exact mismatch-path cost from comparison entry to counter increment.
The final parameter is the number of target bits already moved to
restoration storage. -/
def comparisonFailureTime :
    List Bool → List Bool → ℕ → ℕ
  | [], [], restored => restored + 2
  | _ :: elements, [], restored =>
      elements.length + restored + 4
  | [], targets@(_ :: _), restored =>
      2 * targets.length + restored + 3
  | _ :: elements, _ :: targets, restored =>
      comparisonFailureTime elements targets (restored + 1) + 2

/-- Restore every saved target bit and enter counter increment. -/
def restoreTarget_evalsInTime
    (state : State)
    (input targetReverse stored carry output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .restoreTarget state input
        targetReverse stored [] carry output)
      (some
        (cfg .increment (storeTarget state none)
          input (stored.reverse ++ targetReverse)
          [] [] carry output))
      (stored.length + 1) := by
  induction stored generalizing state targetReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreTarget_nil state input
            targetReverse carry output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .restoreTarget state input
              targetReverse (bit :: stored) [] carry output)
            (some
              (cfg .restoreTarget
                (storeTarget state (some bit))
                input (bit :: targetReverse) stored [] carry output))
            1 :=
        evalsToInTime_one machine.step
          (step_restoreTarget_cons state bit input
            targetReverse stored carry output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .restoreTarget state input
            targetReverse (bit :: stored) [] carry output)
          (cfg .restoreTarget
            (storeTarget state (some bit))
            input (bit :: targetReverse) stored [] carry output)
          (some
            (cfg .increment
              (storeTarget
                (storeTarget state (some bit)) none)
              input
              (stored.reverse ++ bit :: targetReverse)
              [] [] carry output))
          firstStep
          (induction (storeTarget state (some bit))
            (bit :: targetReverse))
      convert complete using 1 <;>
        simp [storeTarget, List.reverse_cons, List.append_assoc]

/-- Discard the unpaired remainder of an overlong element. -/
def drainElement_evalsInTime
    (state : State)
    (input targetRestore elements carry output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .drainElement state input
        [] targetRestore elements carry output)
      (some
        (cfg .restoreTarget (storeElement state none)
          input [] targetRestore [] carry output))
      (elements.length + 1) := by
  induction elements generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_drainElement_nil state input
            targetRestore carry output))
  | cons bit elements induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .drainElement state input
              [] targetRestore (bit :: elements) carry output)
            (some
              (cfg .drainElement
                (storeElement state (some bit))
                input [] targetRestore elements carry output))
            1 :=
        evalsToInTime_one machine.step
          (step_drainElement_cons state bit input
            targetRestore elements carry output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (elements.length + 1)
          (cfg .drainElement state input
            [] targetRestore (bit :: elements) carry output)
          (cfg .drainElement
            (storeElement state (some bit))
            input [] targetRestore elements carry output)
          (some
            (cfg .restoreTarget
              (storeElement
                (storeElement state (some bit)) none)
              input [] targetRestore [] carry output))
          firstStep
          (induction (storeElement state (some bit)))
      convert complete using 1 <;> simp [storeElement]

/-- Move the unpaired remainder of an overlong target into restoration
storage. -/
def drainTarget_evalsInTime
    (state : State)
    (input targets targetRestore carry output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .drainTarget state input
        targets targetRestore [] carry output)
      (some
        (cfg .restoreTarget (storeTarget state none)
          input [] (targets.reverse ++ targetRestore)
          [] carry output))
      (targets.length + 1) := by
  induction targets generalizing state targetRestore with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_drainTarget_nil state input
            targetRestore carry output))
  | cons bit targets induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .drainTarget state input
              (bit :: targets) targetRestore [] carry output)
            (some
              (cfg .drainTarget
                (storeTarget state (some bit))
                input targets (bit :: targetRestore)
                [] carry output))
            1 :=
        evalsToInTime_one machine.step
          (step_drainTarget_cons state bit input
            targets targetRestore carry output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (targets.length + 1)
          (cfg .drainTarget state input
            (bit :: targets) targetRestore [] carry output)
          (cfg .drainTarget
            (storeTarget state (some bit))
            input targets (bit :: targetRestore)
            [] carry output)
          (some
            (cfg .restoreTarget
              (storeTarget
                (storeTarget state (some bit)) none)
              input []
              (targets.reverse ++ bit :: targetRestore)
              [] carry output))
          firstStep
          (induction (storeTarget state (some bit))
            (bit :: targetRestore))
      convert complete using 1 <;>
        simp [storeTarget, List.reverse_cons, List.append_assoc]

/-- Clear the comparison copy after a successful match. -/
def cleanupMatchedTarget_evalsInTime
    (state : State)
    (input stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .cleanupMatchedTarget state input
        [] stored [] [] output)
      (some
        (cfg .discardInput (storeTarget state none)
          input [] [] [] [] output))
      (stored.length + 1) := by
  induction stored generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_cleanupMatchedTarget_nil state input output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .cleanupMatchedTarget state input
              [] (bit :: stored) [] [] output)
            (some
              (cfg .cleanupMatchedTarget
                (storeTarget state (some bit))
                input [] stored [] [] output))
            1 :=
        evalsToInTime_one machine.step
          (step_cleanupMatchedTarget_cons state bit
            input stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .cleanupMatchedTarget state input
            [] (bit :: stored) [] [] output)
          (cfg .cleanupMatchedTarget
            (storeTarget state (some bit))
            input [] stored [] [] output)
          (some
            (cfg .discardInput
              (storeTarget
                (storeTarget state (some bit)) none)
              input [] [] [] [] output))
          firstStep
          (induction (storeTarget state (some bit)))
      convert complete using 1 <;> simp [storeTarget]

/-- Discard the remaining public suffix after the first match and halt
literally. -/
def discardInput_evalsInTime
    (state : State)
    (input output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .discardInput state input [] [] [] [] output)
      (some (Turing.haltList machine output))
      (input.length + 1) := by
  induction input generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_discardInput_nil state output))
  | cons bit input induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .discardInput state (bit :: input)
              [] [] [] [] output)
            (some
              (cfg .discardInput
                (storeElement state (some bit))
                input [] [] [] [] output))
            1 :=
        evalsToInTime_one machine.step
          (step_discardInput_cons state bit input output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (input.length + 1)
          (cfg .discardInput state (bit :: input)
            [] [] [] [] output)
          (cfg .discardInput
            (storeElement state (some bit))
            input [] [] [] [] output)
          (some (Turing.haltList machine output))
          firstStep
          (induction (storeElement state (some bit)))
      convert complete using 1 <;> simp

/-- Clear the retained target after the physical list terminator and halt
literally. -/
def cleanupTarget_evalsInTime
    (state : State)
    (target output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .cleanupTarget state []
        target [] [] [] output)
      (some (Turing.haltList machine output))
      (target.length + 1) := by
  induction target generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_cleanupTarget_nil state output))
  | cons bit target induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .cleanupTarget state []
              (bit :: target) [] [] [] output)
            (some
              (cfg .cleanupTarget
                (storeTarget state (some bit))
                [] target [] [] [] output))
            1 :=
        evalsToInTime_one machine.step
          (step_cleanupTarget_cons state bit target output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (target.length + 1)
          (cfg .cleanupTarget state []
            (bit :: target) [] [] [] output)
          (cfg .cleanupTarget
            (storeTarget state (some bit))
            [] target [] [] [] output)
          (some (Turing.haltList machine output))
          firstStep
          (induction (storeTarget state (some bit)))
      convert complete using 1 <;> simp

/-- Equal reverse words clear the complete comparison copy and reach
public-suffix discard. -/
def equalWords_evalsInTime
    (bits input targetRestore output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .compareElement initialState input
        bits targetRestore bits [] output)
      (some
        (cfg .discardInput initialState
          input [] [] [] [] output))
      (3 * bits.length + targetRestore.length + 2) := by
  induction bits generalizing targetRestore with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .compareElement initialState input
              [] targetRestore [] [] output)
            (some
              (cfg .cleanupMatchedTarget initialState
                input [] targetRestore [] [] output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [initialState, comparisonState,
              storeElement, storeTarget] using
                (step_compareElement_nil_target_nil_match
                  initialState rfl input targetRestore [] output))
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (targetRestore.length + 1)
          (cfg .compareElement initialState input
            [] targetRestore [] [] output)
          (cfg .cleanupMatchedTarget initialState
            input [] targetRestore [] [] output)
          (some
            (cfg .discardInput initialState
              input [] [] [] [] output))
          firstStep
          (by
            simpa [initialState, storeTarget] using
              (cleanupMatchedTarget_evalsInTime
                initialState input targetRestore output))
      simpa using complete
  | cons bit bits induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .compareElement initialState input
              (bit :: bits) targetRestore
              (bit :: bits) [] output)
            (some
              (cfg .compareTarget
                (storeElement initialState (some bit))
                input (bit :: bits) targetRestore
                bits [] output))
            1 :=
        evalsToInTime_one machine.step
          (step_compareElement_cons initialState bit input
            (bit :: bits) targetRestore bits [] output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .compareTarget
              (storeElement initialState (some bit))
              input (bit :: bits) targetRestore
              bits [] output)
            (some
              (cfg .compareElement initialState
                input bits (bit :: targetRestore)
                bits [] output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [initialState, storeElement,
              storeTarget, advanceEquality] using
                (step_compareTarget_cons
                  (storeElement initialState (some bit))
                  bit input bits targetRestore
                  bits [] output))
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .compareElement initialState input
            (bit :: bits) targetRestore
            (bit :: bits) [] output)
          (cfg .compareTarget
            (storeElement initialState (some bit))
            input (bit :: bits) targetRestore
            bits [] output)
          (some
            (cfg .compareElement initialState
              input bits (bit :: targetRestore)
              bits [] output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (3 * bits.length +
            (bit :: targetRestore).length + 2)
          (cfg .compareElement initialState input
            (bit :: bits) targetRestore
            (bit :: bits) [] output)
          (cfg .compareElement initialState
            input bits (bit :: targetRestore)
            bits [] output)
          (some
            (cfg .discardInput initialState
              input [] [] [] [] output))
          (by simpa using firstTwo)
          (induction (bit :: targetRestore))
      convert complete using 1
      simp
      omega

/-- Any failed literal comparison restores the complete target in reverse
order and enters counter increment. -/
def differentWords_evalsInTime
    (equal : Bool)
    (elements targets input targetRestore carry output : List Bool)
    (hfailure : equal = false ∨ elements ≠ targets) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .compareElement (comparisonState equal) input
        targets targetRestore elements carry output)
      (some
        (cfg .increment
          (comparisonState
            (pairedEqual equal elements targets))
          input (targetRestore.reverse ++ targets)
          [] [] carry output))
      (comparisonFailureTime
        elements targets targetRestore.length) := by
  induction elements generalizing equal targets targetRestore with
  | nil =>
      cases targets with
      | nil =>
          have hequal : equal = false := by
            rcases hfailure with hequal | impossible
            · exact hequal
            · exact False.elim (impossible rfl)
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .compareElement
                  (comparisonState equal) input
                  [] targetRestore [] carry output)
                (some
                  (cfg .restoreTarget
                    (comparisonState equal)
                    input [] targetRestore [] carry output))
                1 :=
            evalsToInTime_one machine.step
              (by
                simpa [comparisonState, storeElement,
                  storeTarget] using
                    (step_compareElement_nil_target_nil_mismatch
                      (comparisonState equal) hequal
                      input targetRestore carry output))
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 (targetRestore.length + 1)
              (cfg .compareElement
                (comparisonState equal) input
                [] targetRestore [] carry output)
              (cfg .restoreTarget
                (comparisonState equal)
                input [] targetRestore [] carry output)
              (some
                (cfg .increment
                  (comparisonState equal)
                  input targetRestore.reverse
                  [] [] carry output))
              firstStep
              (by
                simpa [comparisonState, storeTarget] using
                  (restoreTarget_evalsInTime
                    (comparisonState equal)
                    input [] targetRestore carry output))
          simpa [comparisonFailureTime,
            pairedEqual, hequal] using complete
      | cons target targets =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .compareElement
                  (comparisonState equal) input
                  (target :: targets) targetRestore
                  [] carry output)
                (some
                  (cfg .drainTarget
                    (storeTarget
                      (storeElement
                        (comparisonState equal) none)
                      (some target))
                    input (target :: targets)
                    targetRestore [] carry output))
                1 :=
            evalsToInTime_one machine.step
              (step_compareElement_nil_target_cons
                (comparisonState equal) target input
                targets targetRestore carry output)
          have drainRun :=
            drainTarget_evalsInTime
              (storeTarget
                (storeElement
                  (comparisonState equal) none)
                (some target))
              input (target :: targets)
              targetRestore carry output
          have restoreRun :=
            restoreTarget_evalsInTime
              (comparisonState equal)
              input []
              ((target :: targets).reverse ++ targetRestore)
              carry output
          have firstTwo :=
            StateTransition.EvalsToInTime.trans
              machine.step 1
              ((target :: targets).length + 1)
              (cfg .compareElement
                (comparisonState equal) input
                (target :: targets) targetRestore
                [] carry output)
              (cfg .drainTarget
                (storeTarget
                  (storeElement
                    (comparisonState equal) none)
                  (some target))
                input (target :: targets)
                targetRestore [] carry output)
              (some
                (cfg .restoreTarget
                  (comparisonState equal)
                  input []
                  ((target :: targets).reverse ++ targetRestore)
                  [] carry output))
              firstStep
              (by
                simpa [comparisonState, storeElement,
                  storeTarget] using drainRun)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step
              (1 + ((target :: targets).length + 1))
              (((target :: targets).reverse ++
                targetRestore).length + 1)
              (cfg .compareElement
                (comparisonState equal) input
                (target :: targets) targetRestore
                [] carry output)
              (cfg .restoreTarget
                (comparisonState equal)
                input []
                ((target :: targets).reverse ++ targetRestore)
                [] carry output)
              (some
                (cfg .increment
                  (comparisonState equal)
                  input
                  (targetRestore.reverse ++
                    target :: targets)
                  [] [] carry output))
              (by
                simpa [Nat.add_comm] using firstTwo)
              (by
                convert restoreRun using 1
                simp [comparisonState, storeTarget,
                  List.reverse_append,
                  List.append_assoc])
          convert complete using 1
          · simp [pairedEqual]
          · simp [comparisonFailureTime]
            omega
  | cons element elements induction =>
      cases targets with
      | nil =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .compareElement
                  (comparisonState equal) input
                  [] targetRestore
                  (element :: elements) carry output)
                (some
                  (cfg .compareTarget
                    (storeElement
                      (comparisonState equal) (some element))
                    input [] targetRestore
                    elements carry output))
                1 :=
            evalsToInTime_one machine.step
              (step_compareElement_cons
                (comparisonState equal) element input
                [] targetRestore elements carry output)
          have secondStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .compareTarget
                  (storeElement
                    (comparisonState equal) (some element))
                  input [] targetRestore
                  elements carry output)
                (some
                  (cfg .drainElement
                    (storeTarget
                      (storeElement
                        (comparisonState equal) (some element))
                      none)
                    input [] targetRestore
                    elements carry output))
                1 :=
            evalsToInTime_one machine.step
              (step_compareTarget_nil
                (storeElement
                  (comparisonState equal) (some element))
                input targetRestore elements carry output)
          have firstTwo :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 1
              (cfg .compareElement
                (comparisonState equal) input
                [] targetRestore
                (element :: elements) carry output)
              (cfg .compareTarget
                (storeElement
                  (comparisonState equal) (some element))
                input [] targetRestore
                elements carry output)
              (some
                (cfg .drainElement
                  (storeTarget
                    (storeElement
                      (comparisonState equal) (some element))
                    none)
                  input [] targetRestore
                  elements carry output))
              firstStep secondStep
          have drainRun :=
            drainElement_evalsInTime
              (storeTarget
                (storeElement
                  (comparisonState equal) (some element))
                none)
              input targetRestore elements carry output
          have restoreRun :=
            restoreTarget_evalsInTime
              (comparisonState equal)
              input [] targetRestore carry output
          have firstThree :=
            StateTransition.EvalsToInTime.trans
              machine.step 2 (elements.length + 1)
              (cfg .compareElement
                (comparisonState equal) input
                [] targetRestore
                (element :: elements) carry output)
              (cfg .drainElement
                (storeTarget
                  (storeElement
                    (comparisonState equal) (some element))
                  none)
                input [] targetRestore
                elements carry output)
              (some
                (cfg .restoreTarget
                  (comparisonState equal)
                  input [] targetRestore [] carry output))
              (by simpa using firstTwo)
              (by
                simpa [comparisonState, storeElement,
                  storeTarget] using drainRun)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step
              (2 + (elements.length + 1))
              (targetRestore.length + 1)
              (cfg .compareElement
                (comparisonState equal) input
                [] targetRestore
                (element :: elements) carry output)
              (cfg .restoreTarget
                (comparisonState equal)
                input [] targetRestore [] carry output)
              (some
                (cfg .increment
                  (comparisonState equal)
                  input targetRestore.reverse
                  [] [] carry output))
              (by
                simpa [Nat.add_comm] using firstThree)
              (by
                simpa [comparisonState, storeTarget] using restoreRun)
          convert complete using 1
          · simp [pairedEqual]
          · simp [comparisonFailureTime]
            omega
      | cons target targets =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .compareElement
                  (comparisonState equal) input
                  (target :: targets) targetRestore
                  (element :: elements) carry output)
                (some
                  (cfg .compareTarget
                    (storeElement
                      (comparisonState equal) (some element))
                    input (target :: targets) targetRestore
                    elements carry output))
                1 :=
            evalsToInTime_one machine.step
              (step_compareElement_cons
                (comparisonState equal) element input
                (target :: targets) targetRestore
                elements carry output)
          let nextEqual :=
            equal && decide (element = target)
          have nextState :
              advanceEquality
                  (storeTarget
                    (storeElement
                      (comparisonState equal) (some element))
                    (some target)) =
                comparisonState nextEqual := by
            rfl
          have secondStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .compareTarget
                  (storeElement
                    (comparisonState equal) (some element))
                  input (target :: targets) targetRestore
                  elements carry output)
                (some
                  (cfg .compareElement
                    (comparisonState nextEqual)
                    input targets (target :: targetRestore)
                    elements carry output))
                1 :=
            evalsToInTime_one machine.step
              (by
                rw [← nextState]
                exact
                  step_compareTarget_cons
                    (storeElement
                      (comparisonState equal) (some element))
                    target input targets targetRestore
                    elements carry output)
          have nextFailure :
              nextEqual = false ∨ elements ≠ targets := by
            by_cases helement : element = target
            · subst target
              simp only [nextEqual, decide_true,
                Bool.and_true]
              rcases hfailure with hfalse | hdifferent
              · exact Or.inl hfalse
              · exact Or.inr (by
                  intro heq
                  exact hdifferent (by simp [heq]))
            · left
              simp [nextEqual, helement]
          have firstTwo :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 1
              (cfg .compareElement
                (comparisonState equal) input
                (target :: targets) targetRestore
                (element :: elements) carry output)
              (cfg .compareTarget
                (storeElement
                  (comparisonState equal) (some element))
                input (target :: targets) targetRestore
                elements carry output)
              (some
                (cfg .compareElement
                  (comparisonState nextEqual)
                  input targets (target :: targetRestore)
                  elements carry output))
              firstStep secondStep
          have tailRun :=
            induction nextEqual targets
              (target :: targetRestore) nextFailure
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 2
              (comparisonFailureTime
                elements targets
                (target :: targetRestore).length)
              (cfg .compareElement
                (comparisonState equal) input
                (target :: targets) targetRestore
                (element :: elements) carry output)
              (cfg .compareElement
                (comparisonState nextEqual)
                input targets (target :: targetRestore)
                elements carry output)
              (some
                (cfg .increment
                  (comparisonState
                    (pairedEqual nextEqual elements targets))
                  input
                  ((target :: targetRestore).reverse ++ targets)
                  [] [] carry output))
              (by simpa using firstTwo)
              tailRun
          convert complete using 1
          · simp [pairedEqual, nextEqual,
              List.reverse_cons, List.append_assoc]
          · simp [comparisonFailureTime]

end Undec.Core.Holant.Complexity.TM2FramedListFirstIndex
