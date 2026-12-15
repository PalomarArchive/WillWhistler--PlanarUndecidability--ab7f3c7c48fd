module

public import Undec.Core.Holant.Complexity.TM2.BinaryCompressOne.Compare

/-!
# Binary one-index compression: exact predecessor core

When comparison reports `removed < index`, the retained index is reversed
back into little-endian order and decremented once.  The recursive route
records both whether the unit borrow underflows and the complete
most-significant-first result stack.  This makes the later cleanup branch
literal and auditable.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryCompressOne

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Reverse retained most-significant-first storage back to a
little-endian decrement stack. -/
def reversePreserved_evalsInTime
    (state : State)
    (preserved decrement output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .reversePreserved state
        [] [] [] decrement preserved output)
      (some
        (cfg .decrement (columnState true)
          [] [] [] (preserved.reverse ++ decrement) [] output))
      (preserved.length + 1) := by
  induction preserved generalizing state decrement with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_reversePreserved_nil state decrement output))
  | cons bit preserved induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .reversePreserved state
              [] [] [] decrement (bit :: preserved) output)
            (some
              (cfg .reversePreserved
                (storeFirst state (some bit))
                [] [] [] (bit :: decrement) preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_reversePreserved_cons state bit
            preserved decrement output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (preserved.length + 1)
          (cfg .reversePreserved state
            [] [] [] decrement (bit :: preserved) output)
          (cfg .reversePreserved
            (storeFirst state (some bit))
            [] [] [] (bit :: decrement) preserved output)
          (some
            (cfg .decrement (columnState true)
              [] [] []
              (preserved.reverse ++ bit :: decrement)
              [] output))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: decrement))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc, Nat.add_comm]

/-- Copy the untouched high-order suffix after the first active bit stops
the predecessor borrow. -/
def copyRemainder_evalsInTime
    (state : State)
    (remaining preserved output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .copyRemainder state
        [] [] [] remaining preserved output)
      (some
        (cfg .trimPreserved
          (storeFirst state none)
          [] [] [] []
          (remaining.reverse ++ preserved) output))
      (remaining.length + 1) := by
  induction remaining generalizing state preserved with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_copyRemainder_nil state preserved output))
  | cons bit remaining induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .copyRemainder state
              [] [] [] (bit :: remaining) preserved output)
            (some
              (cfg .copyRemainder
                (storeFirst state (some bit))
                [] [] [] remaining (bit :: preserved) output))
            1 :=
        evalsToInTime_one machine.step
          (step_copyRemainder_cons state bit
            remaining preserved output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (cfg .copyRemainder state
            [] [] [] (bit :: remaining) preserved output)
          (cfg .copyRemainder
            (storeFirst state (some bit))
            [] [] [] remaining (bit :: preserved) output)
          (some
            (cfg .trimPreserved
              (storeFirst
                (storeFirst state (some bit)) none)
              [] [] [] []
              (remaining.reverse ++ bit :: preserved) output))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: preserved))
      convert complete using 1 <;>
        simp [storeFirst, List.reverse_cons,
          List.append_assoc, Nat.add_comm]

/-- Result of propagating one predecessor borrow.  The Boolean component is
the final underflow bit; the word component is the complete result stack in
most-significant-first order, followed by any pre-existing stored suffix. -/
def decrementRoute :
    List Bool → List Bool → Bool × List Bool
  | [], stored => (true, stored)
  | false :: bits, stored =>
      decrementRoute bits (true :: stored)
  | true :: bits, stored =>
      (false, bits.reverse ++ false :: stored)

/-- Cleanup label selected by the final predecessor borrow. -/
def decrementRouteLabel
    (route : Bool × List Bool) : Label :=
  if route.1 then
    .discardPreserved
  else
    .trimPreserved

/-- The predecessor core consumes every physical bit once.  It stops at the
literal cleanup label dictated by its final borrow. -/
def decrement_evalsInTime
    (state : State)
    (bits stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .decrement state
        [] [] [] bits stored output)
      (some
        (cfg
          (decrementRouteLabel
            (decrementRoute bits stored))
          (storeFirst state none)
          [] [] [] []
          (decrementRoute bits stored).2 output))
      (bits.length + 1) := by
  induction bits generalizing state stored with
  | nil =>
      simpa [decrementRoute, decrementRouteLabel] using
        (evalsToInTime_one machine.step
          (step_decrement_nil state stored output))
  | cons bit bits induction =>
      cases bit with
      | false =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .decrement state
                  [] [] [] (false :: bits) stored output)
                (some
                  (cfg .decrement
                    (storeFirst state (some false))
                    [] [] [] bits (true :: stored) output))
                1 :=
            evalsToInTime_one machine.step
              (step_decrement_false state bits stored output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 (bits.length + 1)
              (cfg .decrement state
                [] [] [] (false :: bits) stored output)
              (cfg .decrement
                (storeFirst state (some false))
                [] [] [] bits (true :: stored) output)
              (some
                (cfg
                  (decrementRouteLabel
                    (decrementRoute bits (true :: stored)))
                  (storeFirst
                    (storeFirst state (some false)) none)
                  [] [] [] []
                  (decrementRoute bits (true :: stored)).2
                  output))
              firstStep
              (induction
                (storeFirst state (some false))
                (true :: stored))
          convert complete using 1 <;>
            simp [decrementRoute, storeFirst,
              Nat.add_comm]
      | true =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .decrement state
                  [] [] [] (true :: bits) stored output)
                (some
                  (cfg .copyRemainder
                    (storeFirst state (some true))
                    [] [] [] bits (false :: stored) output))
                1 :=
            evalsToInTime_one machine.step
              (step_decrement_true state bits stored output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 (bits.length + 1)
              (cfg .decrement state
                [] [] [] (true :: bits) stored output)
              (cfg .copyRemainder
                (storeFirst state (some true))
                [] [] [] bits (false :: stored) output)
              (some
                (cfg .trimPreserved
                  (storeFirst
                    (storeFirst state (some true)) none)
                  [] [] [] []
                  (bits.reverse ++ false :: stored) output))
              firstStep
              (copyRemainder_evalsInTime
                (storeFirst state (some true))
                bits (false :: stored) output)
          convert complete using 1 <;>
            simp [decrementRoute, decrementRouteLabel,
              storeFirst, Nat.add_comm]

/-- A no-borrow subtraction of zero copies every first-word bit and never
creates a borrow. -/
@[simp]
theorem binaryBorrowOut_false_nil
    (bits : List Bool) :
    binaryBorrowOut false bits [] = false := by
  induction bits with
  | nil =>
      simp [binaryBorrowOut]
  | cons bit bits induction =>
      cases bit <;>
        simpa [binaryBorrowOut,
          binaryBorrowStep] using induction

/-- The corresponding raw difference digits are the original bits. -/
@[simp]
theorem binaryDifferenceBits_false_nil
    (bits : List Bool) :
    binaryDifferenceBits false bits [] = bits := by
  induction bits with
  | nil =>
      simp [binaryDifferenceBits_nil_nil]
  | cons bit bits induction =>
      cases bit <;>
        simp [binaryDifferenceBits_cons_nil,
          binaryDifferenceBit, binaryBorrowStep,
          induction]

/-- The operational route is exactly the ordinary binary predecessor scan:
it records the final borrow and the reversed raw difference digits. -/
theorem decrementRoute_eq
    (bits stored : List Bool) :
    decrementRoute bits stored =
      (binaryBorrowOut true bits [],
        (binaryDifferenceBits true bits []).reverse ++ stored) := by
  induction bits generalizing stored with
  | nil =>
      simp [decrementRoute, binaryBorrowOut,
        binaryDifferenceBits_nil_nil]
  | cons bit bits induction =>
      cases bit with
      | false =>
          simpa [decrementRoute, binaryBorrowOut,
            binaryDifferenceBits_cons_nil,
            binaryBorrowStep, binaryDifferenceBit,
            List.reverse_cons, List.append_assoc] using
            induction (true :: stored)
      | true =>
          simp [decrementRoute, binaryBorrowOut,
            binaryDifferenceBits_cons_nil,
            binaryBorrowStep, binaryDifferenceBit,
            List.reverse_cons, List.append_assoc]

/-- Subtracting from a word against an empty second operand emits one raw
digit per physical first-word bit, independently of the incoming borrow. -/
theorem binaryDifferenceBits_first_nil_length
    (borrow : Bool)
    (bits : List Bool) :
    (binaryDifferenceBits borrow bits []).length =
      bits.length := by
  induction bits generalizing borrow with
  | nil =>
      simp [binaryDifferenceBits_nil_nil]
  | cons bit bits induction =>
      simp only [binaryDifferenceBits_cons_nil,
        List.length_cons]
      rw [induction]

/-- The route stores exactly one result digit per consumed physical bit. -/
theorem decrementRoute_length
    (bits stored : List Bool) :
    (decrementRoute bits stored).2.length =
      bits.length + stored.length := by
  rw [decrementRoute_eq]
  simp [binaryDifferenceBits_first_nil_length]

end Undec.Core.Holant.Complexity.TM2BinaryCompressOne
