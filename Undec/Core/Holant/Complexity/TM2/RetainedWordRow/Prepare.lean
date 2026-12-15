module

public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow.Parse

/-!
# Generic retained-row client-call preparation

The parsed entry is restored onto the client input stack, the retained
value's encoded word is copied into the self-delimiting first component of
the client's product encoding, and the retained copy is restored for the
next row element.  The result is literally the standard initial
configuration of the supplied client program.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2RetainedWordRow

open Turing
open Undec.Core.Holant.Complexity.TM2Run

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

/-- Reverse the parsed entry payload onto the client input stack. -/
def moveEntry_evalsInTime
    (buffer : OuterState)
    (stored input retainedReverse output
      innerInput : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .moveEntry) buffer input
        retainedReverse [] stored [] output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inl .pushDelimiter) none input
          retainedReverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (stored.reverse ++ innerInput))))
      (stored.length + 1) := by
  induction stored generalizing buffer innerInput with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_moveEntry_nil witness buffer input
            retainedReverse output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .moveEntry) buffer input
              retainedReverse [] (bit :: stored) []
              output (inner witness).initialState
              (initInnerStacks witness innerInput))
            (some
              (cfg witness (.inl .moveEntry) (some bit)
                input retainedReverse [] stored [] output
                (inner witness).initialState
                (initInnerStacks witness
                  (bit :: innerInput))))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_moveEntry_cons witness buffer bit stored
            input retainedReverse output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .moveEntry) buffer input
            retainedReverse [] (bit :: stored) []
            output (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .moveEntry) (some bit)
            input retainedReverse [] stored [] output
            (inner witness).initialState
            (initInnerStacks witness
              (bit :: innerInput)))
          (some
            (cfg witness (.inl .pushDelimiter) none input
              retainedReverse [] [] [] output
              (inner witness).initialState
              (initInnerStacks witness
                (stored.reverse ++
                  bit :: innerInput))))
          firstStep
          (induction (some bit)
            (bit :: innerInput))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Build the doubled first-component frame while copying every retained
bit to a restoration stack. -/
def buildRetained_evalsInTime
    (buffer : OuterState)
    (stored input retainedScratch output
      innerInput : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .buildRetained) buffer input
        stored retainedScratch [] [] output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inl .restoreRetained) none input
          [] (stored.reverse ++ retainedScratch)
          [] [] output (inner witness).initialState
          (initInnerStacks witness
            (framedListPayload stored.reverse ++
              innerInput))))
      (stored.length + 1) := by
  induction stored generalizing
      buffer retainedScratch innerInput with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_buildRetained_nil witness buffer
            input retainedScratch output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .buildRetained) buffer input
              (bit :: stored) retainedScratch [] []
              output (inner witness).initialState
              (initInnerStacks witness innerInput))
            (some
              (cfg witness (.inl .buildRetained) (some bit)
                input stored (bit :: retainedScratch) [] []
                output (inner witness).initialState
                (initInnerStacks witness
                  (false :: bit :: innerInput))))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_buildRetained_cons witness buffer bit
            stored input retainedScratch output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .buildRetained) buffer input
            (bit :: stored) retainedScratch [] []
            output (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .buildRetained) (some bit)
            input stored (bit :: retainedScratch) [] []
            output (inner witness).initialState
            (initInnerStacks witness
              (false :: bit :: innerInput)))
          (some
            (cfg witness (.inl .restoreRetained) none input
              []
              (stored.reverse ++ bit :: retainedScratch)
              [] [] output (inner witness).initialState
              (initInnerStacks witness
                (framedListPayload stored.reverse ++
                  false :: bit :: innerInput))))
          firstStep
          (induction (some bit)
            (bit :: retainedScratch)
            (false :: bit :: innerInput))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc,
          framedListPayload_append]

/-- Restore the encoded retained value and enter the client machine's main
label with its initial finite state. -/
def restoreRetained_evalsInTime
    (buffer : OuterState)
    (stored input retainedReverse output
      innerInput : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .restoreRetained) buffer input
        retainedReverse stored [] [] output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inr (inner witness).main) none input
          (stored.reverse ++ retainedReverse)
          [] [] [] output (inner witness).initialState
          (initInnerStacks witness innerInput)))
      (stored.length + 1) := by
  induction stored generalizing buffer retainedReverse with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_restoreRetained_nil witness buffer input
            retainedReverse output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .restoreRetained) buffer input
              retainedReverse (bit :: stored) [] []
              output (inner witness).initialState
              (initInnerStacks witness innerInput))
            (some
              (cfg witness (.inl .restoreRetained) (some bit)
                input (bit :: retainedReverse) stored [] []
                output (inner witness).initialState
                (initInnerStacks witness innerInput)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_restoreRetained_cons witness buffer bit
            stored input retainedReverse output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .restoreRetained) buffer input
            retainedReverse (bit :: stored) [] []
            output (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .restoreRetained) (some bit)
            input (bit :: retainedReverse) stored [] []
            output (inner witness).initialState
            (initInnerStacks witness innerInput))
          (some
            (cfg witness (.inr (inner witness).main) none
              input
              (stored.reverse ++ bit :: retainedReverse)
              [] [] [] output
              (inner witness).initialState
              (initInnerStacks witness innerInput)))
          firstStep
          (induction (some bit)
            (bit :: retainedReverse))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Prepare the exact product input consumed by the client program. -/
def prepareCall_evalsInTime
    (buffer : OuterState)
    (retained entry input output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .moveEntry) buffer input
        retained.reverse [] entry.reverse [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inr (inner witness).main) none input
          retained.reverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (productFirstFrame retained ++ entry))))
      ((entry.length + 1) + 1 +
        (retained.length + 1) +
        (retained.length + 1)) := by
  have move :=
    moveEntry_evalsInTime witness buffer entry.reverse
      input retained.reverse output []
  have delimiter :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .pushDelimiter) none input
          retained.reverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness entry))
        (some
          (cfg witness (.inl .buildRetained) none input
            retained.reverse [] [] [] output
            (inner witness).initialState
            (initInnerStacks witness
              (true :: entry))))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_pushDelimiter witness none input
        retained.reverse output entry)
  have build :=
    buildRetained_evalsInTime witness none
      retained.reverse input [] output
      (true :: entry)
  have restore :=
    restoreRetained_evalsInTime witness none retained
      input [] output
      (framedListPayload retained ++ true :: entry)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (entry.reverse.length + 1) 1
      (cfg witness (.inl .moveEntry) buffer input
        retained.reverse [] entry.reverse [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .pushDelimiter) none input
        retained.reverse [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness entry))
      (some
        (cfg witness (.inl .buildRetained) none input
          retained.reverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (true :: entry))))
      (by simpa using move)
      delimiter
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((entry.reverse.length + 1) + 1)
      (retained.reverse.length + 1)
      (cfg witness (.inl .moveEntry) buffer input
        retained.reverse [] entry.reverse [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .buildRetained) none input
        retained.reverse [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness
          (true :: entry)))
      (some
        (cfg witness (.inl .restoreRetained) none input
          [] retained [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (framedListPayload retained ++
              true :: entry))))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa using build)
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((entry.reverse.length + 1) + 1 +
        (retained.reverse.length + 1))
      (retained.length + 1)
      (cfg witness (.inl .moveEntry) buffer input
        retained.reverse [] entry.reverse [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .restoreRetained) none input
        [] retained [] [] output
        (inner witness).initialState
        (initInnerStacks witness
          (framedListPayload retained ++
            true :: entry)))
      (some
        (cfg witness (.inr (inner witness).main) none
          input retained.reverse [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (productFirstFrame retained ++ entry))))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [productFirstFrame_eq_payload_append,
          List.append_assoc] using restore)
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2RetainedWordRow
