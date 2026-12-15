module

public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Parse

/-!
# Indexed retained-row client-index preparation

This module isolates the exact construction of the client's index/entry
suffix.  The current entry is first restored verbatim.  The canonical
little-endian counter is then moved to a private reverse stack and restored
while its self-delimiting product frame is emitted.  The final transition
also installs the retained-component delimiter expected by the next phase.

At the endpoint the public counter is unchanged, `indexReverse` is empty,
and the client input stack contains

```lean
true :: productFirstFrame index ++ entry.
```

The leading `true` is the empty-prefix form of the retained delimiter before
the retained payload is prepended.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow

open Turing
open Undec.Core.Holant.Complexity.TM2Run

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

/-- Restore the parsed entry onto the client input stack. -/
def moveEntry_evalsInTime
    (buffer : OuterState)
    (stored input retainedReverse index output
      innerInput : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .moveEntry) buffer input
        retainedReverse [] stored index [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inl .reverseIndex) none input
          retainedReverse [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (stored.reverse ++ innerInput))))
      (stored.length + 1) := by
  induction stored generalizing buffer innerInput with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_moveEntry_nil witness buffer input
            retainedReverse index output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .moveEntry) buffer input
              retainedReverse [] (bit :: stored)
              index [] [] [] output
              (inner witness).initialState
              (initInnerStacks witness innerInput))
            (some
              (cfg witness (.inl .moveEntry) (some bit)
                input retainedReverse [] stored index
                [] [] [] output
                (inner witness).initialState
                (initInnerStacks witness
                  (bit :: innerInput))))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_moveEntry_cons witness buffer bit stored
            input retainedReverse index output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .moveEntry) buffer input
            retainedReverse [] (bit :: stored)
            index [] [] [] output
            (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .moveEntry) (some bit) input
            retainedReverse [] stored index [] [] []
            output (inner witness).initialState
            (initInnerStacks witness
              (bit :: innerInput)))
          (some
            (cfg witness (.inl .reverseIndex) none input
              retainedReverse [] [] index [] [] [] output
              (inner witness).initialState
              (initInnerStacks witness
                (stored.reverse ++ bit :: innerInput))))
          firstStep
          (induction (some bit)
            (bit :: innerInput))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Move the complete canonical counter to private reverse storage. -/
def reverseIndex_evalsInTime
    (buffer : OuterState)
    (bits stored input retainedReverse output
      innerInput : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .reverseIndex) buffer input
        retainedReverse [] [] bits stored [] [] output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inl .pushIndexDelimiter) none input
          retainedReverse [] [] []
          (bits.reverse ++ stored) [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)))
      (bits.length + 1) := by
  induction bits generalizing buffer stored with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_reverseIndex_nil witness buffer stored
            input retainedReverse output innerInput))
  | cons bit bits induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .reverseIndex) buffer input
              retainedReverse [] [] (bit :: bits)
              stored [] [] output
              (inner witness).initialState
              (initInnerStacks witness innerInput))
            (some
              (cfg witness (.inl .reverseIndex) (some bit)
                input retainedReverse [] [] bits
                (bit :: stored) [] [] output
                (inner witness).initialState
                (initInnerStacks witness innerInput)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_reverseIndex_cons witness buffer bit bits
            stored input retainedReverse output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (bits.length + 1)
          (cfg witness (.inl .reverseIndex) buffer input
            retainedReverse [] [] (bit :: bits)
            stored [] [] output
            (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .reverseIndex) (some bit) input
            retainedReverse [] [] bits (bit :: stored)
            [] [] output (inner witness).initialState
            (initInnerStacks witness innerInput))
          (some
            (cfg witness (.inl .pushIndexDelimiter) none
              input retainedReverse [] [] []
              (bits.reverse ++ bit :: stored)
              [] [] output (inner witness).initialState
              (initInnerStacks witness innerInput)))
          firstStep
          (induction (some bit) (bit :: stored))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Restore a reverse-stored index while emitting its doubled payload.
The terminal step prepends the retained-component delimiter. -/
def buildIndex_evalsInTime
    (buffer : OuterState)
    (stored input retainedReverse index output
      innerInput : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .buildIndex) buffer input
        retainedReverse [] [] index stored [] [] output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inl .buildRetained) none input
          retainedReverse [] []
          (stored.reverse ++ index) [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (true ::
              framedListPayload stored.reverse ++
                innerInput))))
      (stored.length + 1) := by
  induction stored generalizing buffer index innerInput with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_buildIndex_nil witness buffer input
            retainedReverse index output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .buildIndex) buffer input
              retainedReverse [] [] index (bit :: stored)
              [] [] output (inner witness).initialState
              (initInnerStacks witness innerInput))
            (some
              (cfg witness (.inl .buildIndex) (some bit)
                input retainedReverse [] [] (bit :: index)
                stored [] [] output
                (inner witness).initialState
                (initInnerStacks witness
                  (false :: bit :: innerInput))))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_buildIndex_cons witness buffer bit stored
            input retainedReverse index output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .buildIndex) buffer input
            retainedReverse [] [] index (bit :: stored)
            [] [] output (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .buildIndex) (some bit) input
            retainedReverse [] [] (bit :: index) stored
            [] [] output (inner witness).initialState
            (initInnerStacks witness
              (false :: bit :: innerInput)))
          (some
            (cfg witness (.inl .buildRetained) none input
              retainedReverse [] []
              (stored.reverse ++ bit :: index)
              [] [] [] output
              (inner witness).initialState
              (initInnerStacks witness
                (true ::
                  framedListPayload stored.reverse ++
                    false :: bit :: innerInput))))
          firstStep
          (induction (some bit) (bit :: index)
            (false :: bit :: innerInput))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Construct the complete index/entry suffix and enter retained framing. -/
def prepareIndex_evalsInTime
    (buffer : OuterState)
    (entry index input retainedReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .moveEntry) buffer input
        retainedReverse [] entry.reverse index
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .buildRetained) none input
          retainedReverse [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (true ::
              productFirstFrame index ++ entry))))
      ((entry.length + 1) +
        (index.length + 1) + 1 +
        (index.length + 1)) := by
  have move :=
    moveEntry_evalsInTime witness buffer entry.reverse
      input retainedReverse index output []
  have reverse :=
    reverseIndex_evalsInTime witness none index []
      input retainedReverse output entry
  have delimiter :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .pushIndexDelimiter) none input
          retainedReverse [] [] [] index.reverse
          [] [] output (inner witness).initialState
          (initInnerStacks witness entry))
        (some
          (cfg witness (.inl .buildIndex) none input
            retainedReverse [] [] [] index.reverse
            [] [] output (inner witness).initialState
            (initInnerStacks witness
              (true :: entry))))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_pushIndexDelimiter witness none input
        retainedReverse index.reverse output entry)
  have build :=
    buildIndex_evalsInTime witness none index.reverse
      input retainedReverse [] output (true :: entry)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (entry.reverse.length + 1)
      (index.length + 1)
      (cfg witness (.inl .moveEntry) buffer input
        retainedReverse [] entry.reverse index
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .reverseIndex) none input
        retainedReverse [] [] index [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness entry))
      (some
        (cfg witness (.inl .pushIndexDelimiter) none input
          retainedReverse [] [] [] index.reverse
          [] [] output (inner witness).initialState
          (initInnerStacks witness entry)))
      (by simpa using move)
      (by simpa using reverse)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((entry.reverse.length + 1) +
        (index.length + 1))
      1
      (cfg witness (.inl .moveEntry) buffer input
        retainedReverse [] entry.reverse index
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .pushIndexDelimiter) none input
        retainedReverse [] [] [] index.reverse
        [] [] output (inner witness).initialState
        (initInnerStacks witness entry))
      (some
        (cfg witness (.inl .buildIndex) none input
          retainedReverse [] [] [] index.reverse
          [] [] output (inner witness).initialState
          (initInnerStacks witness
            (true :: entry))))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      delimiter
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((entry.reverse.length + 1) +
        (index.length + 1) + 1)
      (index.reverse.length + 1)
      (cfg witness (.inl .moveEntry) buffer input
        retainedReverse [] entry.reverse index
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .buildIndex) none input
        retainedReverse [] [] [] index.reverse
        [] [] output (inner witness).initialState
        (initInnerStacks witness
          (true :: entry)))
      (some
        (cfg witness (.inl .buildRetained) none input
          retainedReverse [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (true ::
              productFirstFrame index ++ entry))))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [productFirstFrame_eq_payload_append,
          List.append_assoc] using build)
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
