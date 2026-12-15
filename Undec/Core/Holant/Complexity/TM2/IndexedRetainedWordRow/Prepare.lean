module

public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Index

/-!
# Complete indexed retained-row client-call preparation

After `Index.lean` has constructed the index/entry suffix, this module
prepends the retained component while restoring its reverse-stored copy.
The endpoint is literally the supplied client's standard initial
configuration for

```lean
productFirstFrame retained ++
  productFirstFrame index ++ entry.
```

The public counter is preserved canonically and every private counter stack
is empty at the call boundary.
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

/-- Build the retained first-component frame while copying every retained
bit to restoration storage. -/
def buildRetained_evalsInTime
    (buffer : OuterState)
    (stored input retainedScratch index output
      innerInput : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .buildRetained) buffer input
        stored retainedScratch [] index [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inl .restoreRetained) none input
          [] (stored.reverse ++ retainedScratch)
          [] index [] [] [] output
          (inner witness).initialState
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
            input retainedScratch index output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .buildRetained) buffer input
              (bit :: stored) retainedScratch [] index
              [] [] [] output
              (inner witness).initialState
              (initInnerStacks witness innerInput))
            (some
              (cfg witness (.inl .buildRetained) (some bit)
                input stored (bit :: retainedScratch)
                [] index [] [] [] output
                (inner witness).initialState
                (initInnerStacks witness
                  (false :: bit :: innerInput))))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_buildRetained_cons witness buffer bit
            stored input retainedScratch index
            output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .buildRetained) buffer input
            (bit :: stored) retainedScratch [] index
            [] [] [] output
            (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .buildRetained) (some bit)
            input stored (bit :: retainedScratch)
            [] index [] [] [] output
            (inner witness).initialState
            (initInnerStacks witness
              (false :: bit :: innerInput)))
          (some
            (cfg witness (.inl .restoreRetained) none input
              []
              (stored.reverse ++ bit :: retainedScratch)
              [] index [] [] [] output
              (inner witness).initialState
              (initInnerStacks witness
                (framedListPayload stored.reverse ++
                  false :: bit :: innerInput))))
          firstStep
          (induction (some bit)
            (bit :: retainedScratch)
            (false :: bit :: innerInput))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Restore the encoded retained value and enter the client's main label. -/
def restoreRetained_evalsInTime
    (buffer : OuterState)
    (stored input retainedReverse index output
      innerInput : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .restoreRetained) buffer input
        retainedReverse stored [] index [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inr (inner witness).main) none input
          (stored.reverse ++ retainedReverse)
          [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)))
      (stored.length + 1) := by
  induction stored generalizing buffer retainedReverse with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_restoreRetained_nil witness buffer input
            retainedReverse index output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .restoreRetained) buffer input
              retainedReverse (bit :: stored)
              [] index [] [] [] output
              (inner witness).initialState
              (initInnerStacks witness innerInput))
            (some
              (cfg witness (.inl .restoreRetained) (some bit)
                input (bit :: retainedReverse) stored
                [] index [] [] [] output
                (inner witness).initialState
                (initInnerStacks witness innerInput)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_restoreRetained_cons witness buffer bit
            stored input retainedReverse index output
            innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .restoreRetained) buffer input
            retainedReverse (bit :: stored)
            [] index [] [] [] output
            (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .restoreRetained) (some bit)
            input (bit :: retainedReverse) stored
            [] index [] [] [] output
            (inner witness).initialState
            (initInnerStacks witness innerInput))
          (some
            (cfg witness (.inr (inner witness).main) none
              input
              (stored.reverse ++ bit :: retainedReverse)
              [] [] index [] [] [] output
              (inner witness).initialState
              (initInnerStacks witness innerInput)))
          firstStep
          (induction (some bit)
            (bit :: retainedReverse))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Prepare the exact three-component nested product consumed by the
indexed client. -/
def prepareCall_evalsInTime
    (buffer : OuterState)
    (retained index entry input output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .moveEntry) buffer input
        retained.reverse [] entry.reverse index
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inr (inner witness).main) none input
          retained.reverse [] [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (productFirstFrame retained ++
              productFirstFrame index ++ entry))))
      (((entry.length + 1) +
          (index.length + 1) + 1 +
          (index.length + 1)) +
        (retained.length + 1) +
        (retained.length + 1)) := by
  have indexPhase :=
    prepareIndex_evalsInTime witness buffer entry index
      input retained.reverse output
  have build :=
    buildRetained_evalsInTime witness none
      retained.reverse input [] index output
      (true :: productFirstFrame index ++ entry)
  have restore :=
    restoreRetained_evalsInTime witness none retained
      input [] index output
      (framedListPayload retained ++
        true :: productFirstFrame index ++ entry)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((entry.length + 1) +
        (index.length + 1) + 1 +
        (index.length + 1))
      (retained.reverse.length + 1)
      (cfg witness (.inl .moveEntry) buffer input
        retained.reverse [] entry.reverse index
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .buildRetained) none input
        retained.reverse [] [] index [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness
          (true :: productFirstFrame index ++ entry)))
      (some
        (cfg witness (.inl .restoreRetained) none input
          [] retained [] index [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (framedListPayload retained ++
              true :: productFirstFrame index ++ entry))))
      indexPhase
      (by simpa using build)
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (((entry.length + 1) +
          (index.length + 1) + 1 +
          (index.length + 1)) +
        (retained.reverse.length + 1))
      (retained.length + 1)
      (cfg witness (.inl .moveEntry) buffer input
        retained.reverse [] entry.reverse index
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .restoreRetained) none input
        [] retained [] index [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness
          (framedListPayload retained ++
            true :: productFirstFrame index ++ entry)))
      (some
        (cfg witness (.inr (inner witness).main) none
          input retained.reverse [] [] index [] [] []
          output (inner witness).initialState
          (initInnerStacks witness
            (productFirstFrame retained ++
              productFirstFrame index ++ entry))))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [productFirstFrame_eq_payload_append,
          List.append_assoc] using restore)
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
