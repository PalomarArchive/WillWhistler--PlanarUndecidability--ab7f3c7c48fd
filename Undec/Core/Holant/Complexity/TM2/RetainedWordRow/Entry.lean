module

public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow.Call

/-!
# One complete generic retained-row entry

This module composes entry parsing, exact product reconstruction, the
client's declared bounded run, and result framing.  It is the induction
step used by the complete row traversal.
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

/-- Exact declared cost of consuming, transforming, and framing one row
entry.  The client portion is an upper bound; every caller portion is exact. -/
def entryTime
    (retained : Retained)
    (entry : Entry) : ℕ :=
  (TM2FramedList.payloadFrame
      (entryEncoding.encode entry)).length +
    ((entryEncoding.size entry + 1) + 1 +
      (retainedEncoding.size retained + 1) +
      (retainedEncoding.size retained + 1)) +
    clientTime witness retained entry +
    (resultEncoding.size
        (transform (retained, entry)) + 1) +
    1 +
    (resultEncoding.size
        (transform (retained, entry)) + 1)

/-- One complete framed entry is consumed and its transformed frame is
prepended to the reverse-order output. -/
def entry_evalsInTime
    (buffer : OuterState)
    (retained : Retained)
    (entry : Entry)
    (remaining output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (retainedEncoding.encode retained).reverse
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken) none remaining
          (retainedEncoding.encode retained).reverse
          [] [] []
          (framedListElement resultEncoding
              (transform (retained, entry)) ++
            output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (entryTime witness retained entry) := by
  have scan :=
    scanEntry_evalsInTime witness buffer
      (entryEncoding.encode entry)
      remaining
      (retainedEncoding.encode retained).reverse
      [] output
  have prepare :=
    prepareCall_evalsInTime witness (some false)
      (retainedEncoding.encode retained)
      (entryEncoding.encode entry) remaining output
  have invoke :=
    invoke_evalsInTime witness retained entry
      remaining output
  have frame :=
    frameResult_evalsInTime witness none
      (transform (retained, entry))
      remaining
      (retainedEncoding.encode retained).reverse
      output
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (TM2FramedList.payloadFrame
          (entryEncoding.encode entry)).length
      ((entryEncoding.size entry + 1) + 1 +
        (retainedEncoding.size retained + 1) +
        (retainedEncoding.size retained + 1))
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (retainedEncoding.encode retained).reverse
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .moveEntry) (some false)
        remaining
        (retainedEncoding.encode retained).reverse
        [] (entryEncoding.encode entry).reverse []
        output (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inr (inner witness).main) none
          remaining
          (retainedEncoding.encode retained).reverse
          [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (productFirstFrame
                (retainedEncoding.encode retained) ++
              entryEncoding.encode entry))))
      (by simpa using scan)
      prepare
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((TM2FramedList.payloadFrame
          (entryEncoding.encode entry)).length +
        ((entryEncoding.size entry + 1) + 1 +
          (retainedEncoding.size retained + 1) +
          (retainedEncoding.size retained + 1)))
      (clientTime witness retained entry)
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (retainedEncoding.encode retained).reverse
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inr (inner witness).main) none
        remaining
        (retainedEncoding.encode retained).reverse
        [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness
          (productFirstFrame
              (retainedEncoding.encode retained) ++
            entryEncoding.encode entry)))
      (some
        (cfg witness (.inl .collect) none remaining
          (retainedEncoding.encode retained).reverse
          [] [] [] output
          (inner witness).initialState
          (haltInnerStacks witness
            (resultEncoding.encode
              (transform (retained, entry))))))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      invoke
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((TM2FramedList.payloadFrame
          (entryEncoding.encode entry)).length +
        ((entryEncoding.size entry + 1) + 1 +
          (retainedEncoding.size retained + 1) +
          (retainedEncoding.size retained + 1)) +
        clientTime witness retained entry)
      ((resultEncoding.size
            (transform (retained, entry)) + 1) +
        1 +
        (resultEncoding.size
            (transform (retained, entry)) + 1))
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (retainedEncoding.encode retained).reverse
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .collect) none remaining
        (retainedEncoding.encode retained).reverse
        [] [] [] output
        (inner witness).initialState
        (haltInnerStacks witness
          (resultEncoding.encode
            (transform (retained, entry)))))
      (some
        (cfg witness (.inl .listToken) none remaining
          (retainedEncoding.encode retained).reverse
          [] [] []
          (framedListElement resultEncoding
              (transform (retained, entry)) ++
            output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      frame
  simpa [entryTime,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2RetainedWordRow
