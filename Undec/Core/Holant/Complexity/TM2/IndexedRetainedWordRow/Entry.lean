module

public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Increment

/-!
# One complete indexed retained-row entry

This module composes physical frame parsing, exact three-component client
input construction, the client's declared bounded run, result framing, and
one canonical counter increment.  It is the induction step for the complete
row traversal.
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

/-- Declared cost of consuming, transforming, framing, and indexing one
physical row entry.  Only the embedded client portion is an upper bound. -/
def entryTime
    (retained : Retained)
    (index : ℕ)
    (entry : Entry) : ℕ :=
  (TM2FramedList.payloadFrame
      (entryEncoding.encode entry)).length +
    (((entryEncoding.size entry + 1) +
        (natBitEncoding.size index + 1) + 1 +
        (natBitEncoding.size index + 1)) +
      (retainedEncoding.size retained + 1) +
      (retainedEncoding.size retained + 1)) +
    clientTime witness retained index entry +
    (resultEncoding.size
        (transform (retained, (index, entry))) + 1) +
    1 +
    (resultEncoding.size
        (transform (retained, (index, entry))) + 1) +
    incrementTime (natBitEncoding.encode index)

/-- One complete framed entry is consumed, its transformed frame is
prepended to reverse output, and the physical counter advances by one. -/
def entry_evalsInTime
    (buffer : OuterState)
    (retained : Retained)
    (index : ℕ)
    (entry : Entry)
    (remaining output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode index)
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken) none remaining
          (retainedEncoding.encode retained).reverse
          [] [] (natBitEncoding.encode (index + 1))
          [] [] []
          (framedListElement resultEncoding
              (transform (retained, (index, entry))) ++
            output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (entryTime witness retained index entry) := by
  have scan :=
    scanEntry_evalsInTime witness buffer
      (entryEncoding.encode entry)
      remaining
      (retainedEncoding.encode retained).reverse
      [] (natBitEncoding.encode index) output
  have prepare :=
    prepareCall_evalsInTime witness (some false)
      (retainedEncoding.encode retained)
      (natBitEncoding.encode index)
      (entryEncoding.encode entry) remaining output
  have invoke :=
    invoke_evalsInTime witness retained index entry
      remaining output
  have frame :=
    frameResult_evalsInTime witness none
      (transform (retained, (index, entry)))
      remaining
      (retainedEncoding.encode retained).reverse
      (natBitEncoding.encode index) output
  have increment :=
    increment_evalsInTime witness none remaining
      (retainedEncoding.encode retained).reverse
      [] (natBitEncoding.encode index)
      (framedListElement resultEncoding
          (transform (retained, (index, entry))) ++
        output)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (TM2FramedList.payloadFrame
          (entryEncoding.encode entry)).length
      (((entryEncoding.size entry + 1) +
          (natBitEncoding.size index + 1) + 1 +
          (natBitEncoding.size index + 1)) +
        (retainedEncoding.size retained + 1) +
        (retainedEncoding.size retained + 1))
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode index)
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .moveEntry) (some false)
        remaining
        (retainedEncoding.encode retained).reverse
        [] (entryEncoding.encode entry).reverse
        (natBitEncoding.encode index)
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inr (inner witness).main) none
          remaining
          (retainedEncoding.encode retained).reverse
          [] [] (natBitEncoding.encode index)
          [] [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (productFirstFrame
                (retainedEncoding.encode retained) ++
              productFirstFrame
                (natBitEncoding.encode index) ++
              entryEncoding.encode entry))))
      (by simpa using scan)
      prepare
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((TM2FramedList.payloadFrame
          (entryEncoding.encode entry)).length +
        (((entryEncoding.size entry + 1) +
            (natBitEncoding.size index + 1) + 1 +
            (natBitEncoding.size index + 1)) +
          (retainedEncoding.size retained + 1) +
          (retainedEncoding.size retained + 1)))
      (clientTime witness retained index entry)
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode index)
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inr (inner witness).main) none
        remaining
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode index)
        [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness
          (productFirstFrame
              (retainedEncoding.encode retained) ++
            productFirstFrame
              (natBitEncoding.encode index) ++
            entryEncoding.encode entry)))
      (some
        (cfg witness (.inl .collect) none remaining
          (retainedEncoding.encode retained).reverse
          [] [] (natBitEncoding.encode index)
          [] [] [] output
          (inner witness).initialState
          (haltInnerStacks witness
            (resultEncoding.encode
              (transform
                (retained, (index, entry)))))))
      (by
        (convert firstTwo using 1; omega))
      invoke
  have firstFour :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((TM2FramedList.payloadFrame
          (entryEncoding.encode entry)).length +
        (((entryEncoding.size entry + 1) +
            (natBitEncoding.size index + 1) + 1 +
            (natBitEncoding.size index + 1)) +
          (retainedEncoding.size retained + 1) +
          (retainedEncoding.size retained + 1)) +
        clientTime witness retained index entry)
      ((resultEncoding.size
            (transform (retained, (index, entry))) + 1) +
        1 +
        (resultEncoding.size
            (transform (retained, (index, entry))) + 1))
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode index)
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .collect) none remaining
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode index)
        [] [] [] output
        (inner witness).initialState
        (haltInnerStacks witness
          (resultEncoding.encode
            (transform (retained, (index, entry))))))
      (some
        (cfg witness (.inl .increment) none remaining
          (retainedEncoding.encode retained).reverse
          [] [] (natBitEncoding.encode index)
          [] [] []
          (framedListElement resultEncoding
              (transform (retained, (index, entry))) ++
            output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by
        (convert firstThree using 1; omega))
      frame
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((TM2FramedList.payloadFrame
          (entryEncoding.encode entry)).length +
        (((entryEncoding.size entry + 1) +
            (natBitEncoding.size index + 1) + 1 +
            (natBitEncoding.size index + 1)) +
          (retainedEncoding.size retained + 1) +
          (retainedEncoding.size retained + 1)) +
        clientTime witness retained index entry +
        ((resultEncoding.size
              (transform (retained, (index, entry))) + 1) +
          1 +
          (resultEncoding.size
              (transform (retained, (index, entry))) + 1)))
      (incrementTime (natBitEncoding.encode index))
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode index)
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .increment) none remaining
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode index)
        [] [] []
        (framedListElement resultEncoding
            (transform (retained, (index, entry))) ++
          output)
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken) none remaining
          (retainedEncoding.encode retained).reverse
          [] [] (natBitEncoding.encode (index + 1))
          [] [] []
          (framedListElement resultEncoding
              (transform (retained, (index, entry))) ++
            output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by
        (convert firstFour using 1; omega))
      (by
        rw [successorBits_encodeNat index] at increment
        exact increment)
  (convert complete using 1;
    simp only [entryTime];
    omega)

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
