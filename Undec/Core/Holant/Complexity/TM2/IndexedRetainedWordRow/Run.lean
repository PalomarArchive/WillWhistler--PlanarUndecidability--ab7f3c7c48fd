module

public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Entry

/-!
# Complete indexed retained-value row run

The recursive scan starts from an arbitrary natural offset, invokes the
client once per physical frame, and advances the canonical counter after
each invocation.  Result frames are prepended, so the first phase emits the
reverse of the indexed semantic map.  The public zero-based theorem then
cleans both retained storage and the final counter at the literal standard
halt.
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

/-- Semantic reverse output from an arbitrary starting offset. -/
def reverseMapWordsFrom
    (transform : Retained × (ℕ × Entry) → Result)
    (retained : Retained)
    (offset : ℕ)
    (entries : List Entry) :
    List Result :=
  (mapWordsFrom transform retained offset entries).reverse

/-- Semantic first-phase output for the public zero-based map. -/
def reverseMapWords
    (transform : Retained × (ℕ × Entry) → Result)
    (words : Retained × List Entry) :
    List Result :=
  (mapWords transform words).reverse

/-- Declared recursive caller cost before the final list token. -/
def rowScanTime
    (retained : Retained) :
    ℕ → List Entry → ℕ
  | _, [] => 0
  | offset, entry :: entries =>
      rowScanTime retained (offset + 1) entries +
        entryTime witness retained offset entry

/-- The scanner preserves its incoming buffer only for an empty row. -/
def rowFinalBuffer
    (buffer : OuterState) :
    List Entry → OuterState
  | [] => buffer
  | _ :: _ => none

@[simp]
theorem rowFinalBuffer_none
    (entries : List Entry) :
    rowFinalBuffer none entries = none := by
  cases entries <;> rfl

/-- Recursively transform every physical frame from an arbitrary offset,
leaving the final `11` token for cleanup. -/
def scanRow_evalsInTime
    (buffer : OuterState)
    (retained : Retained)
    (offset : ℕ)
    (entries : List Entry)
    (output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer
        (framedListBody entryEncoding entries ++
          [true, true])
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode offset)
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken)
          (rowFinalBuffer buffer entries) [true, true]
          (retainedEncoding.encode retained).reverse
          [] []
          (natBitEncoding.encode
            (offset + entries.length))
          [] [] []
          (framedListBody resultEncoding
              (reverseMapWordsFrom transform retained
                offset entries) ++
            output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (rowScanTime witness retained offset entries) := by
  induction entries generalizing buffer offset output with
  | nil =>
      simpa [rowScanTime, rowFinalBuffer,
        reverseMapWordsFrom, mapWordsFrom,
        indexedEntriesFrom,
        TM2RetainedWordRow.mapWords] using
        (StateTransition.EvalsToInTime.refl
          (machine witness).step
          (cfg witness (.inl .listToken) buffer
            [true, true]
            (retainedEncoding.encode retained).reverse
            [] [] (natBitEncoding.encode offset)
            [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness)))
  | cons entry entries induction =>
      have first :=
        entry_evalsInTime witness buffer retained offset
          entry
          (framedListBody entryEncoding entries ++
            [true, true])
          output
      have tail :=
        induction none (offset + 1)
          (framedListElement resultEncoding
              (transform (retained, (offset, entry))) ++
            output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step
          (entryTime witness retained offset entry)
          (rowScanTime witness retained
            (offset + 1) entries)
          (cfg witness (.inl .listToken) buffer
            (framedListBody entryEncoding
                (entry :: entries) ++ [true, true])
            (retainedEncoding.encode retained).reverse
            [] [] (natBitEncoding.encode offset)
            [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .listToken) none
            (framedListBody entryEncoding entries ++
              [true, true])
            (retainedEncoding.encode retained).reverse
            [] [] (natBitEncoding.encode (offset + 1))
            [] [] []
            (framedListElement resultEncoding
                (transform (retained, (offset, entry))) ++
              output)
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .listToken) none
              [true, true]
              (retainedEncoding.encode retained).reverse
              [] []
              (natBitEncoding.encode
                ((offset + 1) + entries.length))
              [] [] []
              (framedListBody resultEncoding
                  (reverseMapWordsFrom transform retained
                    (offset + 1) entries) ++
                framedListElement resultEncoding
                  (transform
                    (retained, (offset, entry))) ++
                output)
              (inner witness).initialState
              (emptyInnerStacks witness)))
          (by
            simpa [TM2FramedList.payloadFrame,
              framedListElement,
              List.append_assoc] using first)
          (by
            simpa [List.append_assoc] using tail)
      convert complete using 1
      · simp [rowFinalBuffer, reverseMapWordsFrom,
          mapWordsFrom, indexedEntriesFrom,
          TM2RetainedWordRow.mapWords,
          List.append_assoc, Nat.add_assoc,
          Nat.add_comm entries.length 1]
      · rfl

/-- Discard reverse-stored retained data and enter counter cleanup. -/
def dropRetained_evalsInTime
    (buffer : OuterState)
    (stored index output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .dropRetained) buffer []
        stored [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .dropIndex) none []
          [] [] [] index [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (stored.length + 1) := by
  induction stored generalizing buffer with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_dropRetained_nil witness buffer
            index output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .dropRetained) buffer []
              (bit :: stored) [] [] index [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .dropRetained) (some bit)
                [] stored [] [] index [] [] [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_dropRetained_cons witness buffer bit
            stored index output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .dropRetained) buffer []
            (bit :: stored) [] [] index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .dropRetained) (some bit) []
            stored [] [] index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .dropIndex) none []
              [] [] [] index [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          firstStep (induction (some bit))
      simpa using complete

/-- Discard the final canonical counter word. -/
def dropIndex_evalsInTime
    (buffer : OuterState)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .dropIndex) buffer []
        [] [] [] stored [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness) output))
      (stored.length + 1) := by
  induction stored generalizing buffer with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_dropIndex_nil witness buffer output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .dropIndex) buffer []
              [] [] [] (bit :: stored) [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .dropIndex) (some bit) []
                [] [] [] stored [] [] [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_dropIndex_cons witness buffer bit
            stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .dropIndex) buffer []
            [] [] [] (bit :: stored) [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .dropIndex) (some bit) []
            [] [] [] stored [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (Turing.haltList (machine witness) output))
          firstStep (induction (some bit))
      simpa using complete

/-- Consume the final `11` token and destroy both private persistent words. -/
def finishRow_evalsInTime
    (buffer : OuterState)
    (retained index output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer [true, true]
        retained.reverse [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness) output))
      (retained.length + index.length + 4) := by
  have token :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .listToken) buffer [true, true]
          retained.reverse [] [] index [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness))
        (some
          (cfg witness (.inl .listControl) (some true)
            [true] retained.reverse [] [] index [] [] []
            output (inner witness).initialState
            (emptyInnerStacks witness)))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_listToken_control witness buffer true []
        retained.reverse [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
  have control :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .listControl) (some true)
          [true] retained.reverse [] [] index [] [] []
          output (inner witness).initialState
          (emptyInnerStacks witness))
        (some
          (cfg witness (.inl .dropRetained) (some true)
            [] retained.reverse [] [] index [] [] []
            output (inner witness).initialState
            (emptyInnerStacks witness)))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_listControl_finish witness (some true) []
        retained.reverse [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step 1 1
      (cfg witness (.inl .listToken) buffer [true, true]
        retained.reverse [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .listControl) (some true)
        [true] retained.reverse [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .dropRetained) (some true)
          [] retained.reverse [] [] index [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      token control
  have droppedRetained :=
    dropRetained_evalsInTime witness (some true)
      retained.reverse index output
  have droppedIndex :=
    dropIndex_evalsInTime witness none index output
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step 2
      (retained.reverse.length + 1)
      (cfg witness (.inl .listToken) buffer [true, true]
        retained.reverse [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .dropRetained) (some true)
        [] retained.reverse [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .dropIndex) none []
          [] [] [] index [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by simpa using firstTwo)
      droppedRetained
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (2 + (retained.reverse.length + 1))
      (index.length + 1)
      (cfg witness (.inl .listToken) buffer [true, true]
        retained.reverse [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .dropIndex) none []
        [] [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness) output))
      (by
        (convert firstThree using 1; omega))
      droppedIndex
  (convert complete using 1; simp; omega)

/-- Complete declared cost of the reverse-emitting indexed row phase. -/
def reverseRowTime
    (retained : Retained)
    (entries : List Entry) : ℕ :=
  1 + (2 * retainedEncoding.size retained + 1) +
    rowScanTime witness retained 0 entries +
    (retainedEncoding.size retained +
      natBitEncoding.size entries.length + 4)

/-- Complete standard run for the zero-based reverse-emitting host. -/
def reverseMapWords_evalsInTime
    (retained : Retained)
    (entries : List Entry) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (Turing.initList (machine witness)
        ((inputEncoding retainedEncoding
            entryEncoding).encode
          (retained, entries)))
      (some
        (Turing.haltList (machine witness)
          ((outputEncoding resultEncoding).encode
            (reverseMapWords transform
              (retained, entries)))))
      (reverseRowTime witness retained entries) := by
  rw [initList_eq_cfg]
  have initialise :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .initialise) none
          (productFirstFrame
              (retainedEncoding.encode retained) ++
            (listBitEncoding entryEncoding).encode entries)
          [] [] [] [] [] [] [] []
          (inner witness).initialState
          (emptyInnerStacks witness))
        (some
          (cfg witness (.inl .firstToken) none
            (productFirstFrame
                (retainedEncoding.encode retained) ++
              (listBitEncoding entryEncoding).encode entries)
            [] [] [] [] [] [] [] [true, true]
            (inner witness).initialState
            (emptyInnerStacks witness)))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_initialise witness
        (productFirstFrame
            (retainedEncoding.encode retained) ++
          (listBitEncoding entryEncoding).encode entries))
  have firstScan :=
    scanFirst_evalsInTime witness none
      (retainedEncoding.encode retained)
      ((listBitEncoding entryEncoding).encode entries)
      [] [] [true, true]
  have rowScan :=
    scanRow_evalsInTime witness (some true)
      retained 0 entries [true, true]
  have encodeZero :
      natBitEncoding.encode 0 = [] :=
    rfl
  rw [encodeZero] at rowScan
  have finish :=
    finishRow_evalsInTime witness
      (rowFinalBuffer (some true) entries)
      (retainedEncoding.encode retained)
      (natBitEncoding.encode entries.length)
      ((outputEncoding resultEncoding).encode
        (reverseMapWords transform
          (retained, entries)))
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step 1
      (2 * retainedEncoding.size retained + 1)
      (cfg witness (.inl .initialise) none
        (productFirstFrame
            (retainedEncoding.encode retained) ++
          (listBitEncoding entryEncoding).encode entries)
        [] [] [] [] [] [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .firstToken) none
        (productFirstFrame
            (retainedEncoding.encode retained) ++
          (listBitEncoding entryEncoding).encode entries)
        [] [] [] [] [] [] [] [true, true]
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken) (some true)
          ((listBitEncoding entryEncoding).encode entries)
          (retainedEncoding.encode retained).reverse
          [] [] [] [] [] [] [true, true]
          (inner witness).initialState
          (emptyInnerStacks witness)))
      initialise
      (by
        simpa [BitEncoding.size] using firstScan)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (1 + (2 * retainedEncoding.size retained + 1))
      (rowScanTime witness retained 0 entries)
      (cfg witness (.inl .initialise) none
        (productFirstFrame
            (retainedEncoding.encode retained) ++
          (listBitEncoding entryEncoding).encode entries)
        [] [] [] [] [] [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .listToken) (some true)
        ((listBitEncoding entryEncoding).encode entries)
        (retainedEncoding.encode retained).reverse
        [] [] [] [] [] [] [true, true]
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken)
          (rowFinalBuffer (some true) entries)
          [true, true]
          (retainedEncoding.encode retained).reverse
          [] [] (natBitEncoding.encode entries.length)
          [] [] []
          ((outputEncoding resultEncoding).encode
            (reverseMapWords transform
              (retained, entries)))
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by
        (convert firstTwo using 1; omega))
      (by
        simpa [outputEncoding,
          reverseMapWords, mapWords,
          reverseMapWordsFrom, mapWordsFrom,
          indexRow, indexedEntries,
          indexedEntriesFrom,
          TM2RetainedWordRow.mapWords,
          listBitEncoding_encode_eq_body] using rowScan)
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (1 + (2 * retainedEncoding.size retained + 1) +
        rowScanTime witness retained 0 entries)
      (retainedEncoding.size retained +
        natBitEncoding.size entries.length + 4)
      (cfg witness (.inl .initialise) none
        (productFirstFrame
            (retainedEncoding.encode retained) ++
          (listBitEncoding entryEncoding).encode entries)
        [] [] [] [] [] [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .listToken)
        (rowFinalBuffer (some true) entries)
        [true, true]
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode entries.length)
        [] [] []
        ((outputEncoding resultEncoding).encode
          (reverseMapWords transform
            (retained, entries)))
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness)
          ((outputEncoding resultEncoding).encode
            (reverseMapWords transform
              (retained, entries)))))
      (by
        (convert firstThree using 1; omega))
      (by
        simpa [BitEncoding.size] using finish)
  simpa [inputEncoding, outputEncoding,
    prodBitEncoding_encode,
    listBitEncoding_encode_eq_body,
    BitEncoding.size,
    reverseRowTime,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
