module

public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow.Entry

/-!
# Complete generic retained-value row run

The recursive scan invokes the independently audited client once per
physical list frame and prepends each result frame.  The first-phase output
is therefore the reverse of the intended pointwise map.  This module proves
the complete standard initial-to-halt run; generic framed-list reversal is
composed only at the public order-preserving endpoint.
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

/-- Semantic first-phase output. -/
def reverseMapWords
    (transform :
      Retained × Entry → Result)
    (words : Retained × List Entry) :
    List Result :=
  (mapWords transform words).reverse

/-- Declared recursive caller cost before the final list token. -/
def rowScanTime
    (retained : Retained) :
    List Entry → ℕ
  | [] => 0
  | entry :: entries =>
      rowScanTime retained entries +
        entryTime witness retained entry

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

/-- Recursively transform every framed row entry, leaving the final `11`
token for the explicit finishing phase. -/
def scanRow_evalsInTime
    (buffer : OuterState)
    (retained : Retained)
    (entries : List Entry)
    (output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer
        (framedListBody entryEncoding entries ++
          [true, true])
        (retainedEncoding.encode retained).reverse
        [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken)
          (rowFinalBuffer buffer entries) [true, true]
          (retainedEncoding.encode retained).reverse
          [] [] []
          (framedListBody resultEncoding
              (reverseMapWords transform
                (retained, entries)) ++
            output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (rowScanTime witness retained entries) := by
  induction entries generalizing buffer output with
  | nil =>
      simpa [rowScanTime, rowFinalBuffer,
        reverseMapWords, mapWords] using
        (StateTransition.EvalsToInTime.refl
          (machine witness).step
          (cfg witness (.inl .listToken) buffer
            [true, true]
            (retainedEncoding.encode retained).reverse
            [] [] []
            output (inner witness).initialState
            (emptyInnerStacks witness)))
  | cons entry entries induction =>
      have first :=
        entry_evalsInTime witness buffer retained entry
          (framedListBody entryEncoding entries ++
            [true, true])
          output
      have tail :=
        induction none
          (framedListElement resultEncoding
              (transform (retained, entry)) ++ output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step
          (entryTime witness retained entry)
          (rowScanTime witness retained entries)
          (cfg witness (.inl .listToken) buffer
            (framedListBody entryEncoding
                (entry :: entries) ++ [true, true])
            (retainedEncoding.encode retained).reverse
            [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .listToken) none
            (framedListBody entryEncoding entries ++
              [true, true])
            (retainedEncoding.encode retained).reverse
            [] [] []
            (framedListElement resultEncoding
                (transform (retained, entry)) ++ output)
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .listToken) none
              [true, true]
              (retainedEncoding.encode retained).reverse
              [] [] []
              (framedListBody resultEncoding
                  (reverseMapWords transform
                    (retained, entries)) ++
                framedListElement resultEncoding
                  (transform (retained, entry)) ++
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
      · simp [rowFinalBuffer, reverseMapWords,
          mapWords, framedListBody_append,
          List.append_assoc]
      · simp [rowScanTime, Nat.add_comm]

/-- Discard the encoded retained value at the final public halt. -/
def dropRetained_evalsInTime
    (buffer : OuterState)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .dropRetained) buffer []
        stored [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness) output))
      (stored.length + 1) := by
  induction stored generalizing buffer with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_dropRetained_nil witness buffer output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .dropRetained) buffer []
              (bit :: stored) [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .dropRetained) (some bit)
                [] stored [] [] [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_dropRetained_cons witness buffer bit
            stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .dropRetained) buffer []
            (bit :: stored) [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .dropRetained) (some bit) []
            stored [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (Turing.haltList (machine witness) output))
          firstStep (induction (some bit))
      simpa using complete

/-- Consume the final `11` token and discard the encoded retained value. -/
def finishRow_evalsInTime
    (buffer : OuterState)
    (retained output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer [true, true]
        retained.reverse [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness) output))
      (retained.length + 3) := by
  have token :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .listToken) buffer [true, true]
          retained.reverse [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness))
        (some
          (cfg witness (.inl .listControl) (some true)
            [true] retained.reverse [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness)))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_listToken_control witness buffer true []
        retained.reverse [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
  have control :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .listControl) (some true)
          [true] retained.reverse [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness))
        (some
          (cfg witness (.inl .dropRetained) (some true)
            [] retained.reverse [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness)))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_listControl_finish witness
        (some true) retained.reverse output)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step 1 1
      (cfg witness (.inl .listToken) buffer [true, true]
        retained.reverse [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .listControl) (some true)
        [true] retained.reverse [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .dropRetained) (some true)
          [] retained.reverse [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      token control
  have dropped :=
    dropRetained_evalsInTime witness
      (some true) retained.reverse output
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step 2
      (retained.reverse.length + 1)
      (cfg witness (.inl .listToken) buffer [true, true]
        retained.reverse [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .dropRetained) (some true)
        [] retained.reverse [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness) output))
      (by simpa using firstTwo)
      dropped
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-- Complete declared cost of the reverse-emitting row phase. -/
def reverseRowTime
    (retained : Retained)
    (entries : List Entry) : ℕ :=
  1 + (2 * retainedEncoding.size retained + 1) +
    rowScanTime witness retained entries +
    (retainedEncoding.size retained + 3)

/-- Complete standard run under the retained-value/framed-row product
encoding. -/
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
          [] [] [] [] []
          (inner witness).initialState
          (emptyInnerStacks witness))
        (some
          (cfg witness (.inl .firstToken) none
            (productFirstFrame
                (retainedEncoding.encode retained) ++
              (listBitEncoding entryEncoding).encode entries)
            [] [] [] [] [true, true]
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
      [] [true, true]
  have rowScan :=
    scanRow_evalsInTime witness (some true)
      retained entries [true, true]
  have finish :=
    finishRow_evalsInTime witness
      (rowFinalBuffer (some true) entries)
      (retainedEncoding.encode retained)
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
        [] [] [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .firstToken) none
        (productFirstFrame
            (retainedEncoding.encode retained) ++
          (listBitEncoding entryEncoding).encode entries)
        [] [] [] [] [true, true]
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken) (some true)
          ((listBitEncoding entryEncoding).encode entries)
          (retainedEncoding.encode retained).reverse
          [] [] [] [true, true]
          (inner witness).initialState
          (emptyInnerStacks witness)))
      initialise
      (by
        simpa [BitEncoding.size] using firstScan)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (1 + (2 * retainedEncoding.size retained + 1))
      (rowScanTime witness retained entries)
      (cfg witness (.inl .initialise) none
        (productFirstFrame
            (retainedEncoding.encode retained) ++
          (listBitEncoding entryEncoding).encode entries)
        [] [] [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .listToken) (some true)
        ((listBitEncoding entryEncoding).encode entries)
        (retainedEncoding.encode retained).reverse
        [] [] [] [true, true]
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken)
          (rowFinalBuffer (some true) entries)
          [true, true]
          (retainedEncoding.encode retained).reverse
          [] [] []
          ((outputEncoding resultEncoding).encode
            (reverseMapWords transform
              (retained, entries)))
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [outputEncoding,
          listBitEncoding_encode_eq_body] using rowScan)
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (1 + (2 * retainedEncoding.size retained + 1) +
        rowScanTime witness retained entries)
      (retainedEncoding.size retained + 3)
      (cfg witness (.inl .initialise) none
        (productFirstFrame
            (retainedEncoding.encode retained) ++
          (listBitEncoding entryEncoding).encode entries)
        [] [] [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .listToken)
        (rowFinalBuffer (some true) entries)
        [true, true]
        (retainedEncoding.encode retained).reverse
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
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      finish
  simpa [inputEncoding, outputEncoding,
    prodBitEncoding_encode,
    listBitEncoding_encode_eq_body,
    BitEncoding.size,
    reverseRowTime,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2RetainedWordRow
