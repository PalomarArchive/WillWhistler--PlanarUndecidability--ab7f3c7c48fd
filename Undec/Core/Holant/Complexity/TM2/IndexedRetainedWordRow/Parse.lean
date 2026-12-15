module

public import Undec.Core.Holant.Complexity.TM2.FramedList
public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Local

/-!
# Parsing phases of the indexed retained-row host

The retained product component is scanned once.  Each physical list entry
is then captured in reverse order.  Both exact runs preserve the canonical
index stack and leave the counter's private reversal and carry stacks empty.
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

/-- The product's first frame is the doubled payload followed by its
one-bit delimiter. -/
theorem productFirstFrame_eq_payload_append
    (word : List Bool) :
    productFirstFrame word =
      framedListPayload word ++ [true] := by
  induction word with
  | nil =>
      rfl
  | cons bit word induction =>
      simp [productFirstFrame,
        framedListPayload, induction]

/-- Parse the retained first component once. -/
def scanFirst_evalsInTime
    (buffer : OuterState)
    (first remaining stored index output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .firstToken) buffer
        (productFirstFrame first ++ remaining)
        stored [] [] index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken) (some true)
          remaining (first.reverse ++ stored)
          [] [] index [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (2 * first.length + 1) := by
  induction first generalizing buffer stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one (machine witness).step
          (step_firstToken_delimiter witness buffer
            remaining stored [] [] index [] [] []
            output (inner witness).initialState
            (emptyInnerStacks witness)))
  | cons bit first induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .firstToken) buffer
              (productFirstFrame (bit :: first) ++
                remaining)
              stored [] [] index [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .firstPayload)
                (some false)
                (bit :: productFirstFrame first ++
                  remaining)
                stored [] [] index [] [] [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (by
            simpa [productFirstFrame,
                List.append_assoc] using
              (step_firstToken_payload witness buffer bit
                (productFirstFrame first ++ remaining)
                stored [] [] index [] [] [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
      have payloadStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .firstPayload)
              (some false)
              (bit :: productFirstFrame first ++
                remaining)
              stored [] [] index [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .firstToken) (some bit)
                (productFirstFrame first ++ remaining)
                (bit :: stored) [] [] index [] [] []
                output (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_firstPayload witness (some false) bit
            (productFirstFrame first ++ remaining)
            stored [] [] index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1 1
          (cfg witness (.inl .firstToken) buffer
            (productFirstFrame (bit :: first) ++
              remaining)
            stored [] [] index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .firstPayload)
            (some false)
            (bit :: productFirstFrame first ++ remaining)
            stored [] [] index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .firstToken) (some bit)
              (productFirstFrame first ++ remaining)
              (bit :: stored) [] [] index [] [] []
              output (inner witness).initialState
              (emptyInnerStacks witness)))
          tokenStep payloadStep
      have tailRun :=
        induction (some bit) (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 2
          (2 * first.length + 1)
          (cfg witness (.inl .firstToken) buffer
            (productFirstFrame (bit :: first) ++
              remaining)
            stored [] [] index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .firstToken) (some bit)
            (productFirstFrame first ++ remaining)
            (bit :: stored) [] [] index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .listToken) (some true)
              remaining
              (first.reverse ++ bit :: stored)
              [] [] index [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          (by simpa using firstTwo)
          tailRun
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc, Nat.mul_add]

/-- Scan one complete physical entry payload into reverse order. -/
def scanEntry_evalsInTime
    (buffer : OuterState)
    (entry remaining retainedReverse stored
      index output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame entry ++ remaining)
        retainedReverse [] stored index [] [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .moveEntry) (some false)
          remaining retainedReverse []
          (entry.reverse ++ stored) index [] [] []
          output (inner witness).initialState
          (emptyInnerStacks witness)))
      (TM2FramedList.payloadFrame entry).length := by
  induction entry generalizing buffer stored with
  | nil =>
      have tokenStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .listToken) buffer
              (TM2FramedList.payloadFrame [] ++ remaining)
              retainedReverse [] stored index [] [] []
              output (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .listControl) (some true)
                (false :: remaining)
                retainedReverse [] stored index [] [] []
                output (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (by
            simpa [TM2FramedList.payloadFrame] using
              (step_listToken_control witness buffer
                false remaining retainedReverse []
                stored index [] [] [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
      have controlStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .listControl)
              (some true) (false :: remaining)
              retainedReverse [] stored index [] [] []
              output (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .moveEntry) (some false)
                remaining retainedReverse [] stored index
                [] [] [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_listControl_separator witness
            (some true) remaining retainedReverse []
            stored index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1 1
          (cfg witness (.inl .listToken) buffer
            (TM2FramedList.payloadFrame [] ++ remaining)
            retainedReverse [] stored index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .listControl) (some true)
            (false :: remaining)
            retainedReverse [] stored index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .moveEntry) (some false)
              remaining retainedReverse [] stored index
              [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          tokenStep controlStep
      simpa [TM2FramedList.payloadFrame] using complete
  | cons bit entry induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .listToken) buffer
              (TM2FramedList.payloadFrame
                  (bit :: entry) ++ remaining)
              retainedReverse [] stored index [] [] []
              output (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .listPayload) (some false)
                (bit ::
                  TM2FramedList.payloadFrame entry ++
                    remaining)
                retainedReverse [] stored index [] [] []
                output (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (by
            simpa [TM2FramedList.payloadFrame,
                List.append_assoc] using
              (step_listToken_payload witness buffer bit
                (TM2FramedList.payloadFrame entry ++
                  remaining)
                retainedReverse [] stored index [] [] []
                output (inner witness).initialState
                (emptyInnerStacks witness)))
      have payloadStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .listPayload) (some false)
              (bit ::
                TM2FramedList.payloadFrame entry ++
                  remaining)
              retainedReverse [] stored index [] [] []
              output (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .listToken) (some bit)
                (TM2FramedList.payloadFrame entry ++
                  remaining)
                retainedReverse [] (bit :: stored)
                index [] [] [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_listPayload witness (some false) bit
            (TM2FramedList.payloadFrame entry ++ remaining)
            retainedReverse [] stored index [] [] []
            output (inner witness).initialState
            (emptyInnerStacks witness))
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1 1
          (cfg witness (.inl .listToken) buffer
            (TM2FramedList.payloadFrame
                (bit :: entry) ++ remaining)
            retainedReverse [] stored index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .listPayload) (some false)
            (bit ::
              TM2FramedList.payloadFrame entry ++ remaining)
            retainedReverse [] stored index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .listToken) (some bit)
              (TM2FramedList.payloadFrame entry ++ remaining)
              retainedReverse [] (bit :: stored)
              index [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          tokenStep payloadStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 2
          (TM2FramedList.payloadFrame entry).length
          (cfg witness (.inl .listToken) buffer
            (TM2FramedList.payloadFrame
                (bit :: entry) ++ remaining)
            retainedReverse [] stored index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .listToken) (some bit)
            (TM2FramedList.payloadFrame entry ++ remaining)
            retainedReverse [] (bit :: stored)
            index [] [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .moveEntry) (some false)
              remaining retainedReverse []
              (entry.reverse ++ bit :: stored)
              index [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          (by simpa using firstTwo)
          (induction (some bit) (bit :: stored))
      convert complete using 1
      · simp [List.reverse_cons,
          List.append_assoc]
      · simp [TM2FramedList.payloadFrame]

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
