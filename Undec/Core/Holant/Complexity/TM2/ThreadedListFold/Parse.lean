module

public import Undec.Core.Holant.Complexity.TM2.FramedList
public import Undec.Core.Holant.Complexity.TM2.ThreadedListFold.Local

/-!
# Parsing phases of the threaded framed-list fold

The product's first component is scanned once into reverse state storage.
Each list element is then scanned into a separate reverse stack.  Both runs
are exact and independent of the supplied client program.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ThreadedListFold

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {State Entry : Type}
variable {stateEncoding : BitEncoding State}
variable {entryEncoding : BitEncoding Entry}
variable {step : State × Entry → State}

variable (witness :
  StepWitness stateEncoding entryEncoding step)

/-- A product first frame is a doubled payload followed by its delimiter. -/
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

/-- Parse the initial state word exactly once. -/
def scanFirst_evalsInTime
    (buffer : OuterState)
    (first remaining stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .firstToken) buffer
        (productFirstFrame first ++ remaining)
        stored [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken) (some true)
          remaining (first.reverse ++ stored)
          [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (2 * first.length + 1) := by
  induction first generalizing buffer stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one (machine witness).step
          (step_firstToken_delimiter witness buffer
            remaining stored [] output
            (inner witness).initialState
            (emptyInnerStacks witness)))
  | cons bit first induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .firstToken) buffer
              (productFirstFrame (bit :: first) ++
                remaining)
              stored [] output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .firstPayload)
                (some false)
                (bit :: productFirstFrame first ++
                  remaining)
                stored [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (by
            simpa [productFirstFrame,
                List.append_assoc] using
              (step_firstToken_payload witness buffer bit
                (productFirstFrame first ++ remaining)
                stored [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
      have payloadStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .firstPayload)
              (some false)
              (bit :: productFirstFrame first ++
                remaining)
              stored [] output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .firstToken) (some bit)
                (productFirstFrame first ++ remaining)
                (bit :: stored) [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_firstPayload witness (some false) bit
            (productFirstFrame first ++ remaining)
            stored [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1 1
          (cfg witness (.inl .firstToken) buffer
            (productFirstFrame (bit :: first) ++
              remaining)
            stored [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .firstPayload)
            (some false)
            (bit :: productFirstFrame first ++ remaining)
            stored [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .firstToken) (some bit)
              (productFirstFrame first ++ remaining)
              (bit :: stored) [] output
              (inner witness).initialState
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
            stored [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .firstToken) (some bit)
            (productFirstFrame first ++ remaining)
            (bit :: stored) [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .listToken) (some true)
              remaining
              (first.reverse ++ bit :: stored)
              [] output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          (by simpa using firstTwo)
          tailRun
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc, Nat.mul_add]

/-- Scan one complete framed entry payload into reverse order. -/
def scanEntry_evalsInTime
    (buffer : OuterState)
    (entry remaining stateReverse stored output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame entry ++ remaining)
        stateReverse stored output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .moveEntry) (some false)
          remaining stateReverse
          (entry.reverse ++ stored) output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (TM2FramedList.payloadFrame entry).length := by
  induction entry generalizing buffer stored with
  | nil =>
      have tokenStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .listToken) buffer
              (TM2FramedList.payloadFrame [] ++
                remaining)
              stateReverse stored output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .listControl) (some true)
                (false :: remaining)
                stateReverse stored output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (by
            simpa [TM2FramedList.payloadFrame] using
              (step_listToken_control witness buffer
                false remaining stateReverse stored
                output (inner witness).initialState
                (emptyInnerStacks witness)))
      have controlStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .listControl)
              (some true) (false :: remaining)
              stateReverse stored output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .moveEntry) (some false)
                remaining stateReverse stored output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_listControl_separator witness
            (some true) remaining stateReverse
            stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1 1
          (cfg witness (.inl .listToken) buffer
            (TM2FramedList.payloadFrame [] ++ remaining)
            stateReverse stored output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .listControl) (some true)
            (false :: remaining)
            stateReverse stored output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .moveEntry) (some false)
              remaining stateReverse stored output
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
              stateReverse stored output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .listPayload) (some false)
                (bit ::
                  TM2FramedList.payloadFrame entry ++
                    remaining)
                stateReverse stored output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (by
            simpa [TM2FramedList.payloadFrame,
                List.append_assoc] using
              (step_listToken_payload witness buffer bit
                (TM2FramedList.payloadFrame entry ++
                  remaining)
                stateReverse stored output
                (inner witness).initialState
                (emptyInnerStacks witness)))
      have payloadStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .listPayload) (some false)
              (bit ::
                TM2FramedList.payloadFrame entry ++
                  remaining)
              stateReverse stored output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .listToken) (some bit)
                (TM2FramedList.payloadFrame entry ++
                  remaining)
                stateReverse (bit :: stored) output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_listPayload witness (some false) bit
            (TM2FramedList.payloadFrame entry ++ remaining)
            stateReverse stored output
            (inner witness).initialState
            (emptyInnerStacks witness))
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1 1
          (cfg witness (.inl .listToken) buffer
            (TM2FramedList.payloadFrame
                (bit :: entry) ++ remaining)
            stateReverse stored output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .listPayload) (some false)
            (bit ::
              TM2FramedList.payloadFrame entry ++ remaining)
            stateReverse stored output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .listToken) (some bit)
              (TM2FramedList.payloadFrame entry ++ remaining)
              stateReverse (bit :: stored) output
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
            stateReverse stored output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .listToken) (some bit)
            (TM2FramedList.payloadFrame entry ++ remaining)
            stateReverse (bit :: stored) output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .moveEntry) (some false)
              remaining stateReverse
              (entry.reverse ++ bit :: stored) output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          (by simpa using firstTwo)
          (induction (some bit) (bit :: stored))
      convert complete using 1
      · simp [List.reverse_cons,
          List.append_assoc]
      · simp [TM2FramedList.payloadFrame]

end

end Undec.Core.Holant.Complexity.TM2ThreadedListFold
