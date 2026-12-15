module

public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase.Parse

/-!
# Exact framed-element scans for select/erase

This module proves the three opaque element-frame kernels used by the
bounded list scan:

* retain a frame and enter canonical predecessor;
* capture a selected payload while omitting its separator; and
* copy a suffix frame after selection.

Every recursion follows the physical payload word.  None of these proofs
decodes an element or uses a represented index as a transition counter.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Exact transitions required to consume one payload and its `10`
separator. -/
def frameScanTime (payload : List Bool) : ℕ :=
  2 * payload.length + 2

/-- A retained raw frame is copied literally into reverse erased-body
storage and stops at the predecessor entry point. -/
def keepFrame_evalsInTime
    (buffer : State)
    (payload remaining index borrow selectedReverse erasedReverse
      output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .keepToken buffer
        (framedListPayload payload ++
          [true, false] ++ remaining)
        [] index borrow selectedReverse erasedReverse output)
      (some
        (cfg .decrement (some false) remaining []
          index borrow selectedReverse
          ((framedListPayload payload ++ [true, false]).reverse ++
            erasedReverse)
          output))
      (frameScanTime payload) := by
  induction payload generalizing buffer erasedReverse with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .keepToken buffer
              (true :: false :: remaining)
              [] index borrow selectedReverse erasedReverse output)
            (some
              (cfg .keepControl (some true)
                (false :: remaining)
                [] index borrow selectedReverse erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_keepToken_control buffer false remaining
            index borrow selectedReverse erasedReverse output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .keepControl (some true)
              (false :: remaining)
              [] index borrow selectedReverse erasedReverse output)
            (some
              (cfg .decrement (some false) remaining []
                index borrow selectedReverse
                (false :: true :: erasedReverse) output))
            1 :=
        evalsToInTime_one machine.step
          (step_keep_separator (some true) remaining
            index borrow selectedReverse erasedReverse output)
      simpa [frameScanTime] using
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .keepToken buffer
            (true :: false :: remaining)
            [] index borrow selectedReverse erasedReverse output)
          (cfg .keepControl (some true)
            (false :: remaining)
            [] index borrow selectedReverse erasedReverse output)
          (some
            (cfg .decrement (some false) remaining []
              index borrow selectedReverse
              (false :: true :: erasedReverse) output))
          firstStep secondStep
  | cons bit payload induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .keepToken buffer
              (framedListPayload (bit :: payload) ++
                [true, false] ++ remaining)
              [] index borrow selectedReverse erasedReverse output)
            (some
              (cfg .keepPayload (some false)
                (bit ::
                  (framedListPayload payload ++
                    [true, false] ++ remaining))
                [] index borrow selectedReverse
                (false :: erasedReverse) output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [List.append_assoc] using
              (step_keepToken_payload buffer bit
                (framedListPayload payload ++
                  [true, false] ++ remaining)
                index borrow selectedReverse erasedReverse output))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .keepPayload (some false)
              (bit ::
                (framedListPayload payload ++
                  [true, false] ++ remaining))
              [] index borrow selectedReverse
              (false :: erasedReverse) output)
            (some
              (cfg .keepToken (some bit)
                (framedListPayload payload ++
                  [true, false] ++ remaining)
                [] index borrow selectedReverse
                (bit :: false :: erasedReverse) output))
            1 :=
        evalsToInTime_one machine.step
          (step_keepPayload (some false) bit
            (framedListPayload payload ++
              [true, false] ++ remaining)
            index borrow selectedReverse
            (false :: erasedReverse) output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .keepToken buffer
            (framedListPayload (bit :: payload) ++
              [true, false] ++ remaining)
            [] index borrow selectedReverse erasedReverse output)
          (cfg .keepPayload (some false)
            (bit ::
              (framedListPayload payload ++
                [true, false] ++ remaining))
            [] index borrow selectedReverse
            (false :: erasedReverse) output)
          (some
            (cfg .keepToken (some bit)
              (framedListPayload payload ++
                [true, false] ++ remaining)
              [] index borrow selectedReverse
              (bit :: false :: erasedReverse) output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (frameScanTime payload)
          (cfg .keepToken buffer
            (framedListPayload (bit :: payload) ++
              [true, false] ++ remaining)
            [] index borrow selectedReverse erasedReverse output)
          (cfg .keepToken (some bit)
            (framedListPayload payload ++
              [true, false] ++ remaining)
            [] index borrow selectedReverse
            (bit :: false :: erasedReverse) output)
          (some
            (cfg .decrement (some false) remaining []
              index borrow selectedReverse
              ((framedListPayload payload ++
                    [true, false]).reverse ++
                bit :: false :: erasedReverse)
              output))
          (by simpa using firstTwo)
          (induction (some bit)
            (bit :: false :: erasedReverse))
      convert complete using 1
      · simp [List.reverse_cons, List.append_assoc]
      · simp [frameScanTime]
        omega

/-- A selected raw payload is captured in reverse order; its `10`
separator is consumed but not copied into the erased list. -/
def takeFrame_evalsInTime
    (buffer : State)
    (payload remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .takeToken buffer
        (framedListPayload payload ++
          [true, false] ++ remaining)
        [] [] borrow selectedReverse erasedReverse output)
      (some
        (cfg .copyToken (some false) remaining [] []
          borrow (payload.reverse ++ selectedReverse)
          erasedReverse output))
      (frameScanTime payload) := by
  induction payload generalizing buffer selectedReverse with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .takeToken buffer
              (true :: false :: remaining)
              [] [] borrow selectedReverse erasedReverse output)
            (some
              (cfg .takeControl (some true)
                (false :: remaining)
                [] [] borrow selectedReverse erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_takeToken_control buffer false remaining
            borrow selectedReverse erasedReverse output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .takeControl (some true)
              (false :: remaining)
              [] [] borrow selectedReverse erasedReverse output)
            (some
              (cfg .copyToken (some false) remaining [] []
                borrow selectedReverse erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_take_separator (some true) remaining
            borrow selectedReverse erasedReverse output)
      simpa [frameScanTime] using
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .takeToken buffer
            (true :: false :: remaining)
            [] [] borrow selectedReverse erasedReverse output)
          (cfg .takeControl (some true)
            (false :: remaining)
            [] [] borrow selectedReverse erasedReverse output)
          (some
            (cfg .copyToken (some false) remaining [] []
              borrow selectedReverse erasedReverse output))
          firstStep secondStep
  | cons bit payload induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .takeToken buffer
              (framedListPayload (bit :: payload) ++
                [true, false] ++ remaining)
              [] [] borrow selectedReverse erasedReverse output)
            (some
              (cfg .takePayload (some false)
                (bit ::
                  (framedListPayload payload ++
                    [true, false] ++ remaining))
                [] [] borrow selectedReverse erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [List.append_assoc] using
              (step_takeToken_payload buffer bit
                (framedListPayload payload ++
                  [true, false] ++ remaining)
                borrow selectedReverse erasedReverse output))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .takePayload (some false)
              (bit ::
                (framedListPayload payload ++
                  [true, false] ++ remaining))
              [] [] borrow selectedReverse erasedReverse output)
            (some
              (cfg .takeToken (some bit)
                (framedListPayload payload ++
                  [true, false] ++ remaining)
                [] [] borrow (bit :: selectedReverse)
                erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_takePayload (some false) bit
            (framedListPayload payload ++
              [true, false] ++ remaining)
            borrow selectedReverse erasedReverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .takeToken buffer
            (framedListPayload (bit :: payload) ++
              [true, false] ++ remaining)
            [] [] borrow selectedReverse erasedReverse output)
          (cfg .takePayload (some false)
            (bit ::
              (framedListPayload payload ++
                [true, false] ++ remaining))
            [] [] borrow selectedReverse erasedReverse output)
          (some
            (cfg .takeToken (some bit)
              (framedListPayload payload ++
                [true, false] ++ remaining)
              [] [] borrow (bit :: selectedReverse)
              erasedReverse output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (frameScanTime payload)
          (cfg .takeToken buffer
            (framedListPayload (bit :: payload) ++
              [true, false] ++ remaining)
            [] [] borrow selectedReverse erasedReverse output)
          (cfg .takeToken (some bit)
            (framedListPayload payload ++
              [true, false] ++ remaining)
            [] [] borrow (bit :: selectedReverse)
            erasedReverse output)
          (some
            (cfg .copyToken (some false) remaining [] []
              borrow
              (payload.reverse ++ bit :: selectedReverse)
              erasedReverse output))
          (by simpa using firstTwo)
          (induction (some bit)
            (bit :: selectedReverse))
      convert complete using 1
      · simp [List.reverse_cons, List.append_assoc]
      · simp [frameScanTime]
        omega

/-- A suffix raw frame is copied literally into reverse erased-body
storage and scanning resumes at the next physical token. -/
def copyFrame_evalsInTime
    (buffer : State)
    (payload remaining borrow selectedReverse erasedReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .copyToken buffer
        (framedListPayload payload ++
          [true, false] ++ remaining)
        [] [] borrow selectedReverse erasedReverse output)
      (some
        (cfg .copyToken (some false) remaining [] []
          borrow selectedReverse
          ((framedListPayload payload ++ [true, false]).reverse ++
            erasedReverse)
          output))
      (frameScanTime payload) := by
  induction payload generalizing buffer erasedReverse with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .copyToken buffer
              (true :: false :: remaining)
              [] [] borrow selectedReverse erasedReverse output)
            (some
              (cfg .copyControl (some true)
                (false :: remaining)
                [] [] borrow selectedReverse erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_copyToken_control buffer false remaining
            borrow selectedReverse erasedReverse output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .copyControl (some true)
              (false :: remaining)
              [] [] borrow selectedReverse erasedReverse output)
            (some
              (cfg .copyToken (some false) remaining [] []
                borrow selectedReverse
                (false :: true :: erasedReverse) output))
            1 :=
        evalsToInTime_one machine.step
          (step_copy_separator (some true) remaining
            borrow selectedReverse erasedReverse output)
      simpa [frameScanTime] using
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .copyToken buffer
            (true :: false :: remaining)
            [] [] borrow selectedReverse erasedReverse output)
          (cfg .copyControl (some true)
            (false :: remaining)
            [] [] borrow selectedReverse erasedReverse output)
          (some
            (cfg .copyToken (some false) remaining [] []
              borrow selectedReverse
              (false :: true :: erasedReverse) output))
          firstStep secondStep
  | cons bit payload induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .copyToken buffer
              (framedListPayload (bit :: payload) ++
                [true, false] ++ remaining)
              [] [] borrow selectedReverse erasedReverse output)
            (some
              (cfg .copyPayload (some false)
                (bit ::
                  (framedListPayload payload ++
                    [true, false] ++ remaining))
                [] [] borrow selectedReverse
                (false :: erasedReverse) output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [List.append_assoc] using
              (step_copyToken_payload buffer bit
                (framedListPayload payload ++
                  [true, false] ++ remaining)
                borrow selectedReverse erasedReverse output))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .copyPayload (some false)
              (bit ::
                (framedListPayload payload ++
                  [true, false] ++ remaining))
              [] [] borrow selectedReverse
              (false :: erasedReverse) output)
            (some
              (cfg .copyToken (some bit)
                (framedListPayload payload ++
                  [true, false] ++ remaining)
                [] [] borrow selectedReverse
                (bit :: false :: erasedReverse) output))
            1 :=
        evalsToInTime_one machine.step
          (step_copyPayload (some false) bit
            (framedListPayload payload ++
              [true, false] ++ remaining)
            borrow selectedReverse
            (false :: erasedReverse) output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .copyToken buffer
            (framedListPayload (bit :: payload) ++
              [true, false] ++ remaining)
            [] [] borrow selectedReverse erasedReverse output)
          (cfg .copyPayload (some false)
            (bit ::
              (framedListPayload payload ++
                [true, false] ++ remaining))
            [] [] borrow selectedReverse
            (false :: erasedReverse) output)
          (some
            (cfg .copyToken (some bit)
              (framedListPayload payload ++
                [true, false] ++ remaining)
              [] [] borrow selectedReverse
              (bit :: false :: erasedReverse) output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (frameScanTime payload)
          (cfg .copyToken buffer
            (framedListPayload (bit :: payload) ++
              [true, false] ++ remaining)
            [] [] borrow selectedReverse erasedReverse output)
          (cfg .copyToken (some bit)
            (framedListPayload payload ++
              [true, false] ++ remaining)
            [] [] borrow selectedReverse
            (bit :: false :: erasedReverse) output)
          (some
            (cfg .copyToken (some false) remaining [] []
              borrow selectedReverse
              ((framedListPayload payload ++
                    [true, false]).reverse ++
                bit :: false :: erasedReverse)
              output))
          (by simpa using firstTwo)
          (induction (some bit)
            (bit :: false :: erasedReverse))
      convert complete using 1
      · simp [List.reverse_cons, List.append_assoc]
      · simp [frameScanTime]
        omega

/-- Retaining one semantic element frame and decrementing a positive
canonical index returns to list dispatch with its canonical predecessor. -/
def keepElement_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (buffer : State)
    (value : α)
    (remaining : List Bool)
    (index : ℕ)
    (selectedReverse erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .keepToken buffer
        (framedListElement encoding value ++ remaining)
        [] (natBitEncoding.encode (index + 1)) []
        selectedReverse erasedReverse output)
      (some
        (cfg .listStart none remaining []
          (natBitEncoding.encode index) []
          selectedReverse
          ((framedListElement encoding value).reverse ++
            erasedReverse)
          output))
      (frameScanTime (encoding.encode value) +
        decrementTime (natBitEncoding.encode (index + 1))) := by
  have frameRun :=
    keepFrame_evalsInTime buffer
      (encoding.encode value) remaining
      (natBitEncoding.encode (index + 1)) []
      selectedReverse erasedReverse output
  have decrementRun :=
    decrementNat_evalsInTime (some false) remaining index
      selectedReverse
      ((framedListElement encoding value).reverse ++
        erasedReverse)
      output
  simpa [Nat.add_comm] using
    StateTransition.EvalsToInTime.trans
      machine.step
      (frameScanTime (encoding.encode value))
      (decrementTime
        (natBitEncoding.encode (index + 1)))
      (cfg .keepToken buffer
        (framedListElement encoding value ++ remaining)
        [] (natBitEncoding.encode (index + 1)) []
        selectedReverse erasedReverse output)
      (cfg .decrement (some false) remaining []
        (natBitEncoding.encode (index + 1)) []
        selectedReverse
        ((framedListElement encoding value).reverse ++
          erasedReverse)
        output)
      (some
        (cfg .listStart none remaining []
          (natBitEncoding.encode index) []
          selectedReverse
          ((framedListElement encoding value).reverse ++
            erasedReverse)
          output))
      (by
        simpa [framedListElement] using frameRun)
      decrementRun

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
