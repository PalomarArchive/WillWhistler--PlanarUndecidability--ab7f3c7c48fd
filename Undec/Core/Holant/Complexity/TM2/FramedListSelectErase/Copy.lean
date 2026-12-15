module

public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase.Frame

/-!
# Exact suffix copy for framed-list select/erase

After a selected frame has been omitted, the rest of the self-delimiting
list is copied literally.  The recursion here follows the remaining
semantic list only as a proof index; its exact transition count is the
physical length of that list's encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- The final `11` token enters present-selection output in exactly two
transitions. -/
def copyFinish_evalsInTime
    (buffer : State)
    (borrow selectedReverse erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .copyToken buffer [true, true] [] []
        borrow selectedReverse erasedReverse output)
      (some
        (cfg .beginSome (some true) [] [] []
          borrow selectedReverse erasedReverse output))
      2 := by
  have firstStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .copyToken buffer [true, true] [] []
          borrow selectedReverse erasedReverse output)
        (some
          (cfg .copyControl (some true) [true] [] []
            borrow selectedReverse erasedReverse output))
        1 :=
    evalsToInTime_one machine.step
      (step_copyToken_control buffer true []
        borrow selectedReverse erasedReverse output)
  have secondStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .copyControl (some true) [true] [] []
          borrow selectedReverse erasedReverse output)
        (some
          (cfg .beginSome (some true) [] [] []
            borrow selectedReverse erasedReverse output))
        1 :=
    evalsToInTime_one machine.step
      (step_copy_finish (some true)
        borrow selectedReverse erasedReverse output)
  simpa using
    StateTransition.EvalsToInTime.trans
      machine.step 1 1
      (cfg .copyToken buffer [true, true] [] []
        borrow selectedReverse erasedReverse output)
      (cfg .copyControl (some true) [true] [] []
        borrow selectedReverse erasedReverse output)
      (some
        (cfg .beginSome (some true) [] [] []
          borrow selectedReverse erasedReverse output))
      firstStep secondStep

/-- Copy a complete canonical suffix.  Its final token is consumed rather
than stored because output emission supplies the unique final `11`. -/
def copyList_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α)
    (buffer : State)
    (borrow selectedReverse erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .copyToken buffer
        ((listBitEncoding encoding).encode values)
        [] [] borrow selectedReverse erasedReverse output)
      (some
        (cfg .beginSome (some true) [] [] []
          borrow selectedReverse
          ((framedListBody encoding values).reverse ++
            erasedReverse)
          output))
      ((listBitEncoding encoding).size values) := by
  induction values generalizing buffer erasedReverse with
  | nil =>
      simpa [BitEncoding.size,
        listBitEncoding_encode_nil] using
        (copyFinish_evalsInTime buffer
          borrow selectedReverse erasedReverse output)
  | cons value values induction =>
      have frameRun :=
        copyFrame_evalsInTime buffer
          (encoding.encode value)
          ((listBitEncoding encoding).encode values)
          borrow selectedReverse erasedReverse output
      have tailRun :=
        induction (some false)
          ((framedListElement encoding value).reverse ++
            erasedReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step
          (frameScanTime (encoding.encode value))
          ((listBitEncoding encoding).size values)
          (cfg .copyToken buffer
            ((listBitEncoding encoding).encode
              (value :: values))
            [] [] borrow selectedReverse erasedReverse output)
          (cfg .copyToken (some false)
            ((listBitEncoding encoding).encode values)
            [] [] borrow selectedReverse
            ((framedListElement encoding value).reverse ++
              erasedReverse)
            output)
          (some
            (cfg .beginSome (some true) [] [] []
              borrow selectedReverse
              ((framedListBody encoding values).reverse ++
                ((framedListElement encoding value).reverse ++
                  erasedReverse))
              output))
          (by
            simpa only [listBitEncoding_encode_cons,
              framedListElement] using frameRun)
          tailRun
      convert complete using 1
      · simp [List.reverse_append,
          List.append_assoc]
      · simp [BitEncoding.size,
          listBitEncoding_encode_cons,
          frameScanTime, framedListElement]
        omega

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
