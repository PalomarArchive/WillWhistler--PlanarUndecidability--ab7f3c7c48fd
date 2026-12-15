module

public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase.Copy

/-!
# Exact bounded scan for framed-list select/erase

The central recursion is indexed by physical list frames.  A positive
canonical index causes one frame to be retained and one predecessor call;
zero causes the current frame to be selected and the remaining suffix to
be copied.  Reaching the physical `11` terminator takes the absent branch.

The two principal theorems expose the shoreline explicitly:

* `inRange_evalsInTime` ends at `beginSome`; and
* `outOfRange_evalsInTime` ends at `beginNone`.

Both retain exact literal reverse-storage invariants for later output
emission.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Exact scan-phase runtime, excluding the initial product parse and final
output emission. -/
def scanTime {α : Type*}
    (encoding : BitEncoding α) : ℕ → List α → ℕ
  | _, [] => 3
  | 0, value :: values =>
      1 + frameScanTime (encoding.encode value) +
        (listBitEncoding encoding).size values
  | index + 1, value :: values =>
      1 + frameScanTime (encoding.encode value) +
        decrementTime (natBitEncoding.encode (index + 1)) +
          scanTime encoding index values

/-- A positive canonical index enters the retain-frame branch in one
transition. -/
def positiveDispatch_evalsInTime
    (buffer : State)
    (input : List Bool)
    (index : ℕ)
    (selectedReverse erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .listStart buffer input []
        (natBitEncoding.encode (index + 1)) []
        selectedReverse erasedReverse output)
      (some
        (cfg .keepToken
          ((natBitEncoding.encode (index + 1)).head?)
          input [] (natBitEncoding.encode (index + 1)) []
          selectedReverse erasedReverse output))
      1 := by
  have nonempty :
      natBitEncoding.encode (index + 1) ≠ [] :=
    (natBitEncoding_encode_eq_nil_iff
      (index + 1)).not.mpr (by omega)
  cases hword :
      natBitEncoding.encode (index + 1) with
  | nil =>
      exact False.elim (nonempty hword)
  | cons head tail =>
      simpa [hword] using
        (evalsToInTime_one machine.step
          (step_listStart_positive buffer head input tail []
            selectedReverse erasedReverse output))

/-- A zero canonical index enters selection and seeds the reversed `some`
tag in one transition. -/
def zeroDispatch_evalsInTime
    (buffer : State)
    (input erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .listStart buffer input [] [] []
        [] erasedReverse output)
      (some
        (cfg .takeToken none input [] [] []
          [true] erasedReverse output))
      1 := by
  simpa using
    (evalsToInTime_one machine.step
      (step_listStart_zero buffer input [] []
        erasedReverse output))

/-- Selection attempted at the final `11` removes its provisional `some`
tag and enters absent output. -/
def takeFinish_evalsInTime
    (buffer : State)
    (erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .takeToken buffer [true, true] [] [] []
        [true] erasedReverse output)
      (some
        (cfg .beginNone (some true) [] [] [] []
          [] erasedReverse output))
      2 := by
  have firstStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .takeToken buffer [true, true] [] [] []
          [true] erasedReverse output)
        (some
          (cfg .takeControl (some true) [true] [] [] []
            [true] erasedReverse output))
        1 :=
    evalsToInTime_one machine.step
      (step_takeToken_control buffer true [] []
        [true] erasedReverse output)
  have secondStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .takeControl (some true) [true] [] [] []
          [true] erasedReverse output)
        (some
          (cfg .beginNone (some true) [] [] [] []
            [] erasedReverse output))
        1 :=
    evalsToInTime_one machine.step
      (step_take_finish (some true) []
        erasedReverse output)
  simpa using
    StateTransition.EvalsToInTime.trans
      machine.step 1 1
      (cfg .takeToken buffer [true, true] [] [] []
        [true] erasedReverse output)
      (cfg .takeControl (some true) [true] [] [] []
        [true] erasedReverse output)
      (some
        (cfg .beginNone (some true) [] [] [] []
          [] erasedReverse output))
      firstStep secondStep

/-- A positive retain scan at the final `11` enters absent output while
leaving the residual canonical index for the cleanup phase. -/
def keepFinish_evalsInTime
    (buffer : State)
    (index erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .keepToken buffer [true, true] []
        index [] [] erasedReverse output)
      (some
        (cfg .beginNone (some true) [] []
          index [] [] erasedReverse output))
      2 := by
  have firstStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .keepToken buffer [true, true] []
          index [] [] erasedReverse output)
        (some
          (cfg .keepControl (some true) [true] []
            index [] [] erasedReverse output))
        1 :=
    evalsToInTime_one machine.step
      (step_keepToken_control buffer true []
        index [] [] erasedReverse output)
  have secondStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .keepControl (some true) [true] []
          index [] [] erasedReverse output)
        (some
          (cfg .beginNone (some true) [] []
            index [] [] erasedReverse output))
        1 :=
    evalsToInTime_one machine.step
      (step_keep_finish (some true)
        index [] [] erasedReverse output)
  simpa using
    StateTransition.EvalsToInTime.trans
      machine.step 1 1
      (cfg .keepToken buffer [true, true] []
        index [] [] erasedReverse output)
      (cfg .keepControl (some true) [true] []
        index [] [] erasedReverse output)
      (some
        (cfg .beginNone (some true) [] []
          index [] [] erasedReverse output))
      firstStep secondStep

/-- An in-range bounded scan selects exactly the requested element and
stores exactly the erased framed body in reverse order. -/
def inRange_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α)
    (index : ℕ)
    (hindex : index < values.length)
    (buffer : State)
    (erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .listStart buffer
        ((listBitEncoding encoding).encode values)
        [] (natBitEncoding.encode index) [] []
        erasedReverse output)
      (some
        (cfg .beginSome (some true) [] [] [] []
          ((optionBitEncoding encoding).encode values[index]?).reverse
          ((framedListBody encoding
              (values.eraseIdx index)).reverse ++
            erasedReverse)
          output))
      (scanTime encoding index values) := by
  induction values generalizing index buffer erasedReverse with
  | nil =>
      simp at hindex
  | cons value values induction =>
      cases index with
      | zero =>
          rw [show natBitEncoding.encode 0 = [] from rfl]
          have dispatch :=
            zeroDispatch_evalsInTime buffer
              ((listBitEncoding encoding).encode
                (value :: values))
              erasedReverse output
          have takeRun :=
            takeFrame_evalsInTime none
              (encoding.encode value)
              ((listBitEncoding encoding).encode values)
              [] [true] erasedReverse output
          have copyRun :=
            copyList_evalsInTime encoding values
              (some false) []
              ((encoding.encode value).reverse ++ [true])
              erasedReverse output
          have firstTwo :=
            StateTransition.EvalsToInTime.trans
              machine.step 1
              (frameScanTime (encoding.encode value))
              (cfg .listStart buffer
                ((listBitEncoding encoding).encode
                  (value :: values))
                [] [] [] [] erasedReverse output)
              (cfg .takeToken none
                ((listBitEncoding encoding).encode
                  (value :: values))
                [] [] [] [true] erasedReverse output)
              (some
                (cfg .copyToken (some false)
                  ((listBitEncoding encoding).encode values)
                  [] [] []
                  ((encoding.encode value).reverse ++ [true])
                  erasedReverse output))
              dispatch
              (by
                simpa only [listBitEncoding_encode_cons,
                  framedListElement] using takeRun)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step
              (1 + frameScanTime (encoding.encode value))
              ((listBitEncoding encoding).size values)
              (cfg .listStart buffer
                ((listBitEncoding encoding).encode
                  (value :: values))
                [] [] [] [] erasedReverse output)
              (cfg .copyToken (some false)
                ((listBitEncoding encoding).encode values)
                [] [] []
                ((encoding.encode value).reverse ++ [true])
                erasedReverse output)
              (some
                (cfg .beginSome (some true) [] [] [] []
                  ((encoding.encode value).reverse ++ [true])
                  ((framedListBody encoding values).reverse ++
                    erasedReverse)
                  output))
              (by
                simpa [Nat.add_comm] using firstTwo)
              copyRun
          have timeEq :
              (listBitEncoding encoding).size values +
                    (1 +
                      frameScanTime (encoding.encode value)) =
                  scanTime encoding 0 (value :: values) := by
            simp [scanTime]
            omega
          rw [← timeEq]
          simpa [optionBitEncoding,
            List.append_assoc] using complete
      | succ index =>
          have htail : index < values.length := by
            simpa using hindex
          have dispatch :=
            positiveDispatch_evalsInTime buffer
              ((listBitEncoding encoding).encode
                (value :: values))
              index [] erasedReverse output
          have keepRun :=
            keepElement_evalsInTime encoding
              ((natBitEncoding.encode (index + 1)).head?)
              value
              ((listBitEncoding encoding).encode values)
              index [] erasedReverse output
          have firstTwo :=
            StateTransition.EvalsToInTime.trans
              machine.step 1
              (frameScanTime (encoding.encode value) +
                decrementTime
                  (natBitEncoding.encode (index + 1)))
              (cfg .listStart buffer
                ((listBitEncoding encoding).encode
                  (value :: values))
                [] (natBitEncoding.encode (index + 1))
                [] [] erasedReverse output)
              (cfg .keepToken
                ((natBitEncoding.encode (index + 1)).head?)
                ((listBitEncoding encoding).encode
                  (value :: values))
                [] (natBitEncoding.encode (index + 1))
                [] [] erasedReverse output)
              (some
                (cfg .listStart none
                  ((listBitEncoding encoding).encode values)
                  [] (natBitEncoding.encode index) [] []
                  ((framedListElement
                      encoding value).reverse ++
                    erasedReverse)
                  output))
              dispatch
              (by
                simpa only [listBitEncoding_encode_cons] using
                  keepRun)
          have tailRun :=
            induction index htail none
              ((framedListElement encoding value).reverse ++
                erasedReverse)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step
              (1 + frameScanTime (encoding.encode value) +
                decrementTime
                  (natBitEncoding.encode (index + 1)))
              (scanTime encoding index values)
              (cfg .listStart buffer
                ((listBitEncoding encoding).encode
                  (value :: values))
                [] (natBitEncoding.encode (index + 1))
                [] [] erasedReverse output)
              (cfg .listStart none
                ((listBitEncoding encoding).encode values)
                [] (natBitEncoding.encode index) [] []
                ((framedListElement encoding value).reverse ++
                  erasedReverse)
                output)
              (some
                (cfg .beginSome (some true) [] [] [] []
                  ((optionBitEncoding encoding).encode
                    values[index]?).reverse
                  ((framedListBody encoding
                        (values.eraseIdx index)).reverse ++
                    ((framedListElement
                        encoding value).reverse ++
                      erasedReverse))
                  output))
              (by
                simpa [Nat.add_comm, Nat.add_left_comm,
                  Nat.add_assoc] using firstTwo)
              tailRun
          convert complete using 1
          · simp [List.reverse_append,
              List.append_assoc]
          · simp [scanTime]
            omega

/-- An out-of-range bounded scan reaches the physical terminator, retains
the whole framed body, and exposes only the residual binary index to the
subsequent cleanup phase. -/
def outOfRange_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α)
    (index : ℕ)
    (hindex : values.length ≤ index)
    (buffer : State)
    (erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .listStart buffer
        ((listBitEncoding encoding).encode values)
        [] (natBitEncoding.encode index) [] []
        erasedReverse output)
      (some
        (cfg .beginNone (some true) [] []
          (natBitEncoding.encode (index - values.length))
          [] []
          ((framedListBody encoding values).reverse ++
            erasedReverse)
          output))
      (scanTime encoding index values) := by
  induction values generalizing index buffer erasedReverse with
  | nil =>
      cases index with
      | zero =>
          rw [show natBitEncoding.encode 0 = [] from rfl]
          have dispatch :=
            zeroDispatch_evalsInTime buffer
              ((listBitEncoding encoding).encode [])
              erasedReverse output
          have finish :=
            takeFinish_evalsInTime none erasedReverse output
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 2
              (cfg .listStart buffer
                ((listBitEncoding encoding).encode [])
                [] [] [] [] erasedReverse output)
              (cfg .takeToken none [true, true] [] [] []
                [true] erasedReverse output)
              (some
                (cfg .beginNone (some true) [] [] [] []
                  [] erasedReverse output))
              (by
                simpa [listBitEncoding_encode_nil] using
                  dispatch)
              finish
          simp only [List.length_nil, Nat.sub_zero,
            framedListBody_nil, List.reverse_nil,
            List.nil_append, scanTime]
          rw [show natBitEncoding.encode 0 = [] from rfl]
          exact complete
      | succ index =>
          have dispatch :=
            positiveDispatch_evalsInTime buffer
              ((listBitEncoding encoding).encode [])
              index [] erasedReverse output
          have finish :=
            keepFinish_evalsInTime
              ((natBitEncoding.encode (index + 1)).head?)
              (natBitEncoding.encode (index + 1))
              erasedReverse output
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 2
              (cfg .listStart buffer
                ((listBitEncoding encoding).encode [])
                [] (natBitEncoding.encode (index + 1))
                [] [] erasedReverse output)
              (cfg .keepToken
                ((natBitEncoding.encode (index + 1)).head?)
                [true, true] []
                (natBitEncoding.encode (index + 1))
                [] [] erasedReverse output)
              (some
                (cfg .beginNone (some true) [] []
                  (natBitEncoding.encode (index + 1))
                  [] [] erasedReverse output))
              (by
                simpa [listBitEncoding_encode_nil] using
                  dispatch)
              finish
          simpa [scanTime] using complete
  | cons value values induction =>
      cases index with
      | zero =>
          simp at hindex
      | succ index =>
          have htail : values.length ≤ index := by
            simpa using hindex
          have dispatch :=
            positiveDispatch_evalsInTime buffer
              ((listBitEncoding encoding).encode
                (value :: values))
              index [] erasedReverse output
          have keepRun :=
            keepElement_evalsInTime encoding
              ((natBitEncoding.encode (index + 1)).head?)
              value
              ((listBitEncoding encoding).encode values)
              index [] erasedReverse output
          have firstTwo :=
            StateTransition.EvalsToInTime.trans
              machine.step 1
              (frameScanTime (encoding.encode value) +
                decrementTime
                  (natBitEncoding.encode (index + 1)))
              (cfg .listStart buffer
                ((listBitEncoding encoding).encode
                  (value :: values))
                [] (natBitEncoding.encode (index + 1))
                [] [] erasedReverse output)
              (cfg .keepToken
                ((natBitEncoding.encode (index + 1)).head?)
                ((listBitEncoding encoding).encode
                  (value :: values))
                [] (natBitEncoding.encode (index + 1))
                [] [] erasedReverse output)
              (some
                (cfg .listStart none
                  ((listBitEncoding encoding).encode values)
                  [] (natBitEncoding.encode index) [] []
                  ((framedListElement
                      encoding value).reverse ++
                    erasedReverse)
                  output))
              dispatch
              (by
                simpa only [listBitEncoding_encode_cons] using
                  keepRun)
          have tailRun :=
            induction index htail none
              ((framedListElement encoding value).reverse ++
                erasedReverse)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step
              (1 + frameScanTime (encoding.encode value) +
                decrementTime
                  (natBitEncoding.encode (index + 1)))
              (scanTime encoding index values)
              (cfg .listStart buffer
                ((listBitEncoding encoding).encode
                  (value :: values))
                [] (natBitEncoding.encode (index + 1))
                [] [] erasedReverse output)
              (cfg .listStart none
                ((listBitEncoding encoding).encode values)
                [] (natBitEncoding.encode index) [] []
                ((framedListElement encoding value).reverse ++
                  erasedReverse)
                output)
              (some
                (cfg .beginNone (some true) [] []
                  (natBitEncoding.encode
                    (index - values.length))
                  [] []
                  ((framedListBody encoding values).reverse ++
                    ((framedListElement
                        encoding value).reverse ++
                      erasedReverse))
                  output))
              (by
                simpa [Nat.add_comm, Nat.add_left_comm,
                  Nat.add_assoc] using firstTwo)
              tailRun
          have residualEq :
              (index + 1) - (value :: values).length =
                index - values.length := by
            simp only [List.length_cons]
            omega
          rw [residualEq]
          have timeEq :
              scanTime encoding index values +
                    (1 +
                      frameScanTime (encoding.encode value) +
                        decrementTime
                          (natBitEncoding.encode (index + 1))) =
                  scanTime encoding (index + 1)
                    (value :: values) := by
            simp [scanTime]
            omega
          rw [← timeEq]
          simpa only [framedListBody_cons,
            List.reverse_append, List.append_assoc] using
              complete

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
