module

public import Undec.Core.Holant.Complexity.TM2.FramedListAppend.Local

/-!
# Exact run of framed-list append

The proof follows the four physical phases of the machine: parse the product
frame, drop the first list terminator, scan the second list, and emit the
complete result.  No asymptotic inequality occurs here.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListAppend

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Parsing the first component of a product reverses its decoded bits onto
the private accumulator and stops immediately after the product delimiter. -/
def parseFirst_evalsInTime
    (buffer : State)
    (firstBits secondBits outputReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .firstToken buffer
        (productFirstFrame firstBits ++ secondBits)
        outputReverse output)
      (some
        (cfg .dropFinishOne (some true)
          secondBits
          (firstBits.reverse ++ outputReverse)
          output))
      (2 * firstBits.length + 1) := by
  induction firstBits generalizing buffer outputReverse with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_firstToken_delimiter
            buffer secondBits outputReverse output))
  | cons bit firstBits induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .firstToken buffer
              (productFirstFrame
                  (bit :: firstBits) ++
                secondBits)
              outputReverse output)
            (some
              (cfg .firstPayload (some false)
                (bit ::
                  (productFirstFrame firstBits ++
                    secondBits))
                outputReverse output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [productFirstFrame,
              List.append_assoc] using
                (step_firstToken_payload
                  buffer bit
                  (productFirstFrame firstBits ++
                    secondBits)
                  outputReverse output))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .firstPayload (some false)
              (bit ::
                (productFirstFrame firstBits ++
                  secondBits))
              outputReverse output)
            (some
              (cfg .firstToken (some bit)
                (productFirstFrame firstBits ++
                  secondBits)
                (bit :: outputReverse) output))
            1 :=
        evalsToInTime_one machine.step
          (step_firstPayload (some false) bit
            (productFirstFrame firstBits ++
              secondBits)
            outputReverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .firstToken buffer
            (productFirstFrame
                (bit :: firstBits) ++
              secondBits)
            outputReverse output)
          (cfg .firstPayload (some false)
            (bit ::
              (productFirstFrame firstBits ++
                secondBits))
            outputReverse output)
          (some
            (cfg .firstToken (some bit)
              (productFirstFrame firstBits ++
                secondBits)
              (bit :: outputReverse) output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (2 * firstBits.length + 1)
          (cfg .firstToken buffer
            (productFirstFrame
                (bit :: firstBits) ++
              secondBits)
            outputReverse output)
          (cfg .firstToken (some bit)
            (productFirstFrame firstBits ++
              secondBits)
            (bit :: outputReverse) output)
          (some
            (cfg .dropFinishOne (some true)
              secondBits
              (firstBits.reverse ++
                (bit :: outputReverse))
              output))
          (by simpa using firstTwo)
          (induction (some bit)
            (bit :: outputReverse))
      convert complete using 1
      all_goals
        simp [List.reverse_cons,
          List.append_assoc]
      all_goals omega

/-- Remove the first list's final `11` token from the head of its reversed
encoding. -/
def dropFirstFinish_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (first : List α)
    (buffer : State)
    (input suffix output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .dropFinishOne buffer input
        (((listBitEncoding encoding).encode
            first).reverse ++ suffix)
        output)
      (some
        (cfg .second (some true) input
          ((framedListBody encoding first).reverse ++
            suffix)
          output))
      2 := by
  have firstStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .dropFinishOne buffer input
          (true :: true ::
            (framedListBody encoding first).reverse ++
              suffix)
          output)
        (some
          (cfg .dropFinishTwo (some true) input
            (true ::
              (framedListBody encoding first).reverse ++
                suffix)
            output))
        1 :=
    evalsToInTime_one machine.step
      (step_dropFinishOne buffer true
        (true ::
          (framedListBody encoding first).reverse ++
            suffix)
        input output)
  have secondStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .dropFinishTwo (some true) input
          (true ::
            (framedListBody encoding first).reverse ++
              suffix)
          output)
        (some
          (cfg .second (some true) input
            ((framedListBody encoding first).reverse ++
              suffix)
            output))
        1 :=
    evalsToInTime_one machine.step
      (step_dropFinishTwo (some true) true
        ((framedListBody encoding first).reverse ++
          suffix)
        input output)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 1
      (cfg .dropFinishOne buffer input
        (true :: true ::
          (framedListBody encoding first).reverse ++
            suffix)
        output)
      (cfg .dropFinishTwo (some true) input
        (true ::
          (framedListBody encoding first).reverse ++
            suffix)
        output)
      (some
        (cfg .second (some true) input
          ((framedListBody encoding first).reverse ++
            suffix)
          output))
      firstStep secondStep
  simpa [listBitEncoding_encode_eq_body,
    List.reverse_append, List.append_assoc] using
      complete

/-- Scanning the second component pushes its complete encoding above the
already reversed first-list body. -/
def scanSecond_evalsInTime
    (buffer : State)
    (bits outputReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .second buffer bits outputReverse output)
      (some
        (cfg .emit none []
          (bits.reverse ++ outputReverse)
          output))
      (bits.length + 1) := by
  induction bits generalizing buffer outputReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_second_nil buffer
            outputReverse output))
  | cons bit bits induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .second buffer
              (bit :: bits) outputReverse output)
            (some
              (cfg .second (some bit)
                bits (bit :: outputReverse) output))
            1 :=
        evalsToInTime_one machine.step
          (step_second_cons buffer bit bits
            outputReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          (cfg .second buffer
            (bit :: bits) outputReverse output)
          (cfg .second (some bit)
            bits (bit :: outputReverse) output)
          (some
            (cfg .emit none []
              (bits.reverse ++
                (bit :: outputReverse))
              output))
          firstStep
          (induction (some bit)
            (bit :: outputReverse))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Final emission reverses the complete private accumulator onto the public
output stack. -/
def emit_evalsInTime
    (buffer : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .emit buffer [] stored output)
      (some
        (Turing.haltList machine
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emit_nil buffer output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .emit buffer []
              (bit :: stored) output)
            (some
              (cfg .emit (some bit) []
                stored (bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_emit_cons buffer bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .emit buffer []
            (bit :: stored) output)
          (cfg .emit (some bit) []
            stored (bit :: output))
          (some
            (Turing.haltList machine
              (stored.reverse ++
                (bit :: output))))
          firstStep
          (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Exact complete running time on a canonical pair of framed lists. -/
def appendTime {α : Type*}
    (encoding : BitEncoding α)
    (first second : List α) : ℕ :=
  let firstSize :=
    (listBitEncoding encoding).size first
  let secondSize :=
    (listBitEncoding encoding).size second
  2 * firstSize + 1 +
    2 +
    (secondSize + 1) +
    ((framedListBody encoding first).length +
      secondSize + 1)

/-- Exact standard initial-to-halt run for semantic list append. -/
def append_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (first second : List α) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        ((prodBitEncoding
          (listBitEncoding encoding)
          (listBitEncoding encoding)).encode
            (first, second)))
      (some
        (Turing.haltList machine
          ((listBitEncoding encoding).encode
            (first ++ second))))
      (appendTime encoding first second) := by
  let firstWord :=
    (listBitEncoding encoding).encode first
  let secondWord :=
    (listBitEncoding encoding).encode second
  let firstBody :=
    framedListBody encoding first
  rw [initList_eq_cfg,
    prodBitEncoding_encode]
  have parse :=
    parseFirst_evalsInTime none
      firstWord secondWord [] []
  have drop :=
    dropFirstFinish_evalsInTime
      encoding first (some true)
      secondWord [] []
  have secondRun :=
    scanSecond_evalsInTime
      (some true) secondWord
      firstBody.reverse []
  have emission :=
    emit_evalsInTime none
      (secondWord.reverse ++
        firstBody.reverse) []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * firstWord.length + 1) 2
      (cfg .firstToken none
        (productFirstFrame firstWord ++
          secondWord)
        [] [])
      (cfg .dropFinishOne (some true)
        secondWord firstWord.reverse [])
      (some
        (cfg .second (some true)
          secondWord firstBody.reverse []))
      (by simpa using parse)
      (by
        simpa [firstWord, firstBody,
          BitEncoding.size] using drop)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((2 * firstWord.length + 1) + 2)
      (secondWord.length + 1)
      (cfg .firstToken none
        (productFirstFrame firstWord ++
          secondWord)
        [] [])
      (cfg .second (some true)
        secondWord firstBody.reverse [])
      (some
        (cfg .emit none []
          (secondWord.reverse ++
            firstBody.reverse)
          []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      secondRun
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((2 * firstWord.length + 1) + 2 +
        (secondWord.length + 1))
      ((secondWord.reverse ++
        firstBody.reverse).length + 1)
      (cfg .firstToken none
        (productFirstFrame firstWord ++
          secondWord)
        [] [])
      (cfg .emit none []
        (secondWord.reverse ++
          firstBody.reverse)
        [])
      (some
        (Turing.haltList machine
          ((secondWord.reverse ++
            firstBody.reverse).reverse)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by simpa using emission)
  convert complete using 1 <;>
    simp [appendTime, firstWord, secondWord,
      firstBody, BitEncoding.size,
      List.reverse_append,
      listBitEncoding_encode_append,
      Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc]

end Undec.Core.Holant.Complexity.TM2FramedListAppend
