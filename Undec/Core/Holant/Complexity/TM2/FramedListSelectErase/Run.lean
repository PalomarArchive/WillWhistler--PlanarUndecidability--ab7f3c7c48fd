module

public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase.Emit

/-!
# Complete exact run for framed-list select/erase

This module composes the independent product parse, bounded physical scan,
and literal output emitter.  The exact runtime records the two possible
scan endpoints, but both branches prove the same public semantic function:

```text
(index, values) ↦ (values[index]?, values.eraseIdx index).
```
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Exact finalisation cost selected by the physical scan outcome. -/
def finishTime {α : Type*}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) : ℕ :=
  if index < values.length then
    (optionBitEncoding encoding).size values[index]? +
      (framedListBody encoding
        (values.eraseIdx index)).length + 4
  else
    natBitEncoding.size (index - values.length) +
      (framedListBody encoding values).length + 5

/-- Exact complete runtime from the standard public input. -/
def selectEraseTime {α : Type*}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) : ℕ :=
  3 * natBitEncoding.size index + 2 +
    scanTime encoding index values +
      finishTime encoding index values

/-- Complete standard-machine run for optional selection paired with
same-position erasure. -/
def selectErase_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        ((inputEncoding encoding).encode (index, values)))
      (some
        (Turing.haltList machine
          ((outputEncoding encoding).encode
            (selectEraseValues (index, values)))))
      (selectEraseTime encoding index values) := by
  have parseRun :=
    parseInput_evalsInTime encoding index values
  by_cases hindex : index < values.length
  · have scanRun :=
      inRange_evalsInTime encoding values index hindex
        none [] []
    let selectedWord :=
      (optionBitEncoding encoding).encode values[index]?
    let erasedBody :=
      framedListBody encoding (values.eraseIdx index)
    have finishRun :=
      beginSome_evalsInTime (some true)
        selectedWord erasedBody
    have firstTwo :=
      StateTransition.EvalsToInTime.trans
        machine.step
        (3 * natBitEncoding.size index + 2)
        (scanTime encoding index values)
        (Turing.initList machine
          ((inputEncoding encoding).encode (index, values)))
        (cfg .listStart none
          ((listBitEncoding encoding).encode values)
          [] (natBitEncoding.encode index) [] [] [] [])
        (some
          (cfg .beginSome (some true) [] [] [] []
            selectedWord.reverse erasedBody.reverse []))
        parseRun
        (by
          simpa [selectedWord, erasedBody] using scanRun)
    have complete :=
      StateTransition.EvalsToInTime.trans
        machine.step
        ((3 * natBitEncoding.size index + 2) +
          scanTime encoding index values)
        (selectedWord.length + erasedBody.length + 4)
        (Turing.initList machine
          ((inputEncoding encoding).encode (index, values)))
        (cfg .beginSome (some true) [] [] [] []
          selectedWord.reverse erasedBody.reverse [])
        (some
          (Turing.haltList machine
            (productFirstFrame selectedWord ++
              erasedBody ++ [true, true])))
        (by
          simpa [Nat.add_comm] using firstTwo)
        finishRun
    have timeEq :
        selectedWord.length + erasedBody.length + 4 +
              ((3 * natBitEncoding.size index + 2) +
                scanTime encoding index values) =
            selectEraseTime encoding index values := by
      simp [selectEraseTime, finishTime, hindex,
        selectedWord, erasedBody, BitEncoding.size]
      omega
    rw [← timeEq]
    simpa [outputEncoding, selectEraseValues,
      selectedWord, erasedBody, prodBitEncoding_encode,
      listBitEncoding_encode_eq_body] using complete
  · have hout : values.length ≤ index :=
      Nat.le_of_not_gt hindex
    have scanRun :=
      outOfRange_evalsInTime encoding values index hout
        none [] []
    let residualWord :=
      natBitEncoding.encode (index - values.length)
    let erasedBody :=
      framedListBody encoding values
    have finishRun :=
      beginNone_evalsInTime (some true)
        residualWord erasedBody
    have firstTwo :=
      StateTransition.EvalsToInTime.trans
        machine.step
        (3 * natBitEncoding.size index + 2)
        (scanTime encoding index values)
        (Turing.initList machine
          ((inputEncoding encoding).encode (index, values)))
        (cfg .listStart none
          ((listBitEncoding encoding).encode values)
          [] (natBitEncoding.encode index) [] [] [] [])
        (some
          (cfg .beginNone (some true) [] []
            residualWord [] [] erasedBody.reverse []))
        parseRun
        (by
          simpa [residualWord, erasedBody] using scanRun)
    have complete :=
      StateTransition.EvalsToInTime.trans
        machine.step
        ((3 * natBitEncoding.size index + 2) +
          scanTime encoding index values)
        (residualWord.length + erasedBody.length + 5)
        (Turing.initList machine
          ((inputEncoding encoding).encode (index, values)))
        (cfg .beginNone (some true) [] []
          residualWord [] [] erasedBody.reverse [])
        (some
          (Turing.haltList machine
            (productFirstFrame [false] ++
              erasedBody ++ [true, true])))
        (by
          simpa [Nat.add_comm] using firstTwo)
        finishRun
    have selectedNone : values[index]? = none :=
      List.getElem?_eq_none hout
    have erasedSame : values.eraseIdx index = values :=
      List.eraseIdx_of_length_le hout
    have timeEq :
        residualWord.length + erasedBody.length + 5 +
              ((3 * natBitEncoding.size index + 2) +
                scanTime encoding index values) =
            selectEraseTime encoding index values := by
      simp [selectEraseTime, finishTime, hindex,
        residualWord, erasedBody, BitEncoding.size]
      omega
    rw [← timeEq]
    simpa [outputEncoding, selectEraseValues,
      selectedNone, erasedSame, residualWord, erasedBody,
      prodBitEncoding_encode, optionBitEncoding,
      listBitEncoding_encode_eq_body] using complete

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
