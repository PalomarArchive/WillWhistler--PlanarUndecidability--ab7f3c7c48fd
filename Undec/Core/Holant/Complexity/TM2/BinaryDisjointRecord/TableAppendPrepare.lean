module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.TableLocal

/-!
# Port-table-append input preparation

This module restores the transformed second table, prefixes the retained
first table as a framed product component, restores that retained table
byte-for-byte, and reaches the genuine table-append client entry.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance tableAppendPrepareInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

def moveTableAppend_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .appendTable))
        outerState
        { contents with fieldReverse := stored }
        inner.initialState
        (tableAppendInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.beginSimplePrefix .appendTable))
          { buffer := none,
            action := .appendTable }
          { contents with fieldReverse := [] }
          inner.initialState
          (tableAppendInitInnerStacks
            (stored.reverse ++ accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_moveTableAppend_nil
            contents outerState inner.initialState
            (tableAppendInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_moveTableAppend_cons
            contents outerState bit stored
            inner.initialState
            (tableAppendInitInnerStacks accumulated)
            (tableAppendInputSymbols accumulated))
      rw [tableAppendInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [tableAppendInitInnerStacks_push
        bit accumulated] at firstStep
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: accumulated)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _
          firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

def beginTableAppendPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.beginSimplePrefix .appendTable))
        outerState contents inner.initialState
        (tableAppendInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.buildSimplePrefix .appendTable))
          outerState contents inner.initialState
          (tableAppendInitInnerStacks
            (true :: accumulated))))
      1 := by
  have step :=
    evalsToInTime_one machine.step
      (step_beginTableAppendPrefix
        contents outerState inner.initialState
        (tableAppendInitInnerStacks accumulated)
        (tableAppendInputSymbols accumulated))
  rw [tableAppendInitInnerStacks_update
    accumulated accumulated] at step
  rw [tableAppendInitInnerStacks_push
    true accumulated] at step
  exact step

def buildTableAppendPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored scratch accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.buildSimplePrefix .appendTable))
        outerState
        { contents with
          firstList :=
            Function.update contents.firstList
              .portFlag stored
          retainScratch := scratch }
        inner.initialState
        (tableAppendInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.restoreSimplePrefix .appendTable))
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag []
            retainScratch :=
              stored.reverse ++ scratch }
          inner.initialState
          (tableAppendInitInnerStacks
            (framedListPayload stored.reverse ++
              accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      scratch accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_buildTableAppendPrefix_nil
            contents outerState scratch
            inner.initialState
            (tableAppendInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_buildTableAppendPrefix_cons
            contents outerState bit stored scratch
            inner.initialState
            (tableAppendInitInnerStacks accumulated)
            (tableAppendInputSymbols accumulated))
      rw [tableAppendInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [tableAppendInitInnerStacks_push_two
        false bit accumulated] at firstStep
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: scratch)
          (false :: bit :: accumulated)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _
          firstStep tailRun
      simpa [List.reverse_cons, framedListPayload_append, List.append_assoc,
        Nat.add_assoc] using complete

def restoreTableAppendPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored restored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.restoreSimplePrefix .appendTable))
        outerState
        { contents with
          firstList :=
            Function.update contents.firstList
              .portFlag restored
          retainScratch := stored }
        inner.initialState
        (tableAppendInitInnerStacks accumulated))
      (some
        (cfg (.inr tableAppendMainLabel)
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag
                (stored.reverse ++ restored)
            retainScratch := [] }
          inner.initialState
          (tableAppendInitInnerStacks accumulated)))
      (stored.length + 1) := by
  induction stored generalizing outerState
      restored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreTableAppendPrefix_nil
            { contents with
              firstList :=
                Function.update contents.firstList
                  .portFlag restored }
            outerState inner.initialState
            (tableAppendInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_restoreTableAppendPrefix_cons
            contents outerState bit stored restored
            inner.initialState
            (tableAppendInitInnerStacks
              accumulated))
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: restored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

def prepareTableAppendWords_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (firstWord secondWord : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .appendTable))
        outerState
        { contents with
          firstList :=
            Function.update contents.firstList
              .portFlag firstWord.reverse
          retainScratch := []
          fieldReverse := secondWord.reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr tableAppendMainLabel)
          { buffer := none,
            action := .appendTable }
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag firstWord.reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (tableAppendInitInnerStacks
            (productFirstFrame firstWord ++
              secondWord))))
      (secondWord.length +
        2 * firstWord.length + 4) := by
  have move :=
    moveTableAppend_evalsInTime
      { contents with
        firstList :=
          Function.update contents.firstList
            .portFlag firstWord.reverse
        retainScratch := [] }
      outerState secondWord.reverse []
  have delimiter :=
    beginTableAppendPrefix_evalsInTime
      { contents with
        firstList :=
          Function.update contents.firstList
            .portFlag firstWord.reverse
        retainScratch := []
        fieldReverse := [] }
      { buffer := none, action := .appendTable }
      secondWord
  have build :=
    buildTableAppendPrefix_evalsInTime
      { contents with fieldReverse := [] }
      { buffer := none, action := .appendTable }
      firstWord.reverse [] (true :: secondWord)
  have restore :=
    restoreTableAppendPrefix_evalsInTime
      { contents with fieldReverse := [] }
      { buffer := none, action := .appendTable }
      firstWord []
      (framedListPayload firstWord ++
        true :: secondWord)
  simp only [List.reverse_reverse, List.append_nil] at move build restore
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      move
      delimiter
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      build
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      restore
  convert complete using 1
  all_goals simp [
    TM2RetainedWordRow.productFirstFrame_eq_payload_append,
    List.append_assoc]
  omega

def prepareTableAppend_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (first second :
      List (List (List Bool))) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .appendTable))
        outerState
        { contents with
          firstList :=
            Function.update contents.firstList
              .portFlag
              ((listBitEncoding
                RecordWords.rowEncoding).encode
                  first).reverse
          retainScratch := []
          fieldReverse :=
            ((listBitEncoding
              RecordWords.rowEncoding).encode
                second).reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr tableAppendMainLabel)
          { buffer := none,
            action := .appendTable }
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag
                ((listBitEncoding
                  RecordWords.rowEncoding).encode
                    first).reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (tableAppendEntry (first, second)).stk))
      (((listBitEncoding
          RecordWords.rowEncoding).encode second).length +
        2 * ((listBitEncoding
          RecordWords.rowEncoding).encode first).length +
        4) := by
  simpa [tableAppendEntry_stk,
    tableAppendInputBits_pair] using
    (prepareTableAppendWords_evalsInTime
      contents outerState
      ((listBitEncoding
        RecordWords.rowEncoding).encode first)
      ((listBitEncoding
        RecordWords.rowEncoding).encode second))

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
