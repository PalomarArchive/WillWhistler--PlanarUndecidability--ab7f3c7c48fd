module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.TableLocal

/-!
# Port-table-offset input preparation

This module proves the simple-product preparation of the retained first
flag-count word and the complete encoded second port table for the nested
table-offset client.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance tableOffsetPrepareInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

def moveTableOffset_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .offsetTable))
        outerState
        { contents with fieldReverse := stored }
        inner.initialState
        (tableOffsetInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.beginSimplePrefix .offsetTable))
          { buffer := none,
            action := .offsetTable }
          { contents with fieldReverse := [] }
          inner.initialState
          (tableOffsetInitInnerStacks
            (stored.reverse ++ accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_moveTableOffset_nil
            contents outerState inner.initialState
            (tableOffsetInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_moveTableOffset_cons
            contents outerState bit stored
            inner.initialState
            (tableOffsetInitInnerStacks accumulated)
            (tableOffsetInputSymbols accumulated))
      rw [tableOffsetInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [tableOffsetInitInnerStacks_push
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

def beginTableOffsetPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.beginSimplePrefix .offsetTable))
        outerState contents inner.initialState
        (tableOffsetInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.buildSimplePrefix .offsetTable))
          outerState contents inner.initialState
          (tableOffsetInitInnerStacks
            (true :: accumulated))))
      1 := by
  have step :=
    evalsToInTime_one machine.step
      (step_beginTableOffsetPrefix
        contents outerState inner.initialState
        (tableOffsetInitInnerStacks accumulated)
        (tableOffsetInputSymbols accumulated))
  rw [tableOffsetInitInnerStacks_update
    accumulated accumulated] at step
  rw [tableOffsetInitInnerStacks_push
    true accumulated] at step
  exact step

def buildTableOffsetPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored scratch accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.buildSimplePrefix .offsetTable))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .flagCount stored
          retainScratch := scratch }
        inner.initialState
        (tableOffsetInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.restoreSimplePrefix .offsetTable))
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount []
            retainScratch :=
              stored.reverse ++ scratch }
          inner.initialState
          (tableOffsetInitInnerStacks
            (framedListPayload stored.reverse ++
              accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      scratch accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_buildTableOffsetPrefix_nil
            contents outerState scratch
            inner.initialState
            (tableOffsetInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_buildTableOffsetPrefix_cons
            contents outerState bit stored scratch
            inner.initialState
            (tableOffsetInitInnerStacks accumulated)
            (tableOffsetInputSymbols accumulated))
      rw [tableOffsetInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [tableOffsetInitInnerStacks_push_two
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

def restoreTableOffsetPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored restored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.restoreSimplePrefix .offsetTable))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .flagCount restored
          retainScratch := stored }
        inner.initialState
        (tableOffsetInitInnerStacks accumulated))
      (some
        (cfg (.inr tableOffsetMainLabel)
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount
                (stored.reverse ++ restored)
            retainScratch := [] }
          inner.initialState
          (tableOffsetInitInnerStacks accumulated)))
      (stored.length + 1) := by
  induction stored generalizing outerState
      restored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreTableOffsetPrefix_nil
            { contents with
              firstScalar :=
                Function.update contents.firstScalar
                  .flagCount restored }
            outerState inner.initialState
            (tableOffsetInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_restoreTableOffsetPrefix_cons
            contents outerState bit stored restored
            inner.initialState
            (tableOffsetInitInnerStacks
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

def prepareTableOffsetWords_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (offset tableWord : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .offsetTable))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .flagCount offset.reverse
          retainScratch := []
          fieldReverse := tableWord.reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr tableOffsetMainLabel)
          { buffer := none,
            action := .offsetTable }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount offset.reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (tableOffsetInitInnerStacks
            (productFirstFrame offset ++
              tableWord))))
      (tableWord.length +
        2 * offset.length + 4) := by
  have move :=
    moveTableOffset_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            .flagCount offset.reverse
        retainScratch := [] }
      outerState tableWord.reverse []
  have delimiter :=
    beginTableOffsetPrefix_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            .flagCount offset.reverse
        retainScratch := []
        fieldReverse := [] }
      { buffer := none, action := .offsetTable }
      tableWord
  have build :=
    buildTableOffsetPrefix_evalsInTime
      { contents with fieldReverse := [] }
      { buffer := none, action := .offsetTable }
      offset.reverse [] (true :: tableWord)
  have restore :=
    restoreTableOffsetPrefix_evalsInTime
      { contents with fieldReverse := [] }
      { buffer := none, action := .offsetTable }
      offset []
      (framedListPayload offset ++
        true :: tableWord)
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

def prepareTableOffset_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (offset : List Bool)
    (table : List (List (List Bool))) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .offsetTable))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .flagCount offset.reverse
          retainScratch := []
          fieldReverse :=
            ((listBitEncoding
              RecordWords.rowEncoding).encode
                table).reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr tableOffsetMainLabel)
          { buffer := none,
            action := .offsetTable }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount offset.reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (tableOffsetEntry (offset, table)).stk))
      (((listBitEncoding
          RecordWords.rowEncoding).encode table).length +
        2 * offset.length + 4) := by
  simpa [tableOffsetEntry_stk,
    tableOffsetInputBits_pair] using
    (prepareTableOffsetWords_evalsInTime
      contents outerState offset
      ((listBitEncoding
        RecordWords.rowEncoding).encode table))

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
