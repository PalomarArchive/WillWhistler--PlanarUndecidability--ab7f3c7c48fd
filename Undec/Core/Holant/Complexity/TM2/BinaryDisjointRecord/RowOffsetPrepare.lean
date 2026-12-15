module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Calls

/-!
# Flat-row-offset input preparation

This module proves the complete representation-level preparation pass for
the retained-offset row client.  The second row's encoded word is restored
first; a framed copy of the retained first flag-count word is then prefixed
while that retained word is restored exactly.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance rowOffsetPrepareInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Exact preparation passes -/

/-- Restore a reversed second-row word onto the selected row-offset input
stack. -/
def moveRowOffset_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (stored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField (.offsetRow field)))
        outerState
        { contents with fieldReverse := stored }
        inner.initialState
        (rowOffsetInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.beginSimplePrefix
              (.offsetRow field)))
          { buffer := none,
            action := .offsetRow field }
          { contents with fieldReverse := [] }
          inner.initialState
          (rowOffsetInitInnerStacks
            (stored.reverse ++ accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_moveRowOffset_nil
            contents outerState field
            inner.initialState
            (rowOffsetInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_moveRowOffset_cons
            contents outerState field bit stored
            inner.initialState
            (rowOffsetInitInnerStacks accumulated)
            (rowOffsetInputSymbols accumulated))
      rw [rowOffsetInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [rowOffsetInitInnerStacks_push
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

/-- Push the product separator above the restored second-row word. -/
def beginRowOffsetPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.beginSimplePrefix
            (.offsetRow field)))
        outerState contents inner.initialState
        (rowOffsetInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.buildSimplePrefix
              (.offsetRow field)))
          outerState contents inner.initialState
          (rowOffsetInitInnerStacks
            (true :: accumulated))))
      1 := by
  have step :=
    evalsToInTime_one machine.step
      (step_beginRowOffsetPrefix
        contents outerState field
        inner.initialState
        (rowOffsetInitInnerStacks accumulated)
        (rowOffsetInputSymbols accumulated))
  rw [rowOffsetInitInnerStacks_update
    accumulated accumulated] at step
  rw [rowOffsetInitInnerStacks_push
    true accumulated] at step
  exact step

/-- Copy the retained reversed flag-count word into its framed product
prefix, while retaining a restoration copy. -/
def buildRowOffsetPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (stored scratch accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.buildSimplePrefix
            (.offsetRow field)))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .flagCount stored
          retainScratch := scratch }
        inner.initialState
        (rowOffsetInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.restoreSimplePrefix
              (.offsetRow field)))
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount []
            retainScratch :=
              stored.reverse ++ scratch }
          inner.initialState
          (rowOffsetInitInnerStacks
            (framedListPayload stored.reverse ++
              accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      scratch accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_buildRowOffsetPrefix_nil
            contents outerState field scratch
            inner.initialState
            (rowOffsetInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_buildRowOffsetPrefix_cons
            contents outerState field bit stored
            scratch inner.initialState
            (rowOffsetInitInnerStacks accumulated)
            (rowOffsetInputSymbols accumulated))
      rw [rowOffsetInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [rowOffsetInitInnerStacks_push_two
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

/-- Restore the retained flag-count word and enter the row-offset client's
genuine main label. -/
def restoreRowOffsetPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (stored restored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.restoreSimplePrefix
            (.offsetRow field)))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .flagCount restored
          retainScratch := stored }
        inner.initialState
        (rowOffsetInitInnerStacks accumulated))
      (some
        (cfg (.inr rowOffsetMainLabel)
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount
                (stored.reverse ++ restored)
            retainScratch := [] }
          inner.initialState
          (rowOffsetInitInnerStacks accumulated)))
      (stored.length + 1) := by
  induction stored generalizing outerState
      restored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreRowOffsetPrefix_nil
            { contents with
              firstScalar :=
                Function.update contents.firstScalar
                  .flagCount restored }
            outerState field inner.initialState
            (rowOffsetInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_restoreRowOffsetPrefix_cons
            contents outerState field bit stored
            restored inner.initialState
            (rowOffsetInitInnerStacks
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

/-! ## Complete preparation boundary -/

/-- Prepare arbitrary already-encoded offset and row words for the flat
row-offset client. -/
def prepareRowOffsetWords_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (offset secondWord : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField (.offsetRow field)))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .flagCount offset.reverse
          retainScratch := []
          fieldReverse := secondWord.reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr rowOffsetMainLabel)
          { buffer := none,
            action := .offsetRow field }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount offset.reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (rowOffsetInitInnerStacks
            (productFirstFrame offset ++
              secondWord))))
      (secondWord.length +
        2 * offset.length + 4) := by
  have move :=
    moveRowOffset_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            .flagCount offset.reverse
        retainScratch := [] }
      outerState field secondWord.reverse []
  have delimiter :=
    beginRowOffsetPrefix_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            .flagCount offset.reverse
        retainScratch := []
        fieldReverse := [] }
      { buffer := none,
        action := .offsetRow field }
      field secondWord
  have build :=
    buildRowOffsetPrefix_evalsInTime
      { contents with fieldReverse := [] }
      { buffer := none,
        action := .offsetRow field }
      field offset.reverse []
      (true :: secondWord)
  have restore :=
    restoreRowOffsetPrefix_evalsInTime
      { contents with fieldReverse := [] }
      { buffer := none,
        action := .offsetRow field }
      field offset []
      (framedListPayload offset ++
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

/-- Prepare a raw offset word and semantic row for the genuine row-offset
client entry. -/
def prepareRowOffset_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (offset : List Bool)
    (row : List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField (.offsetRow field)))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .flagCount offset.reverse
          retainScratch := []
          fieldReverse :=
            (RecordWords.rowEncoding.encode row).reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr rowOffsetMainLabel)
          { buffer := none,
            action := .offsetRow field }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount offset.reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (rowOffsetEntry (offset, row)).stk))
      ((RecordWords.rowEncoding.encode row).length +
        2 * offset.length + 4) := by
  simpa [rowOffsetEntry_stk,
    rowOffsetInputBits_pair] using
    (prepareRowOffsetWords_evalsInTime
      contents outerState field offset
      (RecordWords.rowEncoding.encode row))

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
