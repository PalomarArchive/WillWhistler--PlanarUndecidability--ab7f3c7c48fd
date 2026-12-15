module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.TableClientStacks

/-!
# Imported client runs inside the disjoint-union router

This module is the call/return audit boundary for the balanced six-client
tree. It builds each selected leaf's exact nested entry and returned
configuration, transports the client's existing bounded run through the
alternative tree, and finally lifts that run into the record host.

No transition of an imported client is unfolded here.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

local instance callsInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Common return bridge -/

/-- Any halted six-client configuration is exposed at the caller's single
return label with its state and stacks unchanged. -/
theorem returnCfg_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (configuration :
      Turing.TM2.Cfg inner.Γ inner.Λ inner.σ)
    (halted : configuration.l = none) :
    cfg (.inl .returnDispatch)
        outerState contents
        configuration.var configuration.stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        configuration := by
  unfold cfg TM2Subroutine.liftCfg
  rw [recordStacks_eq_liftStacks]
  simp [halted]
  rfl

/-! ## Scalar-addition leaf -/

/-- External input bits of one raw scalar-addition call. -/
def scalarInputBits
    (words : List Bool × List Bool) :
    List Bool :=
  (prodBitEncoding
    bitstringEncoding bitstringEncoding).encode words

@[simp]
theorem scalarInputBits_pair
    (first second : List Bool) :
    scalarInputBits (first, second) =
      productFirstFrame first ++ second := by
  rfl

/-- Internal input word of the scalar-addition leaf. -/
def scalarInputWord
    (words : List Bool × List Bool) :
    List (scalarAux.tm.Γ scalarAux.tm.k₀) :=
  (scalarInputBits words).map
    scalarAux.inputAlphabet.invFun

/-- External result bits of one raw scalar-addition call. -/
def scalarResultBits
    (words : List Bool × List Bool) :
    List Bool :=
  bitstringEncoding.encode
    (TM2BinaryAddition.sumWords false words)

@[simp]
theorem scalarResultBits_pair
    (first second : List Bool) :
    scalarResultBits (first, second) =
      TM2BinaryAddition.sumWords false
        (first, second) := by
  rfl

/-- Internal output word of the scalar-addition leaf. -/
def scalarResultWord
    (words : List Bool × List Bool) :
    List (scalarAux.tm.Γ scalarAux.tm.k₁) :=
  (scalarResultBits words).map
    scalarAux.outputAlphabet.invFun

/-- Scalar-leaf initial configuration nested through all three alternative
levels. -/
def scalarEntry
    (words : List Bool × List Bool) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftFirstCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftFirstCfg
        scalarAux attachmentShiftAux
        (Turing.initList scalarAux.tm
          (scalarInputWord words))))

/-- The nested scalar entry has exactly the standard selected-leaf stack
family for its external input bits. -/
@[simp]
theorem scalarEntry_stk
    (words : List Bool × List Bool) :
    (scalarEntry words).stk =
      scalarInitInnerStacks (scalarInputBits words) := by
  rfl

/-- Scalar-leaf halt nested through all three alternative return steps. -/
def scalarReturned
    (words : List Bool × List Bool) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Alternative.firstReturnCfg
    arithmeticAux appendAux
    (TM2Alternative.firstReturnCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Alternative.firstReturnCfg
        scalarAux attachmentShiftAux
        (Turing.haltList scalarAux.tm
          (scalarResultWord words))))

@[simp]
theorem scalarReturned_stk
    (words : List Bool × List Bool) :
    (scalarReturned words).stk =
      scalarReturnInnerStacks
        (scalarResultBits words) := by
  rfl

@[simp]
theorem scalarReturned_halted
    (words : List Bool × List Bool) :
    (scalarReturned words).l = none :=
  rfl

/-- A caller-visible scalar entry is exactly the generic returning
subroutine embedding of the nested leaf entry. -/
theorem scalarEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (words : List Bool × List Bool) :
    cfg (.inr scalarMainLabel)
        outerState contents
        inner.initialState
        (scalarEntry words).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (scalarEntry words) := by
  unfold cfg TM2Subroutine.liftCfg scalarEntry
    scalarInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

/-- Run one completed scalar-addition client inside the record host. The
three administrative steps are the three left-branch returns in the
balanced alternative tree. -/
def scalarCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (words : List Bool × List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr scalarMainLabel)
        outerState contents
        inner.initialState
        (scalarEntry words).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (scalarReturned words).var
          (scalarReturned words).stk))
      (scalarWitness.time.eval
          (scalarInputBits words).length + 3) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        scalarAux.tm.step
        (Turing.initList scalarAux.tm
          (scalarInputWord words))
        (some
          (Turing.haltList scalarAux.tm
            (scalarResultWord words)))
        (scalarWitness.time.eval
          (scalarInputBits words).length) := by
    simpa [Turing.TM2OutputsInTime,
      scalarAux, scalarInputWord,
      scalarInputBits, scalarResultWord,
      scalarResultBits] using
      scalarWitness.outputsFun words
  have firstLevel :=
    TM2Alternative.first_evalsInTime
      scalarAux attachmentShiftAux sourceRun rfl
  have secondLevel :=
    TM2Alternative.first_evalsInTime
      scalarAttachmentAux rowTableOffsetAux
      firstLevel rfl
  have alternativeRun :=
    TM2Alternative.first_evalsInTime
      arithmeticAux appendAux secondLevel rfl
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [scalarEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents (scalarReturned words)
    (scalarReturned_halted words)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

/-! ## Attachment-row shift leaf -/

def attachmentShiftInputBits
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    List Bool :=
  TM2BinaryAttachmentShiftRow.inputEncoding.encode words

@[simp]
theorem attachmentShiftInputBits_pair
    (vertex boundary : List Bool)
    (row : List (List Bool)) :
    attachmentShiftInputBits
        ((vertex, boundary), row) =
      productFirstFrame
          (productFirstFrame vertex ++ boundary) ++
        RecordWords.rowEncoding.encode row := by
  rfl

def attachmentShiftInputWord
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    List
      (attachmentShiftAux.tm.Γ
        attachmentShiftAux.tm.k₀) :=
  (attachmentShiftInputBits words).map
    attachmentShiftAux.inputAlphabet.invFun

def attachmentShiftResultBits
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    List Bool :=
  TM2BinaryAttachmentShiftRow.outputEncoding.encode
    (TM2BinaryAttachmentShiftRow.shiftRowWords words)

@[simp]
theorem attachmentShiftResultBits_pair
    (vertex boundary : List Bool)
    (row : List (List Bool)) :
    attachmentShiftResultBits
        ((vertex, boundary), row) =
      RecordWords.rowEncoding.encode
        (TM2BinaryAttachmentShiftRow.shiftRowWords
          ((vertex, boundary), row)) := by
  rfl

def attachmentShiftResultWord
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    List
      (attachmentShiftAux.tm.Γ
        attachmentShiftAux.tm.k₁) :=
  (attachmentShiftResultBits words).map
    attachmentShiftAux.outputAlphabet.invFun

def attachmentShiftEntry
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftFirstCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondCfg
        scalarAux attachmentShiftAux
        (Turing.initList attachmentShiftAux.tm
          (attachmentShiftInputWord words))))

@[simp]
theorem attachmentShiftEntry_stk
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    (attachmentShiftEntry words).stk =
      attachmentShiftInitInnerStacks
        (attachmentShiftInputBits words) := by
  rfl

def attachmentShiftReturned
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Alternative.firstReturnCfg
    arithmeticAux appendAux
    (TM2Alternative.firstReturnCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondCfg
        scalarAux attachmentShiftAux
        (Turing.haltList attachmentShiftAux.tm
          (attachmentShiftResultWord words))))

@[simp]
theorem attachmentShiftReturned_stk
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    (attachmentShiftReturned words).stk =
      attachmentShiftReturnInnerStacks
        (attachmentShiftResultBits words) := by
  rfl

@[simp]
theorem attachmentShiftReturned_halted
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    (attachmentShiftReturned words).l = none :=
  rfl

theorem attachmentShiftEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    cfg (.inr attachmentShiftMainLabel)
        outerState contents
        inner.initialState
        (attachmentShiftEntry words).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (attachmentShiftEntry words) := by
  unfold cfg TM2Subroutine.liftCfg
    attachmentShiftEntry attachmentShiftInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

def attachmentShiftCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr attachmentShiftMainLabel)
        outerState contents
        inner.initialState
        (attachmentShiftEntry words).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (attachmentShiftReturned words).var
          (attachmentShiftReturned words).stk))
      (attachmentShiftWitness.time.eval
          (attachmentShiftInputBits words).length + 2) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        attachmentShiftAux.tm.step
        (Turing.initList attachmentShiftAux.tm
          (attachmentShiftInputWord words))
        (some
          (Turing.haltList attachmentShiftAux.tm
            (attachmentShiftResultWord words)))
        (attachmentShiftWitness.time.eval
          (attachmentShiftInputBits words).length) := by
    simpa [Turing.TM2OutputsInTime,
      attachmentShiftAux,
      attachmentShiftInputWord,
      attachmentShiftInputBits,
      attachmentShiftResultWord,
      attachmentShiftResultBits] using
      attachmentShiftWitness.outputsFun words
  have firstLevel :=
    TM2Alternative.second_evalsInTime
      scalarAux attachmentShiftAux sourceRun
  have secondLevel :=
    TM2Alternative.first_evalsInTime
      scalarAttachmentAux rowTableOffsetAux
      firstLevel rfl
  have alternativeRun :=
    TM2Alternative.first_evalsInTime
      arithmeticAux appendAux secondLevel rfl
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [attachmentShiftEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents
    (attachmentShiftReturned words)
    (attachmentShiftReturned_halted words)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

/-! ## Flat row-offset leaf -/

def rowOffsetInputBits
    (words : List Bool × List (List Bool)) :
    List Bool :=
  (TM2RetainedWordRow.inputEncoding
    bitstringEncoding bitstringEncoding).encode words

@[simp]
theorem rowOffsetInputBits_pair
    (offset : List Bool)
    (row : List (List Bool)) :
    rowOffsetInputBits (offset, row) =
      productFirstFrame offset ++
        RecordWords.rowEncoding.encode row := by
  rfl

def rowOffsetInputWord
    (words : List Bool × List (List Bool)) :
    List (rowOffsetAux.tm.Γ rowOffsetAux.tm.k₀) :=
  (rowOffsetInputBits words).map
    rowOffsetAux.inputAlphabet.invFun

def rowOffsetResultBits
    (words : List Bool × List (List Bool)) :
    List Bool :=
  (TM2RetainedWordRow.outputEncoding
    bitstringEncoding).encode
      (TM2BinaryAdditionRow.addOffsetWords words)

@[simp]
theorem rowOffsetResultBits_pair
    (offset : List Bool)
    (row : List (List Bool)) :
    rowOffsetResultBits (offset, row) =
      RecordWords.rowEncoding.encode
        (TM2BinaryAdditionRow.addOffsetWords
          (offset, row)) := by
  rfl

def rowOffsetResultWord
    (words : List Bool × List (List Bool)) :
    List (rowOffsetAux.tm.Γ rowOffsetAux.tm.k₁) :=
  (rowOffsetResultBits words).map
    rowOffsetAux.outputAlphabet.invFun

def rowOffsetEntry
    (words : List Bool × List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftFirstCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftFirstCfg
        rowOffsetAux tableOffsetAux
        (Turing.initList rowOffsetAux.tm
          (rowOffsetInputWord words))))

@[simp]
theorem rowOffsetEntry_stk
    (words : List Bool × List (List Bool)) :
    (rowOffsetEntry words).stk =
      rowOffsetInitInnerStacks
        (rowOffsetInputBits words) := by
  rfl

def rowOffsetReturned
    (words : List Bool × List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Alternative.firstReturnCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Alternative.firstReturnCfg
        rowOffsetAux tableOffsetAux
        (Turing.haltList rowOffsetAux.tm
          (rowOffsetResultWord words))))

@[simp]
theorem rowOffsetReturned_stk
    (words : List Bool × List (List Bool)) :
    (rowOffsetReturned words).stk =
      rowOffsetReturnInnerStacks
        (rowOffsetResultBits words) := by
  rfl

@[simp]
theorem rowOffsetReturned_halted
    (words : List Bool × List (List Bool)) :
    (rowOffsetReturned words).l = none :=
  rfl

theorem rowOffsetEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (words : List Bool × List (List Bool)) :
    cfg (.inr rowOffsetMainLabel)
        outerState contents
        inner.initialState
        (rowOffsetEntry words).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (rowOffsetEntry words) := by
  unfold cfg TM2Subroutine.liftCfg
    rowOffsetEntry rowOffsetInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

def rowOffsetCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (words : List Bool × List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr rowOffsetMainLabel)
        outerState contents
        inner.initialState
        (rowOffsetEntry words).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (rowOffsetReturned words).var
          (rowOffsetReturned words).stk))
      (rowOffsetWitness.time.eval
          (rowOffsetInputBits words).length + 2) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        rowOffsetAux.tm.step
        (Turing.initList rowOffsetAux.tm
          (rowOffsetInputWord words))
        (some
          (Turing.haltList rowOffsetAux.tm
            (rowOffsetResultWord words)))
        (rowOffsetWitness.time.eval
          (rowOffsetInputBits words).length) := by
    simpa [Turing.TM2OutputsInTime,
      rowOffsetAux, rowOffsetInputWord,
      rowOffsetInputBits, rowOffsetResultWord,
      rowOffsetResultBits] using
      rowOffsetWitness.outputsFun words
  have firstLevel :=
    TM2Alternative.first_evalsInTime
      rowOffsetAux tableOffsetAux sourceRun rfl
  have secondLevel :=
    TM2Alternative.second_evalsInTime
      scalarAttachmentAux rowTableOffsetAux
      firstLevel
  have alternativeRun :=
    TM2Alternative.first_evalsInTime
      arithmeticAux appendAux secondLevel rfl
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [rowOffsetEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents (rowOffsetReturned words)
    (rowOffsetReturned_halted words)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

/-! ## Nested table-offset leaf -/

def tableOffsetInputBits
    (words :
      List Bool × List (List (List Bool))) :
    List Bool :=
  TM2BinaryAdditionTable.inputEncoding.encode words

@[simp]
theorem tableOffsetInputBits_pair
    (offset : List Bool)
    (table : List (List (List Bool))) :
    tableOffsetInputBits (offset, table) =
      productFirstFrame offset ++
        (listBitEncoding
          RecordWords.rowEncoding).encode table := by
  rfl

def tableOffsetInputWord
    (words :
      List Bool × List (List (List Bool))) :
    List
      (tableOffsetAux.tm.Γ tableOffsetAux.tm.k₀) :=
  (tableOffsetInputBits words).map
    tableOffsetAux.inputAlphabet.invFun

def tableOffsetResultBits
    (words :
      List Bool × List (List (List Bool))) :
    List Bool :=
  TM2BinaryAdditionTable.outputEncoding.encode
    (TM2BinaryAdditionTable.addOffsetTableWords words)

@[simp]
theorem tableOffsetResultBits_pair
    (offset : List Bool)
    (table : List (List (List Bool))) :
    tableOffsetResultBits (offset, table) =
      (listBitEncoding
        RecordWords.rowEncoding).encode
          (TM2BinaryAdditionTable.addOffsetTableWords
            (offset, table)) := by
  rfl

def tableOffsetResultWord
    (words :
      List Bool × List (List (List Bool))) :
    List
      (tableOffsetAux.tm.Γ tableOffsetAux.tm.k₁) :=
  (tableOffsetResultBits words).map
    tableOffsetAux.outputAlphabet.invFun

def tableOffsetEntry
    (words :
      List Bool × List (List (List Bool))) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftFirstCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondCfg
        rowOffsetAux tableOffsetAux
        (Turing.initList tableOffsetAux.tm
          (tableOffsetInputWord words))))

@[simp]
theorem tableOffsetEntry_stk
    (words :
      List Bool × List (List (List Bool))) :
    (tableOffsetEntry words).stk =
      tableOffsetInitInnerStacks
        (tableOffsetInputBits words) := by
  rfl

def tableOffsetReturned
    (words :
      List Bool × List (List (List Bool))) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Alternative.firstReturnCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondCfg
        rowOffsetAux tableOffsetAux
        (Turing.haltList tableOffsetAux.tm
          (tableOffsetResultWord words))))

@[simp]
theorem tableOffsetReturned_stk
    (words :
      List Bool × List (List (List Bool))) :
    (tableOffsetReturned words).stk =
      tableOffsetReturnInnerStacks
        (tableOffsetResultBits words) := by
  rfl

@[simp]
theorem tableOffsetReturned_halted
    (words :
      List Bool × List (List (List Bool))) :
    (tableOffsetReturned words).l = none :=
  rfl

theorem tableOffsetEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (words :
      List Bool × List (List (List Bool))) :
    cfg (.inr tableOffsetMainLabel)
        outerState contents
        inner.initialState
        (tableOffsetEntry words).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (tableOffsetEntry words) := by
  unfold cfg TM2Subroutine.liftCfg
    tableOffsetEntry tableOffsetInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

def tableOffsetCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (words :
      List Bool × List (List (List Bool))) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr tableOffsetMainLabel)
        outerState contents
        inner.initialState
        (tableOffsetEntry words).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (tableOffsetReturned words).var
          (tableOffsetReturned words).stk))
      (tableOffsetWitness.time.eval
          (tableOffsetInputBits words).length + 1) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        tableOffsetAux.tm.step
        (Turing.initList tableOffsetAux.tm
          (tableOffsetInputWord words))
        (some
          (Turing.haltList tableOffsetAux.tm
            (tableOffsetResultWord words)))
        (tableOffsetWitness.time.eval
          (tableOffsetInputBits words).length) := by
    simpa [Turing.TM2OutputsInTime,
      tableOffsetAux, tableOffsetInputWord,
      tableOffsetInputBits,
      tableOffsetResultWord,
      tableOffsetResultBits] using
      tableOffsetWitness.outputsFun words
  have firstLevel :=
    TM2Alternative.second_evalsInTime
      rowOffsetAux tableOffsetAux sourceRun
  have secondLevel :=
    TM2Alternative.second_evalsInTime
      scalarAttachmentAux rowTableOffsetAux
      firstLevel
  have alternativeRun :=
    TM2Alternative.first_evalsInTime
      arithmeticAux appendAux secondLevel rfl
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [tableOffsetEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents (tableOffsetReturned words)
    (tableOffsetReturned_halted words)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

/-! ## Flat row-append leaf -/

def rowAppendInputBits
    (rows :
      List (List Bool) × List (List Bool)) :
    List Bool :=
  (TM2FramedListAppend.inputEncoding
    bitstringEncoding).encode rows

@[simp]
theorem rowAppendInputBits_pair
    (first second : List (List Bool)) :
    rowAppendInputBits (first, second) =
      productFirstFrame
          (RecordWords.rowEncoding.encode first) ++
        RecordWords.rowEncoding.encode second := by
  rfl

def rowAppendInputWord
    (rows :
      List (List Bool) × List (List Bool)) :
    List (rowAppendAux.tm.Γ rowAppendAux.tm.k₀) :=
  (rowAppendInputBits rows).map
    rowAppendAux.inputAlphabet.invFun

def rowAppendResultBits
    (rows :
      List (List Bool) × List (List Bool)) :
    List Bool :=
  (TM2FramedListAppend.outputEncoding
    bitstringEncoding).encode
      (TM2FramedListAppend.appendValues rows)

@[simp]
theorem rowAppendResultBits_pair
    (first second : List (List Bool)) :
    rowAppendResultBits (first, second) =
      RecordWords.rowEncoding.encode
        (first ++ second) := by
  rfl

def rowAppendResultWord
    (rows :
      List (List Bool) × List (List Bool)) :
    List (rowAppendAux.tm.Γ rowAppendAux.tm.k₁) :=
  (rowAppendResultBits rows).map
    rowAppendAux.outputAlphabet.invFun

def rowAppendEntry
    (rows :
      List (List Bool) × List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftSecondCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstCfg
      rowAppendAux tableAppendAux
      (Turing.initList rowAppendAux.tm
        (rowAppendInputWord rows)))

@[simp]
theorem rowAppendEntry_stk
    (rows :
      List (List Bool) × List (List Bool)) :
    (rowAppendEntry rows).stk =
      rowAppendInitInnerStacks
        (rowAppendInputBits rows) := by
  rfl

def rowAppendReturned
    (rows :
      List (List Bool) × List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftSecondCfg
    arithmeticAux appendAux
    (TM2Alternative.firstReturnCfg
      rowAppendAux tableAppendAux
      (Turing.haltList rowAppendAux.tm
        (rowAppendResultWord rows)))

@[simp]
theorem rowAppendReturned_stk
    (rows :
      List (List Bool) × List (List Bool)) :
    (rowAppendReturned rows).stk =
      rowAppendReturnInnerStacks
        (rowAppendResultBits rows) := by
  rfl

@[simp]
theorem rowAppendReturned_halted
    (rows :
      List (List Bool) × List (List Bool)) :
    (rowAppendReturned rows).l = none :=
  rfl

theorem rowAppendEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (rows :
      List (List Bool) × List (List Bool)) :
    cfg (.inr rowAppendMainLabel)
        outerState contents
        inner.initialState
        (rowAppendEntry rows).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (rowAppendEntry rows) := by
  unfold cfg TM2Subroutine.liftCfg
    rowAppendEntry rowAppendInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

def rowAppendCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (rows :
      List (List Bool) × List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr rowAppendMainLabel)
        outerState contents
        inner.initialState
        (rowAppendEntry rows).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (rowAppendReturned rows).var
          (rowAppendReturned rows).stk))
      (rowAppendWitness.time.eval
          (rowAppendInputBits rows).length + 1) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        rowAppendAux.tm.step
        (Turing.initList rowAppendAux.tm
          (rowAppendInputWord rows))
        (some
          (Turing.haltList rowAppendAux.tm
            (rowAppendResultWord rows)))
        (rowAppendWitness.time.eval
          (rowAppendInputBits rows).length) := by
    simpa [Turing.TM2OutputsInTime,
      rowAppendAux, rowAppendInputWord,
      rowAppendInputBits, rowAppendResultWord,
      rowAppendResultBits] using
      rowAppendWitness.outputsFun rows
  have firstLevel :=
    TM2Alternative.first_evalsInTime
      rowAppendAux tableAppendAux sourceRun rfl
  have alternativeRun :=
    TM2Alternative.second_evalsInTime
      arithmeticAux appendAux firstLevel
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [rowAppendEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents (rowAppendReturned rows)
    (rowAppendReturned_halted rows)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

/-! ## Port-table append leaf -/

def tableAppendInputBits
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    List Bool :=
  (TM2FramedListAppend.inputEncoding
    RecordWords.rowEncoding).encode tables

@[simp]
theorem tableAppendInputBits_pair
    (first second :
      List (List (List Bool))) :
    tableAppendInputBits (first, second) =
      productFirstFrame
          ((listBitEncoding
            RecordWords.rowEncoding).encode first) ++
        (listBitEncoding
          RecordWords.rowEncoding).encode second := by
  rfl

def tableAppendInputWord
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    List
      (tableAppendAux.tm.Γ tableAppendAux.tm.k₀) :=
  (tableAppendInputBits tables).map
    tableAppendAux.inputAlphabet.invFun

def tableAppendResultBits
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    List Bool :=
  (TM2FramedListAppend.outputEncoding
    RecordWords.rowEncoding).encode
      (TM2FramedListAppend.appendValues tables)

@[simp]
theorem tableAppendResultBits_pair
    (first second :
      List (List (List Bool))) :
    tableAppendResultBits (first, second) =
      (listBitEncoding
        RecordWords.rowEncoding).encode
          (first ++ second) := by
  rfl

def tableAppendResultWord
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    List
      (tableAppendAux.tm.Γ tableAppendAux.tm.k₁) :=
  (tableAppendResultBits tables).map
    tableAppendAux.outputAlphabet.invFun

def tableAppendEntry
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftSecondCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      rowAppendAux tableAppendAux
      (Turing.initList tableAppendAux.tm
        (tableAppendInputWord tables)))

@[simp]
theorem tableAppendEntry_stk
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    (tableAppendEntry tables).stk =
      tableAppendInitInnerStacks
        (tableAppendInputBits tables) := by
  rfl

def tableAppendReturned
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftSecondCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      rowAppendAux tableAppendAux
      (Turing.haltList tableAppendAux.tm
        (tableAppendResultWord tables)))

@[simp]
theorem tableAppendReturned_stk
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    (tableAppendReturned tables).stk =
      tableAppendReturnInnerStacks
        (tableAppendResultBits tables) := by
  rfl

@[simp]
theorem tableAppendReturned_halted
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    (tableAppendReturned tables).l = none :=
  rfl

theorem tableAppendEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    cfg (.inr tableAppendMainLabel)
        outerState contents
        inner.initialState
        (tableAppendEntry tables).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (tableAppendEntry tables) := by
  unfold cfg TM2Subroutine.liftCfg
    tableAppendEntry tableAppendInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

def tableAppendCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr tableAppendMainLabel)
        outerState contents
        inner.initialState
        (tableAppendEntry tables).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (tableAppendReturned tables).var
          (tableAppendReturned tables).stk))
      (tableAppendWitness.time.eval
        (tableAppendInputBits tables).length) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        tableAppendAux.tm.step
        (Turing.initList tableAppendAux.tm
          (tableAppendInputWord tables))
        (some
          (Turing.haltList tableAppendAux.tm
            (tableAppendResultWord tables)))
        (tableAppendWitness.time.eval
          (tableAppendInputBits tables).length) := by
    simpa [Turing.TM2OutputsInTime,
      tableAppendAux, tableAppendInputWord,
      tableAppendInputBits,
      tableAppendResultWord,
      tableAppendResultBits] using
      tableAppendWitness.outputsFun tables
  have firstLevel :=
    TM2Alternative.second_evalsInTime
      rowAppendAux tableAppendAux sourceRun
  have alternativeRun :=
    TM2Alternative.second_evalsInTime
      arithmeticAux appendAux firstLevel
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [tableAppendEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents (tableAppendReturned tables)
    (tableAppendReturned_halted tables)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
