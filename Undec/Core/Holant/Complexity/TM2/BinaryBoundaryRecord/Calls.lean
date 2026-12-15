module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.AttachmentPrepare

/-!
# Imported branch runs inside the fixed-record host

This module is the call/return audit boundary.  It proves that the caller
configurations constructed below are exactly the generic returning-
subroutine embeddings, transports the two existing polynomial-time runs,
and returns at `collectDispatch`.  No transition of either imported branch
is unfolded here.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing

noncomputable section

/-- External output bits of the attachment-row branch. -/
def attachmentResultBits
    (words : List Bool × List (List Bool)) :
    List Bool :=
  TM2BinaryAttachmentRow.outputEncoding.encode
    (TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
      words)

/-- Internal output-stack word of the attachment-row branch. -/
def attachmentResultWord
    (words : List Bool × List (List Bool)) :
    List (firstAux.tm.Γ firstAux.tm.k₁) :=
  (attachmentResultBits words).map
    firstAux.outputAlphabet.invFun

/-- External output bits of the framed-list reversal branch. -/
def boundaryResultBits
    (row : List (List Bool)) :
    List Bool :=
  RecordWords.rowEncoding.encode row.reverse

/-- Internal output-stack word of the framed-list reversal branch. -/
def boundaryResultWord
    (row : List (List Bool)) :
    List (secondAux.tm.Γ secondAux.tm.k₁) :=
  (boundaryResultBits row).map
    secondAux.outputAlphabet.invFun

/-- Halted alternative configuration returned by the first branch. -/
def attachmentReturned
    (words : List Bool × List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Alternative.firstReturnCfg firstAux secondAux
    (Turing.haltList firstAux.tm
      (attachmentResultWord words))

/-- Halted alternative configuration returned by the second branch. -/
def boundaryReturned
    (row : List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftSecondCfg
    firstAux secondAux
    (Turing.haltList secondAux.tm
      (boundaryResultWord row))

@[simp]
theorem attachmentReturned_halted
    (words : List Bool × List (List Bool)) :
    (attachmentReturned words).l = none :=
  rfl

@[simp]
theorem boundaryReturned_halted
    (row : List (List Bool)) :
    (boundaryReturned row).l = none :=
  rfl

/-! ## Configuration bridges -/

/-- A caller-visible first-branch entry is exactly a lifted embedded
first-machine initial configuration. -/
theorem firstEntry_eq_liftCfg
    (outerState : OuterState)
    (bits input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    cfg
        (.inr (.inl firstAux.tm.main))
        outerState input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output
        inner.initialState
        (firstInitInnerStacks bits) =
      TM2Subroutine.liftCfg
        inner outerAlphabet .collectDispatch
        outerState
        (callerStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output)
        (TM2Composition.Layout.liftFirstCfg
          firstAux secondAux
          (Turing.initList firstAux.tm
            (firstInputWord bits))) := by
  unfold cfg TM2Subroutine.liftCfg
    firstInitInnerStacks
  rw [recordStacks_eq_liftStacks]
  rfl

/-- A caller-visible second-branch entry is exactly a lifted embedded
second-machine initial configuration. -/
theorem secondEntry_eq_liftCfg
    (outerState : OuterState)
    (bits input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    cfg
        (.inr
          (.inr
            (.inl secondAux.tm.main)))
        outerState input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output
        inner.initialState
        (secondInitInnerStacks bits) =
      TM2Subroutine.liftCfg
        inner outerAlphabet .collectDispatch
        outerState
        (callerStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output)
        (TM2Composition.Layout.liftSecondCfg
          firstAux secondAux
          (Turing.initList secondAux.tm
            (secondInputWord bits))) := by
  unfold cfg TM2Subroutine.liftCfg
    secondInitInnerStacks
  rw [recordStacks_eq_liftStacks]
  rfl

/-- Any halted alternative configuration is exposed at the single caller
return label with its state and stacks unchanged. -/
theorem returnCfg_eq_liftCfg
    (outerState : OuterState)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (configuration :
      Turing.TM2.Cfg inner.Γ inner.Λ inner.σ)
    (halted : configuration.l = none) :
    cfg (.inl .collectDispatch)
        outerState input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output
        configuration.var configuration.stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .collectDispatch
        outerState
        (callerStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output)
        configuration := by
  unfold cfg TM2Subroutine.liftCfg
  rw [recordStacks_eq_liftStacks]
  simp [halted]
  rfl

/-! ## Transported branch runs -/

/-- Run the completed attachment-row program inside the host and return at
`collectDispatch`. -/
def attachmentCall_evalsInTime
    (outerState : OuterState)
    (words : List Bool × List (List Bool))
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inr (.inl firstAux.tm.main))
        outerState input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output
        inner.initialState
        (firstInitInnerStacks
          (TM2BinaryAttachmentRow.inputEncoding.encode
            words)))
      (some
        (cfg (.inl .collectDispatch)
          outerState input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output
          (attachmentReturned words).var
          (attachmentReturned words).stk))
      (attachmentWitness.time.eval
          (TM2BinaryAttachmentRow.inputEncoding.encode
            words).length + 1) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        firstAux.tm.step
        (Turing.initList firstAux.tm
          (firstInputWord
            (TM2BinaryAttachmentRow.inputEncoding.encode
              words)))
        (some
          (Turing.haltList firstAux.tm
            (attachmentResultWord words)))
        (attachmentWitness.time.eval
          (TM2BinaryAttachmentRow.inputEncoding.encode
            words).length) := by
    simpa [Turing.TM2OutputsInTime,
      firstAux, firstInputWord,
      attachmentResultWord,
      attachmentResultBits] using
      attachmentWitness.outputsFun words
  have alternativeRun :=
    TM2Alternative.first_evalsInTime
      firstAux secondAux sourceRun rfl
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .collectDispatch
      outerProgram outerState
      (callerStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output)
      alternativeRun
  rw [firstEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState input boundaryReverse
    boundaryScratch fieldReverse
    outputReverse output
    (attachmentReturned words)
    (attachmentReturned_halted words)]
  exact lifted

/-- Run framed semantic-list reversal inside the host and return at
`collectDispatch`. -/
def boundaryCall_evalsInTime
    (outerState : OuterState)
    (row : List (List Bool))
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inr
          (.inr
            (.inl secondAux.tm.main)))
        outerState input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output
        inner.initialState
        (secondInitInnerStacks
          (RecordWords.rowEncoding.encode row)))
      (some
        (cfg (.inl .collectDispatch)
          outerState input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output
          (boundaryReturned row).var
          (boundaryReturned row).stk))
      (boundaryWitness.time.eval
        (RecordWords.rowEncoding.encode row).length) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        secondAux.tm.step
        (Turing.initList secondAux.tm
          (secondInputWord
            (RecordWords.rowEncoding.encode row)))
        (some
          (Turing.haltList secondAux.tm
            (boundaryResultWord row)))
        (boundaryWitness.time.eval
          (RecordWords.rowEncoding.encode row).length) := by
    simpa [Turing.TM2OutputsInTime,
      secondAux, secondInputWord,
      boundaryResultWord,
      boundaryResultBits] using
      boundaryWitness.outputsFun row
  have alternativeRun :=
    TM2Alternative.second_evalsInTime
      firstAux secondAux sourceRun
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .collectDispatch
      outerProgram outerState
      (callerStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output)
      alternativeRun
  rw [secondEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState input boundaryReverse
    boundaryScratch fieldReverse
    outputReverse output
    (boundaryReturned row)
    (boundaryReturned_halted row)]
  exact lifted

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
