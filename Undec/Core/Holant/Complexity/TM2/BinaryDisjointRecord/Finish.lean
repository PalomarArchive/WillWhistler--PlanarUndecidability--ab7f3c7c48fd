module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.PortField

/-!
# Retained-storage cleanup and final output

The public endpoint must be the literal standard `haltList` configuration.
This module therefore empties all four retained scalar stacks and all five
retained row/table stacks before reversing the complete accumulator onto
the designated public output stack.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-! ## Local cleanup transitions -/

theorem step_clearFirstScalar_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bit : Bool) (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.clearFirstScalar field))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field (bit :: remaining) }
          innerState innerStacks) =
      some
        (cfg
          (.inl (.clearFirstScalar field))
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, clearFirstScalarStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

theorem step_clearFirstScalar_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.clearFirstScalar field))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field [] }
          innerState innerStacks) =
      some
        (cfg (.inl (afterScalarClear field))
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, clearFirstScalarStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

theorem step_clearFirstList_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : FirstListField)
    (bit : Bool) (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.clearFirstList field))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                field (bit :: remaining) }
          innerState innerStacks) =
      some
        (cfg
          (.inl (.clearFirstList field))
          { outerState with buffer := some bit }
          { contents with
            firstList :=
              Function.update contents.firstList
                field remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, clearFirstListStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

theorem step_clearFirstList_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : FirstListField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.clearFirstList field))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                field [] }
          innerState innerStacks) =
      some
        (cfg (.inl (afterFirstListClear field))
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                field [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, clearFirstListStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-! ## Generic cleanup passes -/

def clearFirstScalar_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bits : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.clearFirstScalar field))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              field bits }
        innerState innerStacks)
      (some
        (cfg (.inl (afterScalarClear field))
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field [] }
          innerState innerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_clearFirstScalar_nil
            contents outerState field
            innerState innerStacks))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_clearFirstScalar_cons
            contents outerState field bit bits
            innerState innerStacks)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [Nat.add_assoc] using complete

def clearFirstList_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : FirstListField)
    (bits : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.clearFirstList field))
        outerState
        { contents with
          firstList :=
            Function.update contents.firstList
              field bits }
        innerState innerStacks)
      (some
        (cfg (.inl (afterFirstListClear field))
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                field [] }
          innerState innerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_clearFirstList_nil
            contents outerState field
            innerState innerStacks))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_clearFirstList_cons
            contents outerState field bit bits
            innerState innerStacks)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [Nat.add_assoc] using complete

/-! ## Canonical progressive cleanup state -/

def scalarAfterFlag
    (first : RecordWords) :
    ScalarField → List Bool :=
  Function.update (FirstStorage.scalarStacks first)
    .flagCount []

def scalarAfterVertex
    (first : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalarAfterFlag first)
    .vertexCount []

def scalarAfterBoundary
    (first : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalarAfterVertex first)
    .boundaryCount []

def scalarAfterCircles
    (first : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalarAfterBoundary first)
    .circles []

@[simp]
theorem scalarAfterFlag_restoreVertex
    (first : RecordWords) :
    Function.update (scalarAfterFlag first)
        .vertexCount first.vertexCount.reverse =
      scalarAfterFlag first := by
  funext field
  cases field <;>
    simp [scalarAfterFlag,
      FirstStorage.scalarStacks,
      FirstStorage.scalarWord]

@[simp]
theorem scalarAfterVertex_restoreBoundary
    (first : RecordWords) :
    Function.update (scalarAfterVertex first)
        .boundaryCount first.boundaryCount.reverse =
      scalarAfterVertex first := by
  funext field
  cases field <;>
    simp [scalarAfterVertex, scalarAfterFlag,
      FirstStorage.scalarStacks,
      FirstStorage.scalarWord]

@[simp]
theorem scalarAfterBoundary_restoreCircles
    (first : RecordWords) :
    Function.update (scalarAfterBoundary first)
        .circles first.circles.reverse =
      scalarAfterBoundary first := by
  funext field
  cases field <;>
    simp [scalarAfterBoundary, scalarAfterVertex,
      scalarAfterFlag, FirstStorage.scalarStacks,
      FirstStorage.scalarWord]

@[simp]
theorem scalarAfterCircles_eq_empty
    (first : RecordWords) :
    scalarAfterCircles first = fun _ => [] := by
  funext field
  cases field <;>
    simp [scalarAfterCircles, scalarAfterBoundary,
      scalarAfterVertex, scalarAfterFlag]

@[simp]
theorem scalarStacks_restoreFlag
    (first : RecordWords) :
    Function.update (FirstStorage.scalarStacks first)
        .flagCount first.flagCount.reverse =
      FirstStorage.scalarStacks first := by
  simpa [FirstStorage.scalarWord] using
    (FirstStorage.scalarStacks_update
      first .flagCount)

@[simp]
theorem scalarClearSequence_eq_empty
    (first : RecordWords) :
    Function.update
          (Function.update
            (Function.update
              (Function.update
                (FirstStorage.scalarStacks first)
                .flagCount [])
              .vertexCount [])
            .boundaryCount [])
          .circles [] =
      fun _ => [] := by
  simpa only [scalarAfterCircles,
    scalarAfterBoundary, scalarAfterVertex,
    scalarAfterFlag] using
      (scalarAfterCircles_eq_empty first)

def listAfterAttach
    (first : RecordWords) :
    FirstListField → List Bool :=
  Function.update (FirstStorage.listStacks first)
    (.row .attach) []

def listAfterPairing
    (first : RecordWords) :
    FirstListField → List Bool :=
  Function.update (listAfterAttach first)
    (.row .pairing) []

def listAfterArity
    (first : RecordWords) :
    FirstListField → List Bool :=
  Function.update (listAfterPairing first)
    (.row .arity) []

def listAfterBoundaryFlag
    (first : RecordWords) :
    FirstListField → List Bool :=
  Function.update (listAfterArity first)
    (.row .boundaryFlag) []

def listAfterPort
    (first : RecordWords) :
    FirstListField → List Bool :=
  Function.update (listAfterBoundaryFlag first)
    .portFlag []

@[simp]
theorem listAfterAttach_restorePairing
    (first : RecordWords) :
    Function.update (listAfterAttach first)
        (.row .pairing)
        (FirstStorage.listWord
          first (.row .pairing)).reverse =
      listAfterAttach first := by
  funext field
  rcases field with field | _
  · cases field <;>
      simp [listAfterAttach,
        FirstStorage.listStacks]
  · simp [listAfterAttach,
      FirstStorage.listStacks]

@[simp]
theorem listAfterPairing_restoreArity
    (first : RecordWords) :
    Function.update (listAfterPairing first)
        (.row .arity)
        (FirstStorage.listWord
          first (.row .arity)).reverse =
      listAfterPairing first := by
  funext field
  rcases field with field | _
  · cases field <;>
      simp [listAfterPairing, listAfterAttach,
        FirstStorage.listStacks]
  · simp [listAfterPairing, listAfterAttach,
      FirstStorage.listStacks]

@[simp]
theorem listAfterArity_restoreBoundaryFlag
    (first : RecordWords) :
    Function.update (listAfterArity first)
        (.row .boundaryFlag)
        (FirstStorage.listWord
          first (.row .boundaryFlag)).reverse =
      listAfterArity first := by
  funext field
  rcases field with field | _
  · cases field <;>
      simp [listAfterArity, listAfterPairing,
        listAfterAttach, FirstStorage.listStacks]
  · simp [listAfterArity, listAfterPairing,
      listAfterAttach, FirstStorage.listStacks]

@[simp]
theorem listAfterBoundaryFlag_restorePort
    (first : RecordWords) :
    Function.update (listAfterBoundaryFlag first)
        .portFlag
        (FirstStorage.listWord
          first .portFlag).reverse =
      listAfterBoundaryFlag first := by
  funext field
  rcases field with field | _
  · cases field <;>
      simp [listAfterBoundaryFlag, listAfterArity,
        listAfterPairing, listAfterAttach]
  · simp [listAfterBoundaryFlag, listAfterArity,
      listAfterPairing, listAfterAttach,
      FirstStorage.listStacks]

@[simp]
theorem listAfterPort_eq_empty
    (first : RecordWords) :
    listAfterPort first = fun _ => [] := by
  funext field
  rcases field with field | _
  · cases field <;>
      simp [listAfterPort, listAfterBoundaryFlag,
        listAfterArity, listAfterPairing,
        listAfterAttach]
  · simp [listAfterPort, listAfterBoundaryFlag,
      listAfterArity, listAfterPairing,
      listAfterAttach]

@[simp]
theorem listClearSequence_eq_empty
    (first : RecordWords) :
    Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (FirstStorage.listStacks first)
                  (.row .attach) [])
                (.row .pairing) [])
              (.row .arity) [])
            (.row .boundaryFlag) [])
          .portFlag [] =
      fun _ => [] := by
  simpa only [listAfterPort,
    listAfterBoundaryFlag, listAfterArity,
    listAfterPairing, listAfterAttach] using
      (listAfterPort_eq_empty first)

def scalarCleanupTime
    (first : RecordWords) : ℕ :=
  first.flagCount.length + 1 +
    (first.vertexCount.length + 1) +
    (first.boundaryCount.length + 1) +
    (first.circles.length + 1)

def listCleanupTime
    (first : RecordWords) : ℕ :=
  (FirstStorage.listWord
      first (.row .attach)).length + 1 +
    ((FirstStorage.listWord
      first (.row .pairing)).length + 1) +
    ((FirstStorage.listWord
      first (.row .arity)).length + 1) +
    ((FirstStorage.listWord
      first (.row .boundaryFlag)).length + 1) +
    ((FirstStorage.listWord
      first .portFlag).length + 1)

def clearAllScalars_evalsInTime
    (first : RecordWords)
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.clearFirstScalar .flagCount))
        initialOuterState
        (FirstStorage.contents
          (initialContents []) first
          [] [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.clearFirstList (.row .attach)))
          { initialOuterState with buffer := none }
          { (FirstStorage.contents
              (initialContents []) first
              [] [] outputReverse) with
            firstScalar := fun _ => [] }
          inner.initialState emptyInnerStacks))
      (scalarCleanupTime first) := by
  let base :=
    FirstStorage.contents
      (initialContents []) first [] [] outputReverse
  have flag :=
    clearFirstScalar_evalsInTime
      base initialOuterState .flagCount
      first.flagCount.reverse
      inner.initialState emptyInnerStacks
  have vertex :=
    clearFirstScalar_evalsInTime
      { base with
        firstScalar := scalarAfterFlag first }
      { initialOuterState with buffer := none }
      .vertexCount first.vertexCount.reverse
      inner.initialState emptyInnerStacks
  simp only [scalarAfterFlag_restoreVertex] at vertex
  have boundary :=
    clearFirstScalar_evalsInTime
      { base with
        firstScalar := scalarAfterVertex first }
      { initialOuterState with buffer := none }
      .boundaryCount first.boundaryCount.reverse
      inner.initialState emptyInnerStacks
  simp only [scalarAfterVertex_restoreBoundary] at boundary
  have circles :=
    clearFirstScalar_evalsInTime
      { base with
        firstScalar := scalarAfterBoundary first }
      { initialOuterState with buffer := none }
      .circles first.circles.reverse
      inner.initialState emptyInnerStacks
  simp only [scalarAfterBoundary_restoreCircles] at circles
  simp only [base, FirstStorage.contents, scalarAfterFlag, scalarAfterVertex,
    scalarAfterBoundary, afterScalarClear, initialContents] at flag vertex boundary circles
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      flag
      vertex
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      boundary
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      circles
  simpa [base, scalarCleanupTime,
    FirstStorage.contents, initialContents,
    FirstStorage.scalarWord,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

def clearAllLists_evalsInTime
    (first : RecordWords)
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.clearFirstList (.row .attach)))
        { initialOuterState with buffer := none }
        { (FirstStorage.contents
            (initialContents []) first
            [] [] outputReverse) with
          firstScalar := fun _ => [] }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl .emitOutput)
          { initialOuterState with buffer := none }
          { (initialContents []) with
            outputReverse := outputReverse }
          inner.initialState emptyInnerStacks))
      (listCleanupTime first) := by
  let base :=
    { (FirstStorage.contents
        (initialContents []) first
        [] [] outputReverse) with
      firstScalar := fun _ => [] }
  have attach :=
    clearFirstList_evalsInTime
      base
      { initialOuterState with buffer := none }
      (.row .attach)
      (FirstStorage.listWord
        first (.row .attach)).reverse
      inner.initialState emptyInnerStacks
  have pairing :=
    clearFirstList_evalsInTime
      { base with firstList := listAfterAttach first }
      { initialOuterState with buffer := none }
      (.row .pairing)
      (FirstStorage.listWord
        first (.row .pairing)).reverse
      inner.initialState emptyInnerStacks
  simp only [listAfterAttach_restorePairing] at pairing
  have arity :=
    clearFirstList_evalsInTime
      { base with firstList := listAfterPairing first }
      { initialOuterState with buffer := none }
      (.row .arity)
      (FirstStorage.listWord
        first (.row .arity)).reverse
      inner.initialState emptyInnerStacks
  simp only [listAfterPairing_restoreArity] at arity
  have boundary :=
    clearFirstList_evalsInTime
      { base with
        firstList := listAfterArity first }
      { initialOuterState with buffer := none }
      (.row .boundaryFlag)
      (FirstStorage.listWord
        first (.row .boundaryFlag)).reverse
      inner.initialState emptyInnerStacks
  simp only [listAfterArity_restoreBoundaryFlag] at boundary
  have port :=
    clearFirstList_evalsInTime
      { base with
        firstList := listAfterBoundaryFlag first }
      { initialOuterState with buffer := none }
      .portFlag
      (FirstStorage.listWord
        first .portFlag).reverse
      inner.initialState emptyInnerStacks
  simp only [listAfterBoundaryFlag_restorePort] at port
  simp only [base, FirstStorage.contents, FirstStorage.listStacks_update] at attach
  simp only [base, FirstStorage.contents, FirstStorage.listWord, listAfterAttach,
    listAfterPairing, listAfterArity, listAfterBoundaryFlag, afterFirstListClear,
    initialContents] at attach pairing arity boundary port
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      attach
      pairing
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      arity
  have firstFour :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      boundary
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstFour
      port
  simpa [base, listCleanupTime, FirstStorage.listWord,
    FirstStorage.contents, initialContents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Final output reversal -/

theorem step_emitOutput_cons
    (outerState : OuterState)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg (.inl .emitOutput)
          outerState
          { (initialContents []) with
            outputReverse := bit :: remaining
            output := output }
          inner.initialState emptyInnerStacks) =
      some
        (cfg (.inl .emitOutput)
          { outerState with buffer := some bit }
          { (initialContents []) with
            outputReverse := remaining
            output := bit :: output }
          inner.initialState emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, emitOutputStatement,
    storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

theorem step_emitOutput_nil
    (outerState : OuterState)
    (output : List Bool) :
    machine.step
        (cfg (.inl .emitOutput)
          outerState
          { (initialContents []) with
            outputReverse := []
            output := output }
          inner.initialState emptyInnerStacks) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, cfg,
    TM2Subroutine.program, outerProgram,
    emitOutputStatement, storeOuter,
    resetControls, initialContents]
  rw [recordStacks_update_outer]
  congr 2
  funext stack
  rcases stack with stack | stack
  · cases stack <;> rfl
  · simp [emptyInnerStacks]

def emitOutput_evalsInTime
    (outerState : OuterState)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .emitOutput)
        outerState
        { (initialContents []) with
          outputReverse := stored
          output := output }
        inner.initialState emptyInnerStacks)
      (some
        (Turing.haltList machine
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing outerState output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emitOutput_nil outerState output))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_emitOutput_cons outerState bit
            stored output)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

def finishTime
    (first : RecordWords)
    (stored : List Bool) : ℕ :=
  scalarCleanupTime first +
    listCleanupTime first +
    (stored.length + 1)

def finish_evalsInTime
    (first : RecordWords)
    (stored : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.clearFirstScalar .flagCount))
        initialOuterState
        (FirstStorage.contents
          (initialContents []) first
          [] [] stored)
        inner.initialState emptyInnerStacks)
      (some
        (Turing.haltList machine stored.reverse))
      (finishTime first stored) := by
  have scalars :=
    clearAllScalars_evalsInTime first stored
  have lists :=
    clearAllLists_evalsInTime first stored
  have output :=
    emitOutput_evalsInTime
      { initialOuterState with buffer := none }
      stored []
  simp only [initialContents, List.append_nil] at scalars lists output
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ scalars lists
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      output
  simpa [finishTime, initialContents, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
