module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Machine

/-!
# Local transition audit for the disjoint-union record router

This module proves the caller-stack projection and update interface, the
standard initial configuration, and the product-parser one-step equations.
No recursive run, imported client theorem, or polynomial inequality occurs
here.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

local instance localInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Caller-stack projections and updates -/

@[simp]
theorem callerStacks_input
    (contents : OuterContents) :
    callerStacks contents .input = contents.input :=
  rfl

@[simp]
theorem callerStacks_firstComponentReverse
    (contents : OuterContents) :
    callerStacks contents .firstComponentReverse =
      contents.firstComponentReverse :=
  rfl

@[simp]
theorem callerStacks_firstComponent
    (contents : OuterContents) :
    callerStacks contents .firstComponent =
      contents.firstComponent :=
  rfl

@[simp]
theorem callerStacks_firstScalar
    (contents : OuterContents)
    (field : ScalarField) :
    callerStacks contents (.firstScalar field) =
      contents.firstScalar field :=
  rfl

@[simp]
theorem callerStacks_firstList
    (contents : OuterContents)
    (field : FirstListField) :
    callerStacks contents (.firstList field) =
      contents.firstList field :=
  rfl

@[simp]
theorem callerStacks_retainScratch
    (contents : OuterContents) :
    callerStacks contents .retainScratch =
      contents.retainScratch :=
  rfl

@[simp]
theorem callerStacks_fieldReverse
    (contents : OuterContents) :
    callerStacks contents .fieldReverse =
      contents.fieldReverse :=
  rfl

@[simp]
theorem callerStacks_outputReverse
    (contents : OuterContents) :
    callerStacks contents .outputReverse =
      contents.outputReverse :=
  rfl

@[simp]
theorem callerStacks_output
    (contents : OuterContents) :
    callerStacks contents .output = contents.output :=
  rfl

@[simp]
theorem callerStacks_set
    (contents : OuterContents)
    (stack : OuterStack)
    (replacement : List Bool) :
    callerStacks (contents.set stack replacement) =
      Function.update
        (callerStacks contents) stack replacement := by
  cases stack with
  | input =>
      funext target
      cases target <;>
        simp [OuterContents.set, callerStacks]
  | firstComponentReverse =>
      funext target
      cases target <;>
        simp [OuterContents.set, callerStacks]
  | firstComponent =>
      funext target
      cases target <;>
        simp [OuterContents.set, callerStacks]
  | firstScalar field =>
      funext target
      cases target with
      | firstScalar target =>
          by_cases h : target = field
          · subst target
            simp [OuterContents.set, callerStacks]
          · simp [OuterContents.set, callerStacks, h]
      | input | firstComponentReverse | firstComponent |
          firstList | retainScratch | fieldReverse |
          outputReverse | output =>
          simp [OuterContents.set, callerStacks]
  | firstList field =>
      funext target
      cases target with
      | firstList target =>
          by_cases h : target = field
          · subst target
            simp [OuterContents.set, callerStacks]
          · simp [OuterContents.set, callerStacks, h]
      | input | firstComponentReverse | firstComponent |
          firstScalar | retainScratch | fieldReverse |
          outputReverse | output =>
          simp [OuterContents.set, callerStacks]
  | retainScratch =>
      funext target
      cases target <;>
        simp [OuterContents.set, callerStacks]
  | fieldReverse =>
      funext target
      cases target <;>
        simp [OuterContents.set, callerStacks]
  | outputReverse =>
      funext target
      cases target <;>
        simp [OuterContents.set, callerStacks]
  | output =>
      funext target
      cases target <;>
        simp [OuterContents.set, callerStacks]

@[simp]
theorem recordStacks_outer
    (contents : OuterContents)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (stack : OuterStack) :
    recordStacks contents innerStacks (.inl stack) =
      callerStacks contents stack :=
  rfl

@[simp]
theorem recordStacks_inner
    (contents : OuterContents)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (stack : inner.K) :
    recordStacks contents innerStacks (.inr stack) =
      innerStacks stack :=
  rfl

@[simp]
theorem recordStacks_update_outer
    (contents : OuterContents)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (stack : OuterStack)
    (replacement : List Bool) :
    Function.update
        (recordStacks contents innerStacks)
        (.inl stack) replacement =
      recordStacks
        (contents.set stack replacement)
        innerStacks := by
  rw [recordStacks_eq_liftStacks,
    recordStacks_eq_liftStacks]
  rw [← TM2Subroutine.liftStacks_update_outer]
  rw [callerStacks_set]

@[simp]
theorem recordStacks_update_inner
    (contents : OuterContents)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (stack : inner.K)
    (replacement : List (inner.Γ stack)) :
    Function.update
        (recordStacks contents innerStacks)
        (.inr stack) replacement =
      recordStacks contents
        (Function.update innerStacks
          stack replacement) := by
  rw [recordStacks_eq_liftStacks]
  rw [← TM2Subroutine.liftStacks_update_inner]
  exact
    (recordStacks_eq_liftStacks contents
      (Function.update innerStacks
        stack replacement)).symm

/-! ## Standard entry -/

/-- The standard machine entry is the explicit caller configuration with
all private stacks empty. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg (.inl .splitFirstToken)
        initialOuterState
        (initialContents word)
        inner.initialState emptyInnerStacks := by
  unfold Turing.initList cfg initialContents
    emptyInnerStacks
  congr 1
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [recordStacks, callerStacks]
  | inr stack =>
      simp [recordStacks]

/-! ## Public product-frame steps -/

/-- A leading zero announces one first-component payload bit. -/
theorem step_splitFirstToken_payload
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .splitFirstToken)
          outerState
          { contents with
            input := false :: bit :: remaining }
          innerState innerStacks) =
      some
        (cfg (.inl .splitFirstPayload)
          { outerState with buffer := some false }
          { contents with
            input := bit :: remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, splitFirstTokenStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- The product delimiter ends the first-component scan. -/
theorem step_splitFirstToken_delimiter
    (contents : OuterContents)
    (outerState : OuterState)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .splitFirstToken)
          outerState
          { contents with
            input := true :: remaining }
          innerState innerStacks) =
      some
        (cfg (.inl .restoreFirst)
          { outerState with buffer := some true }
          { contents with input := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, splitFirstTokenStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- One first-component payload bit is retained in reverse order. -/
theorem step_splitFirstPayload
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining reverse : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .splitFirstPayload)
          outerState
          { contents with
            input := bit :: remaining
            firstComponentReverse := reverse }
          innerState innerStacks) =
      some
        (cfg (.inl .splitFirstToken)
          { outerState with buffer := some bit }
          { contents with
            input := remaining
            firstComponentReverse := bit :: reverse }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, splitFirstPayloadStatement,
    storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- One retained bit is restored to the first-component input stack. -/
theorem step_restoreFirst_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .restoreFirst)
          outerState
          { contents with
            firstComponentReverse := bit :: remaining
            firstComponent := restored }
          innerState innerStacks) =
      some
        (cfg (.inl .restoreFirst)
          { outerState with buffer := some bit }
          { contents with
            firstComponentReverse := remaining
            firstComponent := bit :: restored }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreFirstStatement,
    storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  rfl

/-- Exhausting first-component reversal storage starts the first scalar
field. -/
theorem step_restoreFirst_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .restoreFirst)
          outerState
          { contents with
            firstComponentReverse := []
            firstComponent := restored }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readFirstScalar .flagCount .token))
          { outerState with buffer := none }
          { contents with
            firstComponentReverse := []
            firstComponent := restored }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreFirstStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-! ## First-record scalar steps -/

/-- An outer payload carrying inner token bit `0` starts one raw scalar
payload bit. -/
theorem step_firstScalar_token_payload
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readFirstScalar field .token))
          outerState
          { contents with
            firstComponent :=
              false :: false :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readFirstScalar field .payload))
          { outerState with buffer := some false }
          { contents with firstComponent := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readFirstScalarStatement,
    afterFirstScalarBit, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- The next outer payload supplies and retains one raw scalar bit. -/
theorem step_firstScalar_payload
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bit : Bool)
    (remaining stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readFirstScalar field .payload))
          outerState
          { contents with
            firstComponent :=
              false :: bit :: remaining
            firstScalar :=
              Function.update contents.firstScalar
                field stored }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readFirstScalar field .token))
          { outerState with buffer := some bit }
          { contents with
            firstComponent := remaining
            firstScalar :=
              Function.update contents.firstScalar
                field (bit :: stored) }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readFirstScalarStatement,
    afterFirstScalarBit, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- An outer payload carrying inner token bit `1` starts an inner control
token. -/
theorem step_firstScalar_token_control
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readFirstScalar field .token))
          outerState
          { contents with
            firstComponent :=
              false :: true :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readFirstScalar field .control))
          { outerState with buffer := some true }
          { contents with firstComponent := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readFirstScalarStatement,
    afterFirstScalarBit, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- The inner separator `10` returns to payload-token scanning. -/
theorem step_firstScalar_control_separator
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readFirstScalar field .control))
          outerState
          { contents with
            firstComponent :=
              false :: false :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readFirstScalar field .token))
          { outerState with buffer := some false }
          { contents with firstComponent := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readFirstScalarStatement,
    afterFirstScalarBit, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- The inner finish token `11` completes the singleton-row parser. -/
theorem step_firstScalar_control_finish
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readFirstScalar field .control))
          outerState
          { contents with
            firstComponent :=
              false :: true :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readFirstScalar field .done))
          { outerState with buffer := some true }
          { contents with firstComponent := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readFirstScalarStatement,
    afterFirstScalarBit, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- The outer field separator advances to the next first-record field. -/
theorem step_firstScalar_outer_separator
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readFirstScalar field .done))
          outerState
          { contents with
            firstComponent :=
              true :: false :: remaining }
          innerState innerStacks) =
      some
        (cfg (.inl (afterFirstScalar field))
          { outerState with buffer := some false }
          { contents with firstComponent := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readFirstScalarStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-! ## First-record row and port steps -/

/-- One outer row-payload token is retained in reverse order. -/
theorem step_firstRow_payload
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (bit : Bool)
    (remaining stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.readFirstRow field))
          outerState
          { contents with
            firstComponent :=
              false :: bit :: remaining
            firstList :=
              Function.update contents.firstList
                (.row field) stored }
          innerState innerStacks) =
      some
        (cfg (.inl (.readFirstRow field))
          { outerState with buffer := some bit }
          { contents with
            firstComponent := remaining
            firstList :=
              Function.update contents.firstList
                (.row field) (bit :: stored) }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readFirstRowStatement,
    storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- The outer row separator advances to the next first-record field. -/
theorem step_firstRow_separator
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.readFirstRow field))
          outerState
          { contents with
            firstComponent :=
              true :: false :: remaining }
          innerState innerStacks) =
      some
        (cfg (.inl (afterFirstRow field))
          { outerState with buffer := some false }
          { contents with firstComponent := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readFirstRowStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- One first port-table bit is retained in reverse order. -/
theorem step_firstPort_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .readFirstPort)
          outerState
          { contents with
            firstComponent := bit :: remaining
            firstList :=
              Function.update contents.firstList
                .portFlag stored }
          innerState innerStacks) =
      some
        (cfg (.inl .readFirstPort)
          { outerState with buffer := some bit }
          { contents with
            firstComponent := remaining
            firstList :=
              Function.update contents.firstList
                .portFlag (bit :: stored) }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readFirstPortStatement,
    storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Exhausting the first component starts the second record's flag-count
field. -/
theorem step_firstPort_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .readFirstPort)
          outerState
          { contents with firstComponent := [] }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readSecondScalar .flagCount .token))
          { outerState with buffer := none }
          { contents with firstComponent := [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readFirstPortStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-! ## Second-record scalar steps -/

theorem step_secondScalar_token_payload
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readSecondScalar field .token))
          outerState
          { contents with
            input := false :: false :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readSecondScalar field .payload))
          { outerState with buffer := some false }
          { contents with input := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readSecondScalarStatement,
    afterSecondScalarBit, storeOuter]
  rw [recordStacks_update_outer]
  rfl

theorem step_secondScalar_payload
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bit : Bool)
    (remaining stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readSecondScalar field .payload))
          outerState
          { contents with
            input := false :: bit :: remaining
            fieldReverse := stored }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readSecondScalar field .token))
          { outerState with buffer := some bit }
          { contents with
            input := remaining
            fieldReverse := bit :: stored }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readSecondScalarStatement,
    afterSecondScalarBit, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  rfl

theorem step_secondScalar_token_control
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readSecondScalar field .token))
          outerState
          { contents with
            input := false :: true :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readSecondScalar field .control))
          { outerState with buffer := some true }
          { contents with input := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readSecondScalarStatement,
    afterSecondScalarBit, storeOuter]
  rw [recordStacks_update_outer]
  rfl

theorem step_secondScalar_control_separator
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readSecondScalar field .control))
          outerState
          { contents with
            input := false :: false :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readSecondScalar field .token))
          { outerState with buffer := some false }
          { contents with input := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readSecondScalarStatement,
    afterSecondScalarBit, storeOuter]
  rw [recordStacks_update_outer]
  rfl

theorem step_secondScalar_control_finish
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readSecondScalar field .control))
          outerState
          { contents with
            input := false :: true :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.readSecondScalar field .done))
          { outerState with buffer := some true }
          { contents with input := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readSecondScalarStatement,
    afterSecondScalarBit, storeOuter]
  rw [recordStacks_update_outer]
  rfl

theorem step_secondScalar_outer_separator
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.readSecondScalar field .done))
          outerState
          { contents with
            input := true :: false :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl (.moveField (.sum field)))
          { outerState with buffer := some false }
          { contents with input := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readSecondScalarStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-! ## Second-record row and port steps -/

/-- One outer second-row payload token is retained on the common reverse
work stack. -/
theorem step_secondRow_payload
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (bit : Bool)
    (remaining stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.readSecondRow field))
          outerState
          { contents with
            input := false :: bit :: remaining
            fieldReverse := stored }
          innerState innerStacks) =
      some
        (cfg (.inl (.readSecondRow field))
          { outerState with buffer := some bit }
          { contents with
            input := remaining
            fieldReverse := bit :: stored }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readSecondRowStatement,
    storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- The outer second-row separator enters that row's selected transform or
append action. -/
theorem step_secondRow_separator
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.readSecondRow field))
          outerState
          { contents with
            input := true :: false :: remaining }
          innerState innerStacks) =
      some
        (cfg (.inl (afterSecondRowRead field))
          { outerState with buffer := some false }
          { contents with input := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readSecondRowStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- One bit of the complete second port-table tail is retained on the
common reverse work stack. -/
theorem step_secondPort_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .readSecondPort)
          outerState
          { contents with
            input := bit :: remaining
            fieldReverse := stored }
          innerState innerStacks) =
      some
        (cfg (.inl .readSecondPort)
          { outerState with buffer := some bit }
          { contents with
            input := remaining
            fieldReverse := bit :: stored }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readSecondPortStatement,
    storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Exhausting the public input enters the nested table-offset action. -/
theorem step_secondPort_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .readSecondPort)
          outerState
          { contents with input := [] }
          innerState innerStacks) =
      some
        (cfg (.inl (.moveField .offsetTable))
          { outerState with buffer := none }
          { contents with input := [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, readSecondPortStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-! ## Common client return step -/

/-- The common subroutine return address dispatches from the selected
caller action without changing any stack. -/
theorem step_returnDispatch
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .returnDispatch)
          outerState contents innerState innerStacks) =
      some
        (cfg
          (.inl (.collect outerState.action))
          outerState contents innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram]
  rfl

/-! ## Scalar-client input preparation steps -/

/-- Restore one reversed second scalar bit onto the scalar client's input
stack. -/
theorem step_moveScalar_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bit : Bool)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ scalarInputStack)) :
    machine.step
        (cfg
          (.inl (.moveField (.sum field)))
          outerState
          { contents with
            fieldReverse := bit :: remaining }
          innerState
          (Function.update innerStacks
            scalarInputStack clientBits)) =
      some
        (cfg
          (.inl (.moveField (.sum field)))
          { outerState with buffer := some bit }
          { contents with fieldReverse := remaining }
          innerState
          (Function.update innerStacks
            scalarInputStack
            (scalarAux.inputAlphabet.invFun bit ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    pushClientBit, clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- Exhausting the reversed second scalar selects its field action. -/
theorem step_moveScalar_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.moveField (.sum field)))
          outerState
          { contents with fieldReverse := [] }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.beginSimplePrefix (.sum field)))
          { buffer := none, action := .sum field }
          { contents with fieldReverse := [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    clientOfAction, selectAction, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- Prefix the product delimiter above the restored second scalar. -/
theorem step_beginScalarPrefix
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ scalarInputStack)) :
    machine.step
        (cfg
          (.inl
            (.beginSimplePrefix (.sum field)))
          outerState contents innerState
          (Function.update innerStacks
            scalarInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix (.sum field)))
          outerState contents innerState
          (Function.update innerStacks
            scalarInputStack
            (scalarAux.inputAlphabet.invFun true ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, beginSimplePrefixStatement,
    pushClientBit, clientOfAction]
  rw [recordStacks_update_inner]
  simp
  rfl

/-- Prefix one retained first-scalar bit and copy it to restoration
scratch. -/
theorem step_buildScalarPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bit : Bool)
    (remaining scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ scalarInputStack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix (.sum field)))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field (bit :: remaining)
            retainScratch := scratch }
          innerState
          (Function.update innerStacks
            scalarInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix (.sum field)))
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field remaining
            retainScratch := bit :: scratch }
          innerState
          (Function.update innerStacks
            scalarInputStack
            (scalarAux.inputAlphabet.invFun false ::
              scalarAux.inputAlphabet.invFun bit ::
                clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildSimplePrefixStatement,
    simpleSourceStack, pushClientBit,
    clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- Exhausting the retained first scalar begins its restoration pass. -/
theorem step_buildScalarPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix (.sum field)))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field []
            retainScratch := scratch }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix (.sum field)))
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field []
            retainScratch := scratch }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildSimplePrefixStatement,
    simpleSourceStack, storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Restore one retained first-scalar bit from scratch. -/
theorem step_restoreScalarPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bit : Bool)
    (remaining restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix (.sum field)))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field restored
            retainScratch := bit :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix (.sum field)))
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field (bit :: restored)
            retainScratch := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreSimplePrefixStatement,
    simpleSourceStack, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Exhausting restoration scratch enters the scalar-addition leaf with
fresh inner finite control. -/
theorem step_restoreScalarPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix (.sum field)))
          outerState
          { contents with retainScratch := [] }
          innerState innerStacks) =
      some
        (cfg (.inr scalarMainLabel)
          { outerState with buffer := none }
          { contents with retainScratch := [] }
          inner.initialState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreSimplePrefixStatement,
    simpleSourceStack, clientOfAction,
    clientMainLabel, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-! ## Flat-row-append input preparation steps -/

/-- Restore one reversed second-row encoding bit onto the row-append
client's input stack. -/
theorem step_moveRowAppend_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (bit : Bool)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ rowAppendInputStack)) :
    machine.step
        (cfg
          (.inl (.moveField (.appendRow field)))
          outerState
          { contents with
            fieldReverse := bit :: remaining }
          innerState
          (Function.update innerStacks
            rowAppendInputStack clientBits)) =
      some
        (cfg
          (.inl (.moveField (.appendRow field)))
          { outerState with buffer := some bit }
          { contents with fieldReverse := remaining }
          innerState
          (Function.update innerStacks
            rowAppendInputStack
            (rowAppendAux.inputAlphabet.invFun bit ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    pushClientBit, clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- Exhausting the reversed second row selects its append action. -/
theorem step_moveRowAppend_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.moveField (.appendRow field)))
          outerState
          { contents with fieldReverse := [] }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.beginSimplePrefix (.appendRow field)))
          { buffer := none,
            action := .appendRow field }
          { contents with fieldReverse := [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    clientOfAction, selectAction, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- Prefix the product delimiter above the restored second row. -/
theorem step_beginRowAppendPrefix
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ rowAppendInputStack)) :
    machine.step
        (cfg
          (.inl
            (.beginSimplePrefix (.appendRow field)))
          outerState contents innerState
          (Function.update innerStacks
            rowAppendInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix (.appendRow field)))
          outerState contents innerState
          (Function.update innerStacks
            rowAppendInputStack
            (rowAppendAux.inputAlphabet.invFun true ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, beginSimplePrefixStatement,
    pushClientBit, clientOfAction]
  rw [recordStacks_update_inner]
  simp
  rfl

/-- Prefix one retained first-row encoding bit and copy it to restoration
scratch. -/
theorem step_buildRowAppendPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (bit : Bool)
    (remaining scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ rowAppendInputStack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix (.appendRow field)))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                (.row field) (bit :: remaining)
            retainScratch := scratch }
          innerState
          (Function.update innerStacks
            rowAppendInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix (.appendRow field)))
          { outerState with buffer := some bit }
          { contents with
            firstList :=
              Function.update contents.firstList
                (.row field) remaining
            retainScratch := bit :: scratch }
          innerState
          (Function.update innerStacks
            rowAppendInputStack
            (rowAppendAux.inputAlphabet.invFun false ::
              rowAppendAux.inputAlphabet.invFun bit ::
                clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildSimplePrefixStatement,
    simpleSourceStack, pushClientBit,
    clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- Exhausting the retained first row begins its restoration pass. -/
theorem step_buildRowAppendPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix (.appendRow field)))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                (.row field) []
            retainScratch := scratch }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix (.appendRow field)))
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                (.row field) []
            retainScratch := scratch }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildSimplePrefixStatement,
    simpleSourceStack, storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Restore one retained first-row encoding bit from scratch. -/
theorem step_restoreRowAppendPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (bit : Bool)
    (remaining restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix (.appendRow field)))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                (.row field) restored
            retainScratch := bit :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix (.appendRow field)))
          { outerState with buffer := some bit }
          { contents with
            firstList :=
              Function.update contents.firstList
                (.row field) (bit :: restored)
            retainScratch := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreSimplePrefixStatement,
    simpleSourceStack, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Exhausting restoration scratch enters the row-append leaf with fresh
inner finite control. -/
theorem step_restoreRowAppendPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix (.appendRow field)))
          outerState
          { contents with retainScratch := [] }
          innerState innerStacks) =
      some
        (cfg (.inr rowAppendMainLabel)
          { outerState with buffer := none }
          { contents with retainScratch := [] }
          inner.initialState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreSimplePrefixStatement,
    simpleSourceStack, clientOfAction,
    clientMainLabel, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-! ## Flat-row-offset input preparation steps -/

/-- Restore one reversed second-row encoding bit onto the row-offset
client's input stack. -/
theorem step_moveRowOffset_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (bit : Bool)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ rowOffsetInputStack)) :
    machine.step
        (cfg
          (.inl (.moveField (.offsetRow field)))
          outerState
          { contents with
            fieldReverse := bit :: remaining }
          innerState
          (Function.update innerStacks
            rowOffsetInputStack clientBits)) =
      some
        (cfg
          (.inl (.moveField (.offsetRow field)))
          { outerState with buffer := some bit }
          { contents with fieldReverse := remaining }
          innerState
          (Function.update innerStacks
            rowOffsetInputStack
            (rowOffsetAux.inputAlphabet.invFun bit ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    pushClientBit, clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- Exhausting the reversed second row selects its offset action. -/
theorem step_moveRowOffset_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.moveField (.offsetRow field)))
          outerState
          { contents with fieldReverse := [] }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.beginSimplePrefix
              (.offsetRow field)))
          { buffer := none,
            action := .offsetRow field }
          { contents with fieldReverse := [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    clientOfAction, selectAction, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- Prefix the product delimiter above the restored second row. -/
theorem step_beginRowOffsetPrefix
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ rowOffsetInputStack)) :
    machine.step
        (cfg
          (.inl
            (.beginSimplePrefix
              (.offsetRow field)))
          outerState contents innerState
          (Function.update innerStacks
            rowOffsetInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix
              (.offsetRow field)))
          outerState contents innerState
          (Function.update innerStacks
            rowOffsetInputStack
            (rowOffsetAux.inputAlphabet.invFun true ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, beginSimplePrefixStatement,
    pushClientBit, clientOfAction]
  rw [recordStacks_update_inner]
  simp
  rfl

/-- Prefix one retained flag-offset bit and copy it to restoration
scratch. -/
theorem step_buildRowOffsetPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (bit : Bool)
    (remaining scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ rowOffsetInputStack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix
              (.offsetRow field)))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount (bit :: remaining)
            retainScratch := scratch }
          innerState
          (Function.update innerStacks
            rowOffsetInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix
              (.offsetRow field)))
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount remaining
            retainScratch := bit :: scratch }
          innerState
          (Function.update innerStacks
            rowOffsetInputStack
            (rowOffsetAux.inputAlphabet.invFun false ::
              rowOffsetAux.inputAlphabet.invFun bit ::
                clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildSimplePrefixStatement,
    simpleSourceStack, pushClientBit,
    clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- Exhausting the retained flag offset begins its restoration pass. -/
theorem step_buildRowOffsetPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix
              (.offsetRow field)))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount []
            retainScratch := scratch }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix
              (.offsetRow field)))
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount []
            retainScratch := scratch }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildSimplePrefixStatement,
    simpleSourceStack, storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Restore one retained flag-offset bit from scratch. -/
theorem step_restoreRowOffsetPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (bit : Bool)
    (remaining restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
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
            retainScratch := bit :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix
              (.offsetRow field)))
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount (bit :: restored)
            retainScratch := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreSimplePrefixStatement,
    simpleSourceStack, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Exhausting restoration scratch enters the row-offset leaf with fresh
inner finite control. -/
theorem step_restoreRowOffsetPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix
              (.offsetRow field)))
          outerState
          { contents with retainScratch := [] }
          innerState innerStacks) =
      some
        (cfg (.inr rowOffsetMainLabel)
          { outerState with buffer := none }
          { contents with retainScratch := [] }
          inner.initialState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreSimplePrefixStatement,
    simpleSourceStack, clientOfAction,
    clientMainLabel, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-! ## Attachment-row-shift input preparation steps -/

/-- Restore one reversed second attachment-row encoding bit onto the
attachment-shift client's input stack. -/
theorem step_moveAttachmentShift_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ attachmentShiftInputStack)) :
    machine.step
        (cfg
          (.inl (.moveField .shiftAttachment))
          outerState
          { contents with
            fieldReverse := bit :: remaining }
          innerState
          (Function.update innerStacks
            attachmentShiftInputStack clientBits)) =
      some
        (cfg
          (.inl (.moveField .shiftAttachment))
          { outerState with buffer := some bit }
          { contents with fieldReverse := remaining }
          innerState
          (Function.update innerStacks
            attachmentShiftInputStack
            (attachmentShiftAux.inputAlphabet.invFun bit ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    pushClientBit, clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- Exhausting the reversed second attachment row selects its shift
action. -/
theorem step_moveAttachmentShift_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.moveField .shiftAttachment))
          outerState
          { contents with fieldReverse := [] }
          innerState innerStacks) =
      some
        (cfg (.inl .beginAttachmentPrefix)
          { buffer := none,
            action := .shiftAttachment }
          { contents with fieldReverse := [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    clientOfAction, selectAction, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- Prefix the outer product delimiter above the restored second
attachment row. -/
theorem step_beginAttachmentPrefix
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ attachmentShiftInputStack)) :
    machine.step
        (cfg (.inl .beginAttachmentPrefix)
          outerState contents innerState
          (Function.update innerStacks
            attachmentShiftInputStack clientBits)) =
      some
        (cfg (.inl .buildAttachmentBoundary)
          outerState contents innerState
          (Function.update innerStacks
            attachmentShiftInputStack
            (attachmentShiftAux.inputAlphabet.invFun true ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, beginAttachmentPrefixStatement,
    pushClientBit]
  rw [recordStacks_update_inner]
  simp
  rfl

/-- Prefix one retained boundary-count bit through the outer product frame
and copy it to restoration scratch. -/
theorem step_buildAttachmentBoundary_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ attachmentShiftInputStack)) :
    machine.step
        (cfg (.inl .buildAttachmentBoundary)
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .boundaryCount (bit :: remaining)
            retainScratch := scratch }
          innerState
          (Function.update innerStacks
            attachmentShiftInputStack clientBits)) =
      some
        (cfg (.inl .buildAttachmentBoundary)
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .boundaryCount remaining
            retainScratch := bit :: scratch }
          innerState
          (Function.update innerStacks
            attachmentShiftInputStack
            (attachmentShiftAux.inputAlphabet.invFun false ::
              attachmentShiftAux.inputAlphabet.invFun bit ::
                clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildAttachmentBoundaryStatement,
    pushClientBit, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- Exhausting the retained boundary-count word begins its restoration
pass. -/
theorem step_buildAttachmentBoundary_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .buildAttachmentBoundary)
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .boundaryCount []
            retainScratch := scratch }
          innerState innerStacks) =
      some
        (cfg (.inl .restoreAttachmentBoundary)
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .boundaryCount []
            retainScratch := scratch }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildAttachmentBoundaryStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Restore one retained boundary-count bit from scratch. -/
theorem step_restoreAttachmentBoundary_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .restoreAttachmentBoundary)
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .boundaryCount restored
            retainScratch := bit :: remaining }
          innerState innerStacks) =
      some
        (cfg (.inl .restoreAttachmentBoundary)
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .boundaryCount (bit :: restored)
            retainScratch := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreAttachmentBoundaryStatement,
    storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Exhausting boundary restoration prefixes the framed inner-product
delimiter and starts the vertex-count pass. -/
theorem step_restoreAttachmentBoundary_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ attachmentShiftInputStack)) :
    machine.step
        (cfg (.inl .restoreAttachmentBoundary)
          outerState
          { contents with retainScratch := [] }
          innerState
          (Function.update innerStacks
            attachmentShiftInputStack clientBits)) =
      some
        (cfg (.inl .buildAttachmentVertex)
          { outerState with buffer := none }
          { contents with retainScratch := [] }
          innerState
          (Function.update innerStacks
            attachmentShiftInputStack
            (attachmentShiftAux.inputAlphabet.invFun false ::
              attachmentShiftAux.inputAlphabet.invFun true ::
                clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreAttachmentBoundaryStatement,
    pushClientBit, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- Prefix one retained vertex-count bit through both product frames and
copy it to restoration scratch. -/
theorem step_buildAttachmentVertex_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ attachmentShiftInputStack)) :
    machine.step
        (cfg (.inl .buildAttachmentVertex)
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .vertexCount (bit :: remaining)
            retainScratch := scratch }
          innerState
          (Function.update innerStacks
            attachmentShiftInputStack clientBits)) =
      some
        (cfg (.inl .buildAttachmentVertex)
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .vertexCount remaining
            retainScratch := bit :: scratch }
          innerState
          (Function.update innerStacks
            attachmentShiftInputStack
            (attachmentShiftAux.inputAlphabet.invFun false ::
              attachmentShiftAux.inputAlphabet.invFun false ::
              attachmentShiftAux.inputAlphabet.invFun false ::
              attachmentShiftAux.inputAlphabet.invFun bit ::
                clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildAttachmentVertexStatement,
    pushClientBit, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- Exhausting the retained vertex-count word begins its restoration
pass. -/
theorem step_buildAttachmentVertex_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .buildAttachmentVertex)
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .vertexCount []
            retainScratch := scratch }
          innerState innerStacks) =
      some
        (cfg (.inl .restoreAttachmentVertex)
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .vertexCount []
            retainScratch := scratch }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildAttachmentVertexStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Restore one retained vertex-count bit from scratch. -/
theorem step_restoreAttachmentVertex_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .restoreAttachmentVertex)
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .vertexCount restored
            retainScratch := bit :: remaining }
          innerState innerStacks) =
      some
        (cfg (.inl .restoreAttachmentVertex)
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .vertexCount (bit :: restored)
            retainScratch := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreAttachmentVertexStatement,
    storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Exhausting vertex restoration enters the attachment-shift leaf with
fresh inner finite control. -/
theorem step_restoreAttachmentVertex_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .restoreAttachmentVertex)
          outerState
          { contents with retainScratch := [] }
          innerState innerStacks) =
      some
        (cfg (.inr attachmentShiftMainLabel)
          { outerState with buffer := none }
          { contents with retainScratch := [] }
          inner.initialState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreAttachmentVertexStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  rfl

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
