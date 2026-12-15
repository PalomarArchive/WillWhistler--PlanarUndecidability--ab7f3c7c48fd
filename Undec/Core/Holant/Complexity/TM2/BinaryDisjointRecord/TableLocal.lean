module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Calls

/-!
# Local port-table preparation transitions

This module keeps the final table-only one-step equations separate from the
fixed-field router audit.  It covers the simple-product builders for the
nested table-offset and table-append leaves.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

local instance tableLocalInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Nested table-offset preparation -/

theorem step_moveTableOffset_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool) (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableOffsetInputStack)) :
    machine.step
        (cfg (.inl (.moveField .offsetTable))
          outerState
          { contents with
            fieldReverse := bit :: remaining }
          innerState
          (Function.update innerStacks
            tableOffsetInputStack clientBits)) =
      some
        (cfg (.inl (.moveField .offsetTable))
          { outerState with buffer := some bit }
          { contents with fieldReverse := remaining }
          innerState
          (Function.update innerStacks
            tableOffsetInputStack
            (tableOffsetAux.inputAlphabet.invFun bit ::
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

theorem step_moveTableOffset_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.moveField .offsetTable))
          outerState
          { contents with fieldReverse := [] }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.beginSimplePrefix .offsetTable))
          { buffer := none,
            action := .offsetTable }
          { contents with fieldReverse := [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    clientOfAction, selectAction, storeOuter]
  rw [recordStacks_update_outer]
  rfl

theorem step_beginTableOffsetPrefix
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableOffsetInputStack)) :
    machine.step
        (cfg
          (.inl
            (.beginSimplePrefix .offsetTable))
          outerState contents innerState
          (Function.update innerStacks
            tableOffsetInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix .offsetTable))
          outerState contents innerState
          (Function.update innerStacks
            tableOffsetInputStack
            (tableOffsetAux.inputAlphabet.invFun true ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, beginSimplePrefixStatement,
    pushClientBit, clientOfAction]
  rw [recordStacks_update_inner]
  simp
  rfl

theorem step_buildTableOffsetPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableOffsetInputStack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix .offsetTable))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount (bit :: remaining)
            retainScratch := scratch }
          innerState
          (Function.update innerStacks
            tableOffsetInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix .offsetTable))
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flagCount remaining
            retainScratch := bit :: scratch }
          innerState
          (Function.update innerStacks
            tableOffsetInputStack
            (tableOffsetAux.inputAlphabet.invFun false ::
              tableOffsetAux.inputAlphabet.invFun bit ::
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

theorem step_buildTableOffsetPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix .offsetTable))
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
            (.restoreSimplePrefix .offsetTable))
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

theorem step_restoreTableOffsetPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix .offsetTable))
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
            (.restoreSimplePrefix .offsetTable))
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

theorem step_restoreTableOffsetPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix .offsetTable))
          outerState
          { contents with retainScratch := [] }
          innerState innerStacks) =
      some
        (cfg (.inr tableOffsetMainLabel)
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

/-! ## Port-table append preparation -/

theorem step_moveTableAppend_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool) (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableAppendInputStack)) :
    machine.step
        (cfg (.inl (.moveField .appendTable))
          outerState
          { contents with
            fieldReverse := bit :: remaining }
          innerState
          (Function.update innerStacks
            tableAppendInputStack clientBits)) =
      some
        (cfg (.inl (.moveField .appendTable))
          { outerState with buffer := some bit }
          { contents with fieldReverse := remaining }
          innerState
          (Function.update innerStacks
            tableAppendInputStack
            (tableAppendAux.inputAlphabet.invFun bit ::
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

theorem step_moveTableAppend_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.moveField .appendTable))
          outerState
          { contents with fieldReverse := [] }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.beginSimplePrefix .appendTable))
          { buffer := none,
            action := .appendTable }
          { contents with fieldReverse := [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    clientOfAction, selectAction, storeOuter]
  rw [recordStacks_update_outer]
  rfl

theorem step_beginTableAppendPrefix
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableAppendInputStack)) :
    machine.step
        (cfg
          (.inl
            (.beginSimplePrefix .appendTable))
          outerState contents innerState
          (Function.update innerStacks
            tableAppendInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix .appendTable))
          outerState contents innerState
          (Function.update innerStacks
            tableAppendInputStack
            (tableAppendAux.inputAlphabet.invFun true ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, beginSimplePrefixStatement,
    pushClientBit, clientOfAction]
  rw [recordStacks_update_inner]
  simp
  rfl

theorem step_buildTableAppendPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableAppendInputStack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix .appendTable))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag (bit :: remaining)
            retainScratch := scratch }
          innerState
          (Function.update innerStacks
            tableAppendInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix .appendTable))
          { outerState with buffer := some bit }
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag remaining
            retainScratch := bit :: scratch }
          innerState
          (Function.update innerStacks
            tableAppendInputStack
            (tableAppendAux.inputAlphabet.invFun false ::
              tableAppendAux.inputAlphabet.invFun bit ::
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

theorem step_buildTableAppendPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix .appendTable))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag []
            retainScratch := scratch }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix .appendTable))
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag []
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

theorem step_restoreTableAppendPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix .appendTable))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag restored
            retainScratch := bit :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix .appendTable))
          { outerState with buffer := some bit }
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag (bit :: restored)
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

theorem step_restoreTableAppendPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix .appendTable))
          outerState
          { contents with retainScratch := [] }
          innerState innerStacks) =
      some
        (cfg (.inr tableAppendMainLabel)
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

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
