module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Local

/-!
# Exact public-product parsing for the disjoint-union router

This module proves the first complete caller phase. The self-delimiting
product frame is consumed without decoding either record, the first
component is reversed onto private storage, and a second linear pass restores
that component to physical order. The second component remains untouched on
the public input stack.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-- Scan one complete first-component product frame into reverse storage. -/
def splitFirstFrame_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (first second reverse : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .splitFirstToken)
        outerState
        { contents with
          input := productFirstFrame first ++ second
          firstComponentReverse := reverse }
        innerState innerStacks)
      (some
        (cfg (.inl .restoreFirst)
          { outerState with buffer := some true }
          { contents with
            input := second
            firstComponentReverse :=
              first.reverse ++ reverse }
          innerState innerStacks))
      (2 * first.length + 1) := by
  induction first generalizing
      outerState reverse with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_splitFirstToken_delimiter
            { contents with
              firstComponentReverse := reverse }
            outerState second innerState innerStacks))
  | cons bit first induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .splitFirstToken)
              outerState
              { contents with
                input :=
                  productFirstFrame (bit :: first) ++
                    second
                firstComponentReverse := reverse }
              innerState innerStacks)
            (some
              (cfg (.inl .splitFirstPayload)
                { outerState with buffer := some false }
                { contents with
                  input :=
                    bit ::
                      (productFirstFrame first ++ second)
                  firstComponentReverse := reverse }
                innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [productFirstFrame,
              List.append_assoc] using
              (step_splitFirstToken_payload
                { contents with
                  firstComponentReverse := reverse }
                outerState bit
                (productFirstFrame first ++ second)
                innerState innerStacks))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .splitFirstPayload)
              { outerState with buffer := some false }
              { contents with
                input :=
                  bit ::
                    (productFirstFrame first ++ second)
                firstComponentReverse := reverse }
              innerState innerStacks)
            (some
              (cfg (.inl .splitFirstToken)
                { outerState with buffer := some bit }
                { contents with
                  input :=
                    productFirstFrame first ++ second
                  firstComponentReverse :=
                    bit :: reverse }
                innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (step_splitFirstPayload contents
            { outerState with buffer := some false }
            bit (productFirstFrame first ++ second)
            reverse innerState innerStacks)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg (.inl .splitFirstToken)
            outerState
            { contents with
              input :=
                productFirstFrame (bit :: first) ++
                  second
              firstComponentReverse := reverse }
            innerState innerStacks)
          (cfg (.inl .splitFirstPayload)
            { outerState with buffer := some false }
            { contents with
              input :=
                bit ::
                  (productFirstFrame first ++ second)
              firstComponentReverse := reverse }
            innerState innerStacks)
          (some
            (cfg (.inl .splitFirstToken)
              { outerState with buffer := some bit }
              { contents with
                input :=
                  productFirstFrame first ++ second
                firstComponentReverse := bit :: reverse }
              innerState innerStacks))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (2 * first.length + 1)
          (cfg (.inl .splitFirstToken)
            outerState
            { contents with
              input :=
                productFirstFrame (bit :: first) ++
                  second
              firstComponentReverse := reverse }
            innerState innerStacks)
          (cfg (.inl .splitFirstToken)
            { outerState with buffer := some bit }
            { contents with
              input := productFirstFrame first ++ second
              firstComponentReverse := bit :: reverse }
            innerState innerStacks)
          (some
            (cfg (.inl .restoreFirst)
              { outerState with buffer := some true }
              { contents with
                input := second
                firstComponentReverse :=
                  first.reverse ++ bit :: reverse }
              innerState innerStacks))
          (by simpa using firstTwo)
          (induction
            { outerState with buffer := some bit }
            (bit :: reverse))
      convert complete using 1
      all_goals
        simp [List.reverse_cons,
          List.append_assoc]
      all_goals omega

/-- Restore one complete reverse stack to physical order on the private
first-component input stack. -/
def restoreFirst_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (reverse restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .restoreFirst)
        outerState
        { contents with
          firstComponentReverse := reverse
          firstComponent := restored }
        innerState innerStacks)
      (some
        (cfg
          (.inl
            (.readFirstScalar .flagCount .token))
          { outerState with buffer := none }
          { contents with
            firstComponentReverse := []
            firstComponent :=
              reverse.reverse ++ restored }
          innerState innerStacks))
      (reverse.length + 1) := by
  induction reverse generalizing
      outerState restored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreFirst_nil contents outerState
            restored innerState innerStacks))
  | cons bit reverse induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .restoreFirst)
              outerState
              { contents with
                firstComponentReverse := bit :: reverse
                firstComponent := restored }
              innerState innerStacks)
            (some
              (cfg (.inl .restoreFirst)
                { outerState with buffer := some bit }
                { contents with
                  firstComponentReverse := reverse
                  firstComponent := bit :: restored }
                innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (step_restoreFirst_cons contents outerState
            bit reverse restored innerState innerStacks)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (reverse.length + 1)
          (cfg (.inl .restoreFirst)
            outerState
            { contents with
              firstComponentReverse := bit :: reverse
              firstComponent := restored }
            innerState innerStacks)
          (cfg (.inl .restoreFirst)
            { outerState with buffer := some bit }
            { contents with
              firstComponentReverse := reverse
              firstComponent := bit :: restored }
            innerState innerStacks)
          (some
            (cfg
              (.inl
                (.readFirstScalar
                  .flagCount .token))
              { outerState with buffer := none }
              { contents with
                firstComponentReverse := []
                firstComponent :=
                  reverse.reverse ++ bit :: restored }
              innerState innerStacks))
          firstStep
          (induction
            { outerState with buffer := some bit }
            (bit :: restored))
      convert complete using 1
      all_goals
        simp [List.reverse_cons,
          List.append_assoc]

/-- Complete public-product parsing leaves the second component untouched
and the first component restored on its private input stack. -/
def splitProduct_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (first second : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .splitFirstToken)
        outerState
        { contents with
          input := productFirstFrame first ++ second
          firstComponentReverse := []
          firstComponent := [] }
        innerState innerStacks)
      (some
        (cfg
          (.inl
            (.readFirstScalar .flagCount .token))
          { outerState with buffer := none }
          { contents with
            input := second
            firstComponentReverse := []
            firstComponent := first }
          innerState innerStacks))
      (3 * first.length + 2) := by
  have split :=
    splitFirstFrame_evalsInTime
      { contents with firstComponent := [] }
      outerState first second [] innerState innerStacks
  have restore :=
    restoreFirst_evalsInTime
      { contents with input := second }
      { outerState with buffer := some true }
      first.reverse [] innerState innerStacks
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * first.length + 1)
      (first.length + 1)
      (cfg (.inl .splitFirstToken)
        outerState
        { contents with
          input := productFirstFrame first ++ second
          firstComponentReverse := []
          firstComponent := [] }
        innerState innerStacks)
      (cfg (.inl .restoreFirst)
        { outerState with buffer := some true }
        { contents with
          input := second
          firstComponentReverse := first.reverse
          firstComponent := [] }
        innerState innerStacks)
      (some
        (cfg
          (.inl
            (.readFirstScalar .flagCount .token))
          { outerState with buffer := none }
          { contents with
            input := second
            firstComponentReverse := []
            firstComponent := first }
          innerState innerStacks))
      (by simpa using split)
      (by simpa using restore)
  convert complete using 1
  all_goals omega

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
