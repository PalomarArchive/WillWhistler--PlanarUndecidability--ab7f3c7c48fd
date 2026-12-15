module

public import Undec.Core.Holant.Complexity.TM2.ProductMapSecond.Local

/-!
# Parsing and client-input preparation

The context frame is stripped once and retained in reverse order.  The raw
second component is then reversed twice into the client's standard input
stack.  These physical traversals are exposed separately before the
complete canonical preparation theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductMapSecond

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {Input Output : Type}
variable {inputEncoding : BitEncoding Input}
variable {outputEncoding : BitEncoding Output}
variable {function : Input → Output}

variable (witness :
  ClientWitness inputEncoding outputEncoding function)

/-- Strip one self-delimiting product prefix and retain its payload in
reverse order. -/
def scanContext_evalsInTime
    (buffer : OuterState)
    (context remaining contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .contextToken) buffer
        (productFirstFrame context ++ remaining)
        contextReverse argumentReverse
        resultReverse output innerState innerStacks)
      (some
        (cfg witness (.inl .reverseArgument)
          (some true) remaining
          (context.reverse ++ contextReverse)
          argumentReverse resultReverse output
          innerState innerStacks))
      (2 * context.length + 1) := by
  induction context generalizing buffer contextReverse with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one
          (machine witness).step
          (step_contextToken_delimiter witness
            buffer remaining contextReverse
            argumentReverse resultReverse output
            innerState innerStacks))
  | cons bit context induction =>
      have token :=
        evalsToInTime_one
          (machine witness).step
          (step_contextToken_payload witness
            buffer bit
            (productFirstFrame context ++ remaining)
            contextReverse argumentReverse
            resultReverse output innerState innerStacks)
      have payload :=
        evalsToInTime_one
          (machine witness).step
          (step_contextPayload witness
            (some false) bit
            (productFirstFrame context ++ remaining)
            contextReverse argumentReverse
            resultReverse output innerState innerStacks)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1 1
          (cfg witness (.inl .contextToken) buffer
            (productFirstFrame (bit :: context) ++ remaining)
            contextReverse argumentReverse
            resultReverse output innerState innerStacks)
          (cfg witness (.inl .contextPayload)
            (some false)
            (bit :: productFirstFrame context ++ remaining)
            contextReverse argumentReverse
            resultReverse output innerState innerStacks)
          (some
            (cfg witness (.inl .contextToken)
              (some bit)
              (productFirstFrame context ++ remaining)
              (bit :: contextReverse) argumentReverse
              resultReverse output innerState innerStacks))
          (by
            simpa [productFirstFrame,
              List.append_assoc] using token)
          payload
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 2
          (2 * context.length + 1)
          (cfg witness (.inl .contextToken) buffer
            (productFirstFrame (bit :: context) ++ remaining)
            contextReverse argumentReverse
            resultReverse output innerState innerStacks)
          (cfg witness (.inl .contextToken)
            (some bit)
            (productFirstFrame context ++ remaining)
            (bit :: contextReverse) argumentReverse
            resultReverse output innerState innerStacks)
          (some
            (cfg witness (.inl .reverseArgument)
              (some true) remaining
              (context.reverse ++ bit :: contextReverse)
              argumentReverse resultReverse output
              innerState innerStacks))
          (by simpa using firstTwo)
          (induction (some bit)
            (bit :: contextReverse))
      convert complete using 1
      · simp [List.reverse_cons,
          List.append_assoc]

/-- Reverse the raw second component onto caller scratch. -/
def reverseArgument_evalsInTime
    (buffer : OuterState)
    (argument contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .reverseArgument) buffer
        argument contextReverse argumentReverse
        resultReverse output innerState innerStacks)
      (some
        (cfg witness (.inl .restoreArgument) none
          [] contextReverse
          (argument.reverse ++ argumentReverse)
          resultReverse output innerState innerStacks))
      (argument.length + 1) := by
  induction argument generalizing buffer argumentReverse with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine witness).step
          (step_reverseArgument_nil witness
            buffer contextReverse argumentReverse
            resultReverse output innerState innerStacks))
  | cons bit argument induction =>
      have first :=
        evalsToInTime_one
          (machine witness).step
          (step_reverseArgument_cons witness
            buffer bit argument contextReverse
            argumentReverse resultReverse output
            innerState innerStacks)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step
          1 (argument.length + 1)
          (cfg witness (.inl .reverseArgument) buffer
            (bit :: argument) contextReverse
            argumentReverse resultReverse output
            innerState innerStacks)
          (cfg witness (.inl .reverseArgument)
            (some bit) argument contextReverse
            (bit :: argumentReverse)
            resultReverse output innerState innerStacks)
          (some
            (cfg witness (.inl .restoreArgument) none
              [] contextReverse
              (argument.reverse ++ bit :: argumentReverse)
              resultReverse output innerState innerStacks))
          first
          (induction (some bit)
            (bit :: argumentReverse))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Restore caller scratch into the client's standard input stack and enter
the client's main label. -/
def restoreArgument_evalsInTime
    (buffer : OuterState)
    (stored contextReverse resultReverse
      output innerInput : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .restoreArgument) buffer
        [] contextReverse stored resultReverse output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inr (inner witness).main) none
          [] contextReverse [] resultReverse output
          (inner witness).initialState
          (initInnerStacks witness
            (stored.reverse ++ innerInput))))
      (stored.length + 1) := by
  induction stored generalizing buffer innerInput with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine witness).step
          (step_restoreArgument_nil witness
            buffer contextReverse resultReverse
            output innerInput))
  | cons bit stored induction =>
      have first :=
        evalsToInTime_one
          (machine witness).step
          (step_restoreArgument_cons witness
            buffer bit stored contextReverse
            resultReverse output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step
          1 (stored.length + 1)
          (cfg witness (.inl .restoreArgument) buffer
            [] contextReverse (bit :: stored)
            resultReverse output
            (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .restoreArgument)
            (some bit) [] contextReverse stored
            resultReverse output
            (inner witness).initialState
            (initInnerStacks witness
              (bit :: innerInput)))
          (some
            (cfg witness (.inr (inner witness).main) none
              [] contextReverse [] resultReverse output
              (inner witness).initialState
              (initInnerStacks witness
                (stored.reverse ++ bit :: innerInput))))
          first
          (induction (some bit)
            (bit :: innerInput))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Exact cost of preparing one canonical client input. -/
def prepareTime
    (context argument : List Bool) : ℕ :=
  2 * context.length + 2 * argument.length + 3

/-- Complete canonical parsing and client-input preparation. -/
def prepare_evalsInTime
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (context : Context)
    (input : Input) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (Turing.initList
        (machine witness)
        ((TM2ProductMapSecond.inputEncoding
          contextEncoding inputEncoding).encode
            (context, input)))
      (some
        (cfg witness (.inr (inner witness).main) none
          [] (contextEncoding.encode context).reverse
          [] [] []
          (inner witness).initialState
          (initInnerStacks witness
            (inputEncoding.encode input))))
      (prepareTime
        (contextEncoding.encode context)
        (inputEncoding.encode input)) := by
  rw [initList_eq_cfg]
  have scan :=
    scanContext_evalsInTime witness none
      (contextEncoding.encode context)
      (inputEncoding.encode input)
      [] [] [] []
      (inner witness).initialState
      (emptyInnerStacks witness)
  have reverseRun :=
    reverseArgument_evalsInTime witness
      (some true) (inputEncoding.encode input)
      (contextEncoding.encode context).reverse
      [] [] []
      (inner witness).initialState
      (emptyInnerStacks witness)
  have restoreRun :=
    restoreArgument_evalsInTime witness none
      (inputEncoding.encode input).reverse
      (contextEncoding.encode context).reverse
      [] [] []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (2 * (contextEncoding.encode context).length + 1)
      ((inputEncoding.encode input).length + 1)
      (cfg witness (.inl .contextToken) none
        (productFirstFrame
            (contextEncoding.encode context) ++
          inputEncoding.encode input)
        [] [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .reverseArgument)
        (some true) (inputEncoding.encode input)
        (contextEncoding.encode context).reverse
        [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .restoreArgument) none
          [] (contextEncoding.encode context).reverse
          (inputEncoding.encode input).reverse
          [] []
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by simpa using scan)
      (by simpa using reverseRun)
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (2 * (contextEncoding.encode context).length +
        (inputEncoding.encode input).length + 2)
      ((inputEncoding.encode input).reverse.length + 1)
      (cfg witness (.inl .contextToken) none
        (productFirstFrame
            (contextEncoding.encode context) ++
          inputEncoding.encode input)
        [] [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .restoreArgument) none
        [] (contextEncoding.encode context).reverse
        (inputEncoding.encode input).reverse
        [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inr (inner witness).main) none
          [] (contextEncoding.encode context).reverse
          [] [] []
          (inner witness).initialState
          (initInnerStacks witness
            (inputEncoding.encode input))))
      (by
        convert firstTwo using 1
        omega)
      (by simpa using restoreRun)
  convert complete using 1
  · simp [TM2ProductMapSecond.inputEncoding,
      prodBitEncoding_encode]
  · simp [prepareTime]
    omega

end

end Undec.Core.Holant.Complexity.TM2ProductMapSecond
