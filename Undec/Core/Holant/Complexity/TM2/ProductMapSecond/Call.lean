module

public import Undec.Core.Holant.Complexity.TM2.ProductMapSecond.Parse

/-!
# Retained-context client invocation

The independently audited client is invoked through the generic returning
subroutine theorem.  The caller retains the complete context and every
caller-owned stack literally unchanged.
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

/-- Client's declared time on one semantic input. -/
def clientTime
    (input : Input) : ℕ :=
  witness.time.eval
    (inputEncoding.encode input).length

/-- Invoke the client without changing a caller-owned word. -/
def invoke_evalsInTime
    (input : Input)
    (contextReverse resultReverse output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inr (inner witness).main) none
        [] contextReverse [] resultReverse output
        (inner witness).initialState
        (initInnerStacks witness
          (inputEncoding.encode input)))
      (some
        (cfg witness (.inl .collect) none
          [] contextReverse [] resultReverse output
          (inner witness).initialState
          (haltInnerStacks witness
            (outputEncoding.encode
              (function input)))))
      (clientTime witness input) := by
  have run :=
    witness.outputsFun input
  have lifted :=
    TM2Subroutine.evalsInTime
      (inner witness) outerAlphabet .collect
      (outerProgram witness) none
      (callerStacks [] contextReverse []
        resultReverse output)
      run
  simpa [clientTime, Turing.FinTM2.Cfg,
    Turing.FinTM2.step, machine, cfg,
    productStacks_eq_liftStacks,
    initInnerStacks_eq_initList_stacks,
    haltInnerStacks_eq_haltList_stacks,
    TM2Subroutine.liftCfg,
    Turing.initList, Turing.haltList,
    inner, inputSymbols, outputSymbols] using lifted

/-- Collect the returned client word in reverse order. -/
def collect_evalsInTime
    (buffer : OuterState)
    (result contextReverse resultReverse
      output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .collect) buffer
        [] contextReverse [] resultReverse output
        (inner witness).initialState
        (haltInnerStacks witness result))
      (some
        (cfg witness (.inl .emitResult) none
          [] contextReverse []
          (result.reverse ++ resultReverse) output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (result.length + 1) := by
  induction result generalizing buffer resultReverse with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine witness).step
          (step_collect_nil witness buffer
            contextReverse resultReverse output))
  | cons bit result induction =>
      have first :=
        evalsToInTime_one
          (machine witness).step
          (step_collect_cons witness buffer bit result
            contextReverse resultReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step
          1 (result.length + 1)
          (cfg witness (.inl .collect) buffer
            [] contextReverse [] resultReverse output
            (inner witness).initialState
            (haltInnerStacks witness (bit :: result)))
          (cfg witness (.inl .collect)
            (some bit) [] contextReverse []
            (bit :: resultReverse) output
            (inner witness).initialState
            (haltInnerStacks witness result))
          (some
            (cfg witness (.inl .emitResult) none
              [] contextReverse []
              (result.reverse ++ bit :: resultReverse)
              output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          first
          (induction (some bit)
            (bit :: resultReverse))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

end

end Undec.Core.Holant.Complexity.TM2ProductMapSecond
