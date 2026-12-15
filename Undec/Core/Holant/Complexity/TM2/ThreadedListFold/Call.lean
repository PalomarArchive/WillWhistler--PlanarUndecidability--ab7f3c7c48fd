module

public import Undec.Core.Holant.Complexity.TM2.ThreadedListFold.Prepare

/-!
# Client invocation and replacement-state collection

This is the abstraction boundary for one threaded update.  The independently
audited client is lifted through `TM2Subroutine.evalsInTime`; its transitions
are not reproved.  The returned word is collected in reverse order as the
state consumed by the next invocation.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ThreadedListFold

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {State Entry : Type}
variable {stateEncoding : BitEncoding State}
variable {entryEncoding : BitEncoding Entry}
variable {step : State × Entry → State}

variable (witness :
  StepWitness stateEncoding entryEncoding step)

/-- Client's declared polynomial bound on one state/entry update. -/
def clientTime
    (state : State)
    (entry : Entry) : ℕ :=
  witness.time.eval
    ((stepInputEncoding stateEncoding
        entryEncoding).encode
      (state, entry)).length

/-- Invoke the independently audited client without changing any
caller-owned input or output word. -/
def invoke_evalsInTime
    (state : State)
    (entry : Entry)
    (input output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inr (inner witness).main) none input
        [] [] output
        (inner witness).initialState
        (initInnerStacks witness
          (productFirstFrame
              (stateEncoding.encode state) ++
            entryEncoding.encode entry)))
      (some
        (cfg witness (.inl .collect) none input
          [] [] output
          (inner witness).initialState
          (haltInnerStacks witness
            (stateEncoding.encode
              (step (state, entry))))))
      (clientTime witness state entry) := by
  have run :=
    witness.outputsFun (state, entry)
  have lifted :=
    TM2Subroutine.evalsInTime
      (inner witness) outerAlphabet .collect
      (outerProgram witness) none
      (callerStacks input [] [] output)
      run
  simpa [clientTime, Turing.FinTM2.Cfg,
    Turing.FinTM2.step, machine, cfg,
    foldStacks_eq_liftStacks,
    initInnerStacks_eq_initList_stacks,
    haltInnerStacks_eq_haltList_stacks,
    TM2Subroutine.liftCfg,
    Turing.initList, Turing.haltList,
    inner, stepInputEncoding,
    prodBitEncoding_encode,
    inputSymbols, outputSymbols] using lifted

/-- Collect the client output word into reverse state storage. -/
def collect_evalsInTime
    (buffer : OuterState)
    (result input stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .collect) buffer input
        stored [] output
        (inner witness).initialState
        (haltInnerStacks witness result))
      (some
        (cfg witness (.inl .listToken) none input
          (result.reverse ++ stored) [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (result.length + 1) := by
  induction result generalizing buffer stored with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_collect_nil witness buffer input
            stored output
            (inner witness).initialState))
  | cons bit result induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .collect) buffer input
              stored [] output
              (inner witness).initialState
              (haltInnerStacks witness
                (bit :: result)))
            (some
              (cfg witness (.inl .collect) (some bit)
                input (bit :: stored) [] output
                (inner witness).initialState
                (haltInnerStacks witness result)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_collect_cons witness buffer bit result
            input stored output
            (inner witness).initialState)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (result.length + 1)
          (cfg witness (.inl .collect) buffer input
            stored [] output
            (inner witness).initialState
            (haltInnerStacks witness
              (bit :: result)))
          (cfg witness (.inl .collect) (some bit)
            input (bit :: stored) [] output
            (inner witness).initialState
            (haltInnerStacks witness result))
          (some
            (cfg witness (.inl .listToken) none input
              (result.reverse ++ bit :: stored)
              [] output (inner witness).initialState
              (emptyInnerStacks witness)))
          firstStep
          (induction (some bit) (bit :: stored))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

end

end Undec.Core.Holant.Complexity.TM2ThreadedListFold
