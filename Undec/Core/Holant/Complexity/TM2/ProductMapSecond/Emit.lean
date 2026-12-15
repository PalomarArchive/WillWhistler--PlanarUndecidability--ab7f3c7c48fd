module

public import Undec.Core.Holant.Complexity.TM2.ProductMapSecond.Call
public import Undec.Core.Holant.Encoding.List

/-!
# Retained-context product emission

The returned client word is emitted first.  The product delimiter and
reverse-stored context are then prepended, yielding the literal public
product encoding.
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

/-- Public product framing is the common doubled payload followed by one
delimiter bit. -/
theorem productFirstFrame_eq_payload_append
    (bits : List Bool) :
    productFirstFrame bits =
      framedListPayload bits ++ [true] := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits induction =>
      simp [productFirstFrame,
        framedListPayload, induction]

/-- Restore the client result from reverse storage. -/
def emitResult_evalsInTime
    (buffer : OuterState)
    (stored contextReverse output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .emitResult) buffer
        [] contextReverse [] stored output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .pushDelimiter) none
          [] contextReverse [] []
          (stored.reverse ++ output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine witness).step
          (step_emitResult_nil witness
            buffer contextReverse output))
  | cons bit stored induction =>
      have first :=
        evalsToInTime_one
          (machine witness).step
          (step_emitResult_cons witness
            buffer bit stored contextReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step
          1 (stored.length + 1)
          (cfg witness (.inl .emitResult) buffer
            [] contextReverse [] (bit :: stored) output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .emitResult)
            (some bit) [] contextReverse [] stored
            (bit :: output)
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .pushDelimiter) none
              [] contextReverse [] []
              (stored.reverse ++ bit :: output)
              (inner witness).initialState
              (emptyInnerStacks witness)))
          first
          (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Prepend the doubled context payload from reverse storage. -/
def emitContext_evalsInTime
    (buffer : OuterState)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .emitContext) buffer
        [] stored [] [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList
          (machine witness)
          (framedListPayload stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine witness).step
          (step_emitContext_nil witness
            buffer output))
  | cons bit stored induction =>
      have first :=
        evalsToInTime_one
          (machine witness).step
          (step_emitContext_cons witness
            buffer bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step
          1 (stored.length + 1)
          (cfg witness (.inl .emitContext) buffer
            [] (bit :: stored) [] [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .emitContext)
            (some bit) [] stored [] []
            (false :: bit :: output)
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (Turing.haltList
              (machine witness)
              (framedListPayload stored.reverse ++
                false :: bit :: output)))
          first
          (induction (some bit)
            (false :: bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          framedListPayload_append,
          List.append_assoc]

/-- Exact final-emission cost from canonical reverse storage. -/
def emitTime
    (context result : List Bool) : ℕ :=
  context.length + result.length + 3

/-- Emit the literal canonical product word. -/
def emitProduct_evalsInTime
    (context result : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .emitResult) none
        [] context.reverse [] result.reverse []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList
          (machine witness)
          (productFirstFrame context ++ result)))
      (emitTime context result) := by
  have resultRun :=
    emitResult_evalsInTime witness none
      result.reverse context.reverse []
  have delimiter :=
    evalsToInTime_one
      (machine witness).step
      (step_pushDelimiter witness none
        context.reverse result)
  have contextRun :=
    emitContext_evalsInTime witness none
      context.reverse (true :: result)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (result.reverse.length + 1) 1
      (cfg witness (.inl .emitResult) none
        [] context.reverse [] result.reverse []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .pushDelimiter) none
        [] context.reverse [] [] result
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .emitContext) none
          [] context.reverse [] []
          (true :: result)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by simpa using resultRun)
      delimiter
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (result.length + 2)
      (context.reverse.length + 1)
      (cfg witness (.inl .emitResult) none
        [] context.reverse [] result.reverse []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .emitContext) none
        [] context.reverse [] []
        (true :: result)
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList
          (machine witness)
          (productFirstFrame context ++ result)))
      (by
        convert firstTwo using 1
        simp
        omega)
      (by
        simpa [productFirstFrame_eq_payload_append,
          List.append_assoc] using contextRun)
  convert complete using 1
  simp [emitTime]
  omega

end

end Undec.Core.Holant.Complexity.TM2ProductMapSecond
