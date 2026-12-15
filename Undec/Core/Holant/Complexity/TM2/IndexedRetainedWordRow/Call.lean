module

public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Prepare

/-!
# Indexed retained-row client invocation and result framing

This is the returning-subroutine abstraction boundary.  The supplied client
witness is invoked on the exact nested product assembled in
`Prepare.lean`; none of its transitions are reproved.  Its Boolean output
is collected and framed in reverse row order.  The frame endpoint is the
dedicated counter-increment label, not the next row scan.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {Retained Entry Result : Type}
variable {retainedEncoding : BitEncoding Retained}
variable {entryEncoding : BitEncoding Entry}
variable {resultEncoding : BitEncoding Result}
variable {transform :
  Retained × (ℕ × Entry) → Result}

variable (witness :
  EntryWitness retainedEncoding entryEncoding
    resultEncoding transform)

/-- Client's declared time bound on one indexed call. -/
def clientTime
    (retained : Retained)
    (index : ℕ)
    (entry : Entry) : ℕ :=
  witness.time.eval
    ((entryInputEncoding retainedEncoding
        entryEncoding).encode
      (retained, (index, entry))).length

/-- Invoke the independently audited client without changing any
caller-owned word. -/
def invoke_evalsInTime
    (retained : Retained)
    (index : ℕ)
    (entry : Entry)
    (input output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inr (inner witness).main) none input
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode index)
        [] [] [] output
        (inner witness).initialState
        (initInnerStacks witness
          (productFirstFrame
              (retainedEncoding.encode retained) ++
            productFirstFrame
              (natBitEncoding.encode index) ++
            entryEncoding.encode entry)))
      (some
        (cfg witness (.inl .collect) none input
          (retainedEncoding.encode retained).reverse
          [] [] (natBitEncoding.encode index)
          [] [] [] output
          (inner witness).initialState
          (haltInnerStacks witness
            (resultEncoding.encode
              (transform
                (retained, (index, entry)))))))
      (clientTime witness retained index entry) := by
  have run :=
    witness.outputsFun (retained, (index, entry))
  have lifted :=
    TM2Subroutine.evalsInTime
      (inner witness) outerAlphabet .collect
      (outerProgram witness) none
      (callerStacks input
        (retainedEncoding.encode retained).reverse
        [] [] (natBitEncoding.encode index)
        [] [] [] output)
      run
  simpa [clientTime, Turing.FinTM2.Cfg,
    Turing.FinTM2.step, machine, cfg,
    rowStacks_eq_liftStacks,
    initInnerStacks_eq_initList_stacks,
    haltInnerStacks_eq_haltList_stacks,
    TM2Subroutine.liftCfg,
    Turing.initList, Turing.haltList,
    inner, entryInputEncoding,
    prodBitEncoding_encode,
    inputSymbols, outputSymbols,
    List.append_assoc] using lifted

/-! ## Result collection and framing -/

/-- Collect the client output word in reverse order. -/
def collect_evalsInTime
    (buffer : OuterState)
    (result input retainedReverse index stored output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .collect) buffer input
        retainedReverse [] [] index [] []
        stored output (inner witness).initialState
        (haltInnerStacks witness result))
      (some
        (cfg witness (.inl .beginFrame) none input
          retainedReverse [] [] index [] []
          (result.reverse ++ stored) output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (result.length + 1) := by
  induction result generalizing buffer stored with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_collect_nil witness buffer input
            retainedReverse index stored output
            (inner witness).initialState))
  | cons bit result induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .collect) buffer input
              retainedReverse [] [] index [] []
              stored output (inner witness).initialState
              (haltInnerStacks witness
                (bit :: result)))
            (some
              (cfg witness (.inl .collect) (some bit)
                input retainedReverse [] [] index [] []
                (bit :: stored) output
                (inner witness).initialState
                (haltInnerStacks witness result)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_collect_cons witness buffer bit result
            input retainedReverse index stored output
            (inner witness).initialState)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (result.length + 1)
          (cfg witness (.inl .collect) buffer input
            retainedReverse [] [] index [] []
            stored output (inner witness).initialState
            (haltInnerStacks witness
              (bit :: result)))
          (cfg witness (.inl .collect) (some bit)
            input retainedReverse [] [] index [] []
            (bit :: stored) output
            (inner witness).initialState
            (haltInnerStacks witness result))
          (some
            (cfg witness (.inl .beginFrame) none input
              retainedReverse [] [] index [] []
              (result.reverse ++ bit :: stored) output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          firstStep
          (induction (some bit) (bit :: stored))
      convert complete using 1
      · simp [List.reverse_cons,
          List.append_assoc]

/-- Emit one reverse-stored result as an opaque payload frame. -/
def emitFrame_evalsInTime
    (buffer : OuterState)
    (stored input retainedReverse index output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .emitFrame) buffer input
        retainedReverse [] [] index [] [] stored output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .increment) none input
          retainedReverse [] [] index [] [] []
          (framedListPayload stored.reverse ++ output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_emitFrame_nil witness buffer input
            retainedReverse index output
            (inner witness).initialState))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .emitFrame) buffer input
              retainedReverse [] [] index [] []
              (bit :: stored) output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .emitFrame) (some bit)
                input retainedReverse [] [] index [] []
                stored (false :: bit :: output)
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_emitFrame_cons witness buffer bit stored
            input retainedReverse index output
            (inner witness).initialState)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .emitFrame) buffer input
            retainedReverse [] [] index [] []
            (bit :: stored) output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .emitFrame) (some bit)
            input retainedReverse [] [] index [] [] stored
            (false :: bit :: output)
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .increment) none input
              retainedReverse [] [] index [] [] []
              (framedListPayload stored.reverse ++
                false :: bit :: output)
              (inner witness).initialState
              (emptyInnerStacks witness)))
          firstStep
          (induction (some bit)
            (false :: bit :: output))
      convert complete using 1
      · simp [List.reverse_cons,
          framedListPayload_append,
          List.append_assoc]

/-- Collect and frame one client result, ending at counter increment. -/
def frameResult_evalsInTime
    (buffer : OuterState)
    (result : Result)
    (input retainedReverse index output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .collect) buffer input
        retainedReverse [] [] index [] [] [] output
        (inner witness).initialState
        (haltInnerStacks witness
          (resultEncoding.encode result)))
      (some
        (cfg witness (.inl .increment) none input
          retainedReverse [] [] index [] [] []
          (framedListElement resultEncoding result ++
            output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      ((resultEncoding.size result + 1) + 1 +
        (resultEncoding.size result + 1)) := by
  have collect :=
    collect_evalsInTime witness buffer
      (resultEncoding.encode result) input
      retainedReverse index [] output
  have begin :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .beginFrame) none input
          retainedReverse [] [] index [] []
          (resultEncoding.encode result).reverse output
          (inner witness).initialState
          (emptyInnerStacks witness))
        (some
          (cfg witness (.inl .emitFrame) none input
            retainedReverse [] [] index [] []
            (resultEncoding.encode result).reverse
            (true :: false :: output)
            (inner witness).initialState
            (emptyInnerStacks witness)))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_beginFrame witness none input
        retainedReverse index
        (resultEncoding.encode result).reverse
        output (inner witness).initialState)
  have emit :=
    emitFrame_evalsInTime witness none
      (resultEncoding.encode result).reverse
      input retainedReverse index
      (true :: false :: output)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (resultEncoding.size result + 1) 1
      (cfg witness (.inl .collect) buffer input
        retainedReverse [] [] index [] [] [] output
        (inner witness).initialState
        (haltInnerStacks witness
          (resultEncoding.encode result)))
      (cfg witness (.inl .beginFrame) none input
        retainedReverse [] [] index [] []
        (resultEncoding.encode result).reverse output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .emitFrame) none input
          retainedReverse [] [] index [] []
          (resultEncoding.encode result).reverse
          (true :: false :: output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by simpa [BitEncoding.size] using collect)
      begin
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((resultEncoding.size result + 1) + 1)
      ((resultEncoding.encode result).reverse.length + 1)
      (cfg witness (.inl .collect) buffer input
        retainedReverse [] [] index [] [] [] output
        (inner witness).initialState
        (haltInnerStacks witness
          (resultEncoding.encode result)))
      (cfg witness (.inl .emitFrame) none input
        retainedReverse [] [] index [] []
        (resultEncoding.encode result).reverse
        (true :: false :: output)
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .increment) none input
          retainedReverse [] [] index [] [] []
          (framedListPayload
              (resultEncoding.encode result) ++
            true :: false :: output)
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa using emit)
  simpa [framedListElement, BitEncoding.size,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
