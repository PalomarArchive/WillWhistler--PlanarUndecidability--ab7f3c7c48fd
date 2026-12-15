module

public import Undec.Core.Holant.Complexity.TM2.BinarySuccessor
public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Call

/-!
# Exact counter increment for the indexed retained-row host

The canonical little-endian counter is incremented exactly once after each
completed result frame.  The carry kernel follows only the physical active
prefix of the counter.  A general theorem exposes any pre-existing carry
suffix; public row runs instantiate it with the empty stack.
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

/-- Client-local name for the shared literal little-endian successor. -/
abbrev successorBits :=
  Undec.Core.Holant.Complexity.TM2BinarySuccessor.successorBits

/-- Canonical-natural bridge for the shared successor. -/
theorem successorBits_encodeNat
    (value : ℕ) :
    successorBits (natBitEncoding.encode value) =
      natBitEncoding.encode (value + 1) :=
  Undec.Core.Holant.Complexity.TM2BinarySuccessor.successorBits_encodeNat value

/-- Exact carry-kernel cost. -/
def incrementTime : List Bool → ℕ
  | [] => 2
  | false :: _ => 2
  | true :: bits => incrementTime bits + 2

private theorem replicate_false_append_cons
    (count : ℕ)
    (suffix : List Bool) :
    List.replicate count false ++ false :: suffix =
      false ::
        (List.replicate count false ++ suffix) := by
  induction count with
  | zero =>
      rfl
  | succ count induction =>
      simp only [List.replicate_succ,
        List.cons_append]
      rw [induction]

/-- Restore private carry markers as inactive low-order counter bits. -/
def restoreCarry_evalsInTime
    (buffer : OuterState)
    (input retainedReverse markers index output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .restoreCarry) buffer input
        retainedReverse [] [] index [] markers [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken) none input
          retainedReverse [] []
          (List.replicate markers.length false ++ index)
          [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (markers.length + 1) := by
  induction markers generalizing buffer index with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_restoreCarry_nil witness buffer input
            retainedReverse index output
            (inner witness).initialState))
  | cons marker markers induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .restoreCarry) buffer input
              retainedReverse [] [] index []
              (marker :: markers) [] output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .restoreCarry)
                (some marker) input retainedReverse [] []
                (false :: index) [] markers [] output
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_restoreCarry_cons witness buffer marker
            markers input retainedReverse index output
            (inner witness).initialState)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (markers.length + 1)
          (cfg witness (.inl .restoreCarry) buffer input
            retainedReverse [] [] index []
            (marker :: markers) [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .restoreCarry)
            (some marker) input retainedReverse [] []
            (false :: index) [] markers [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .listToken) none input
              retainedReverse [] []
              (List.replicate markers.length false ++
                false :: index)
              [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          firstStep
          (induction (some marker)
            (false :: index))
      convert complete using 1
      · simp only [List.length_cons,
          List.replicate_succ,
          List.cons_append]
        exact
          congrArg some
            (congrArg
              (fun restored =>
                cfg witness (.inl .listToken) none input
                  retainedReverse [] [] restored
                  [] [] [] output
                  (inner witness).initialState
                  (emptyInnerStacks witness))
              (by exact (replicate_false_append_cons markers.length index).symm))

/-- Exact in-place increment of the canonical physical counter. -/
def increment_evalsInTime
    (buffer : OuterState)
    (input retainedReverse markers bits output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .increment) buffer input
        retainedReverse [] [] bits [] markers [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken) none input
          retainedReverse [] []
          (List.replicate markers.length false ++
            successorBits bits)
          [] [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (incrementTime bits + markers.length) := by
  induction bits generalizing buffer markers with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .increment) buffer input
              retainedReverse [] [] [] [] markers []
              output (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .restoreCarry) none input
                retainedReverse [] [] [true] [] markers []
                output (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_increment_nil witness buffer input
            retainedReverse markers output
            (inner witness).initialState)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (markers.length + 1)
          (cfg witness (.inl .increment) buffer input
            retainedReverse [] [] [] [] markers [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .restoreCarry) none input
            retainedReverse [] [] [true] [] markers []
            output (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .listToken) none input
              retainedReverse [] []
              (List.replicate markers.length false ++
                [true])
              [] [] [] output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          firstStep
          (restoreCarry_evalsInTime witness none input
            retainedReverse markers [true] output)
      simpa [incrementTime, successorBits,
        Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using complete
  | cons bit bits induction =>
      cases bit with
      | false =>
          have firstStep :
              StateTransition.EvalsToInTime
                (machine witness).step
                (cfg witness (.inl .increment) buffer input
                  retainedReverse [] [] (false :: bits)
                  [] markers [] output
                  (inner witness).initialState
                  (emptyInnerStacks witness))
                (some
                  (cfg witness (.inl .restoreCarry)
                    (some false) input retainedReverse [] []
                    (true :: bits) [] markers [] output
                    (inner witness).initialState
                    (emptyInnerStacks witness)))
                1 :=
            evalsToInTime_one (machine witness).step
              (step_increment_false witness buffer bits
                input retainedReverse markers output
                (inner witness).initialState)
          have complete :=
            StateTransition.EvalsToInTime.trans
              (machine witness).step 1
              (markers.length + 1)
              (cfg witness (.inl .increment) buffer input
                retainedReverse [] [] (false :: bits)
                [] markers [] output
                (inner witness).initialState
                (emptyInnerStacks witness))
              (cfg witness (.inl .restoreCarry)
                (some false) input retainedReverse [] []
                (true :: bits) [] markers [] output
                (inner witness).initialState
                (emptyInnerStacks witness))
              (some
                (cfg witness (.inl .listToken) none input
                  retainedReverse [] []
                  (List.replicate markers.length false ++
                    true :: bits)
                  [] [] [] output
                  (inner witness).initialState
                  (emptyInnerStacks witness)))
              firstStep
              (restoreCarry_evalsInTime witness
                (some false) input retainedReverse
                markers (true :: bits) output)
          simpa [incrementTime, successorBits,
            Nat.add_comm, Nat.add_left_comm,
            Nat.add_assoc] using complete
      | true =>
          have firstStep :
              StateTransition.EvalsToInTime
                (machine witness).step
                (cfg witness (.inl .increment) buffer input
                  retainedReverse [] [] (true :: bits)
                  [] markers [] output
                  (inner witness).initialState
                  (emptyInnerStacks witness))
                (some
                  (cfg witness (.inl .increment)
                    (some true) input retainedReverse [] []
                    bits [] (true :: markers) [] output
                    (inner witness).initialState
                    (emptyInnerStacks witness)))
                1 :=
            evalsToInTime_one (machine witness).step
              (step_increment_true witness buffer bits
                input retainedReverse markers output
                (inner witness).initialState)
          have complete :=
            StateTransition.EvalsToInTime.trans
              (machine witness).step 1
              (incrementTime bits +
                (true :: markers).length)
              (cfg witness (.inl .increment) buffer input
                retainedReverse [] [] (true :: bits)
                [] markers [] output
                (inner witness).initialState
                (emptyInnerStacks witness))
              (cfg witness (.inl .increment)
                (some true) input retainedReverse [] []
                bits [] (true :: markers) [] output
                (inner witness).initialState
                (emptyInnerStacks witness))
              (some
                (cfg witness (.inl .listToken) none input
                  retainedReverse [] []
                  (List.replicate
                      (true :: markers).length false ++
                    successorBits bits)
                  [] [] [] output
                  (inner witness).initialState
                  (emptyInnerStacks witness)))
              firstStep
              (induction (some true)
                (true :: markers))
          convert complete using 1
          · simp only
              [Undec.Core.Holant.Complexity.TM2BinarySuccessor.successorBits_true,
                List.length_cons,
                List.replicate_succ,
                List.cons_append]
            exact
              congrArg some
                (congrArg
                  (fun restored =>
                    cfg witness (.inl .listToken) none
                      input retainedReverse [] [] restored
                      [] [] [] output
                      (inner witness).initialState
                      (emptyInnerStacks witness))
                  (by exact replicate_false_append_cons markers.length (successorBits bits)))
          · simp [incrementTime]
            omega

/-- Increment cost is linear in the physical counter word length. -/
theorem incrementTime_le
    (bits : List Bool) :
    incrementTime bits ≤ 2 * bits.length + 2 := by
  induction bits with
  | nil =>
      simp [incrementTime]
  | cons bit bits induction =>
      cases bit <;>
        simp only [incrementTime,
          List.length_cons] <;>
        omega

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
