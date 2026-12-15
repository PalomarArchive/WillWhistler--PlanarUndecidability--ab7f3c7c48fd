module

public import Undec.Core.Holant.Complexity.TM2.BinarySuccessor
public import Undec.Core.Holant.Complexity.TM2.FramedListFirstIndex.Compare

/-!
# Exact binary increment for framed-list first index

The first-index scanner increments its canonical little-endian counter after
each nonmatching physical frame.  This module proves the client-local carry
run against the shared literal successor operation, then exposes the bridge
to canonical natural encodings.

The exact run is parameterised by a pre-existing carry suffix.  Public scan
runs instantiate that suffix with the empty word; the general statement
makes every private marker visible to audit.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListFirstIndex

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Client-local name for shared literal little-endian successor. -/
abbrev successorBits :=
  Undec.Core.Holant.Complexity.TM2BinarySuccessor.successorBits

/-- Canonical-natural bridge for the shared literal successor. -/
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

/-- Restore all private carry markers as inactive low-order counter bits. -/
def restoreCarry_evalsInTime
    (state : State)
    (input target markers output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .restoreCarry state input
        target [] [] markers output)
      (some
        (cfg .listToken initialState input
          target [] [] []
          (List.replicate markers.length false ++
            output)))
      (markers.length + 1) := by
  induction markers generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreCarry_nil state input
            target [] [] output))
  | cons marker markers induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .restoreCarry state input
              target [] [] (marker :: markers) output)
            (some
              (cfg .restoreCarry
                (storeElement state (some marker))
                input target [] [] markers
                (false :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_restoreCarry_cons state marker input
            target [] [] markers output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (markers.length + 1)
          (cfg .restoreCarry state input
            target [] [] (marker :: markers) output)
          (cfg .restoreCarry
            (storeElement state (some marker))
            input target [] [] markers
            (false :: output))
          (some
            (cfg .listToken initialState input
              target [] [] []
              (List.replicate markers.length false ++
                false :: output)))
          firstStep
          (induction
            (storeElement state (some marker))
            (false :: output))
      convert complete using 1
      · simp only [List.length_cons,
          List.replicate_succ,
          List.cons_append]
        exact
          congrArg some
            (congrArg
              (cfg .listToken initialState
                input target [] [] [])
              (by exact (replicate_false_append_cons markers.length output).symm))

/-- Exact in-place increment while retaining the parsed target word. -/
def increment_evalsInTime
    (state : State)
    (input target markers bits : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .increment state input
        target [] [] markers bits)
      (some
        (cfg .listToken initialState input
          target [] [] []
          (List.replicate markers.length false ++
            successorBits bits)))
      (incrementTime bits + markers.length) := by
  induction bits generalizing state markers with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .increment state input
              target [] [] markers [])
            (some
              (cfg .restoreCarry
                (storeElement state none)
                input target [] [] markers [true]))
            1 :=
        evalsToInTime_one machine.step
          (step_increment_nil state input
            target [] [] markers)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (markers.length + 1)
          (cfg .increment state input
            target [] [] markers [])
          (cfg .restoreCarry
            (storeElement state none)
            input target [] [] markers [true])
          (some
            (cfg .listToken initialState input
              target [] [] []
              (List.replicate markers.length false ++
                [true])))
          firstStep
          (restoreCarry_evalsInTime
            (storeElement state none)
            input target markers [true])
      simpa [incrementTime, successorBits,
        Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using complete
  | cons bit bits induction =>
      cases bit with
      | false =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .increment state input
                  target [] [] markers
                  (false :: bits))
                (some
                  (cfg .restoreCarry
                    (storeElement state (some false))
                    input target [] [] markers
                    (true :: bits)))
                1 :=
            evalsToInTime_one machine.step
              (step_increment_false state input
                target [] [] markers bits)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 (markers.length + 1)
              (cfg .increment state input
                target [] [] markers (false :: bits))
              (cfg .restoreCarry
                (storeElement state (some false))
                input target [] [] markers
                (true :: bits))
              (some
                (cfg .listToken initialState input
                  target [] [] []
                  (List.replicate markers.length false ++
                    true :: bits)))
              firstStep
              (restoreCarry_evalsInTime
                (storeElement state (some false))
                input target markers (true :: bits))
          simpa [incrementTime, successorBits,
            Nat.add_comm, Nat.add_left_comm,
            Nat.add_assoc] using complete
      | true =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .increment state input
                  target [] [] markers
                  (true :: bits))
                (some
                  (cfg .increment
                    (storeElement state (some true))
                    input target [] []
                    (true :: markers) bits))
                1 :=
            evalsToInTime_one machine.step
              (step_increment_true state input
                target [] [] markers bits)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1
              (incrementTime bits +
                (true :: markers).length)
              (cfg .increment state input
                target [] [] markers (true :: bits))
              (cfg .increment
                (storeElement state (some true))
                input target [] []
                (true :: markers) bits)
              (some
                (cfg .listToken initialState input
                  target [] [] []
                  (List.replicate
                      (true :: markers).length false ++
                    successorBits bits)))
              firstStep
              (induction
                (storeElement state (some true))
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
                  (cfg .listToken initialState
                    input target [] [] [])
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

end Undec.Core.Holant.Complexity.TM2FramedListFirstIndex
