module

public import Undec.Core.Holant.Complexity.TM2.FramedListLength.Local
public import Undec.Core.Holant.Complexity.TM2.BinarySuccessor

/-!
# Exact binary increment inside framed-list length

This module isolates the in-place carry kernel used after each physical
element separator.  `successorBits` describes the literal stack update.
It agrees with canonical binary successor on natural encodings.

The exact run is parameterised by an arbitrary pre-existing carry suffix.
This makes the recursive proof expose every private marker and shows that
the loop follows only the active least-significant prefix of the physical
counter word.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListLength

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Public client-local name for the shared literal binary successor. -/
abbrev successorBits :=
  Undec.Core.Holant.Complexity.TM2BinarySuccessor.successorBits

@[simp]
theorem successorBits_nil :
    successorBits [] = [true] :=
  Undec.Core.Holant.Complexity.TM2BinarySuccessor.successorBits_nil

@[simp]
theorem successorBits_false
    (bits : List Bool) :
    successorBits (false :: bits) =
      true :: bits :=
  Undec.Core.Holant.Complexity.TM2BinarySuccessor.successorBits_false bits

@[simp]
theorem successorBits_true
    (bits : List Bool) :
    successorBits (true :: bits) =
      false :: successorBits bits :=
  Undec.Core.Holant.Complexity.TM2BinarySuccessor.successorBits_true bits

/-- The literal carry update is canonical binary successor on every
canonical natural word. -/
theorem successorBits_encodeNat
    (value : ℕ) :
    successorBits (natBitEncoding.encode value) =
      natBitEncoding.encode (value + 1) :=
  Undec.Core.Holant.Complexity.TM2BinarySuccessor.successorBits_encodeNat value

/-- Exact carry-kernel cost.  Each active low-order bit contributes one
propagation transition and one later restoration transition. -/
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

/-- Restoring `k` carry markers writes exactly `k` inactive low-order bits
and takes one final empty-stack transition. -/
def restore_evalsInTime
    (buffer : State)
    (input markers output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .restore buffer input markers output)
      (some
        (cfg .token none input []
          (List.replicate markers.length false ++
            output)))
      (markers.length + 1) := by
  induction markers generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restore_nil buffer input output))
  | cons marker markers induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .restore buffer input
              (marker :: markers) output)
            (some
              (cfg .restore (some marker) input
                markers (false :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_restore_cons buffer marker input
            markers output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (markers.length + 1)
          (cfg .restore buffer input
            (marker :: markers) output)
          (cfg .restore (some marker) input
            markers (false :: output))
          (some
            (cfg .token none input []
              (List.replicate markers.length false ++
                false :: output)))
          firstStep
          (induction (some marker)
            (false :: output))
      convert complete using 1
      · simp only [List.length_cons,
          List.replicate_succ,
          List.cons_append]
        exact
          congrArg some
            (congrArg
              (cfg .token none input [])
              (by exact (replicate_false_append_cons markers.length output).symm))
      all_goals simp

/-- Exact in-place increment from an arbitrary counter word and arbitrary
pre-existing carry suffix. -/
def increment_evalsInTime
    (buffer : State)
    (input markers bits : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .increment buffer input markers bits)
      (some
        (cfg .token none input []
          (List.replicate markers.length false ++
            successorBits bits)))
      (incrementTime bits + markers.length) := by
  induction bits generalizing buffer markers with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .increment buffer input markers [])
            (some
              (cfg .restore none input markers [true]))
            1 :=
        evalsToInTime_one machine.step
          (step_increment_nil buffer input markers)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (markers.length + 1)
          (cfg .increment buffer input markers [])
          (cfg .restore none input markers [true])
          (some
            (cfg .token none input []
              (List.replicate markers.length false ++
                [true])))
          firstStep
          (restore_evalsInTime none input
            markers [true])
      simpa [incrementTime, successorBits,
        Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using complete
  | cons bit bits induction =>
      cases bit with
      | false =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .increment buffer input markers
                  (false :: bits))
                (some
                  (cfg .restore (some false) input
                    markers (true :: bits)))
                1 :=
            evalsToInTime_one machine.step
              (step_increment_false buffer input
                markers bits)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 (markers.length + 1)
              (cfg .increment buffer input markers
                (false :: bits))
              (cfg .restore (some false) input
                markers (true :: bits))
              (some
                (cfg .token none input []
                  (List.replicate markers.length false ++
                    true :: bits)))
              firstStep
              (restore_evalsInTime (some false)
                input markers (true :: bits))
          simpa [incrementTime, successorBits,
            Nat.add_comm, Nat.add_left_comm,
            Nat.add_assoc] using complete
      | true =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .increment buffer input markers
                  (true :: bits))
                (some
                  (cfg .increment (some true) input
                    (true :: markers) bits))
                1 :=
            evalsToInTime_one machine.step
              (step_increment_true buffer input
                markers bits)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1
              (incrementTime bits +
                (true :: markers).length)
              (cfg .increment buffer input markers
                (true :: bits))
              (cfg .increment (some true) input
                (true :: markers) bits)
              (some
                (cfg .token none input []
                  (List.replicate
                      (true :: markers).length false ++
                    successorBits bits)))
              firstStep
              (induction (some true)
                (true :: markers))
          convert complete using 1
          · simp only [successorBits_true,
              List.length_cons,
              List.replicate_succ,
              List.cons_append]
            exact
              congrArg some
                (congrArg
                  (cfg .token none input [])
                  (by exact replicate_false_append_cons markers.length (successorBits bits)))
          all_goals simp [incrementTime] <;> omega

/-- Increment cost is linear in the physical binary counter length. -/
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

end Undec.Core.Holant.Complexity.TM2FramedListLength
