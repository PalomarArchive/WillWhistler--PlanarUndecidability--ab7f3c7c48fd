module

public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase.Local

/-!
# Exact canonical predecessor for bounded select/erase

The retained requested index is decremented once after each skipped
physical frame.  This module isolates that in-place little-endian borrow
kernel.  `predecessorBits` gives its literal word semantics, and the
canonical bridge proves

```text
predecessorBits (encode (n+1)) = encode n.
```

The recursive run follows only the inactive least-significant prefix of
the stored word.  Its private borrow markers are restored explicitly.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Literal little-endian predecessor with removal of the newly inactive
most-significant bit.  It is used only on positive canonical words in the
public run. -/
def predecessorBits : List Bool → List Bool
  | [] => []
  | false :: bits =>
      true :: predecessorBits bits
  | true :: [] => []
  | true :: bit :: bits =>
      false :: bit :: bits

@[simp]
theorem predecessorBits_nil :
    predecessorBits [] = [] :=
  rfl

@[simp]
theorem predecessorBits_false
    (bits : List Bool) :
    predecessorBits (false :: bits) =
      true :: predecessorBits bits :=
  rfl

@[simp]
theorem predecessorBits_true_nil :
    predecessorBits [true] = [] :=
  rfl

@[simp]
theorem predecessorBits_true_cons
    (bit : Bool)
    (bits : List Bool) :
    predecessorBits (true :: bit :: bits) =
      false :: bit :: bits :=
  rfl

/-- The literal borrow update is canonical predecessor on every positive
canonical natural word. -/
theorem predecessorBits_encodeSucc
    (value : ℕ) :
    predecessorBits
        (natBitEncoding.encode (value + 1)) =
      natBitEncoding.encode value := by
  induction value using Nat.binaryRec' with
  | zero =>
      rfl
  | bit bit value canonical induction =>
      cases bit with
      | false =>
          have hvalue : value ≠ 0 := by
            intro hzero
            have impossible := canonical hzero
            contradiction
          simp only [Nat.bit_val,
            Bool.toNat_false, Nat.add_zero]
          rw [natBitEncoding_encode_two_mul_add_one]
          rw [natBitEncoding_encode_two_mul,
            ite_eq_right hvalue]
          have hword :
              natBitEncoding.encode value ≠ [] :=
            (natBitEncoding_encode_eq_nil_iff
              value).not.mpr hvalue
          cases hencode :
              natBitEncoding.encode value with
          | nil =>
              exact False.elim (hword hencode)
          | cons head tail =>
              rfl
      | true =>
          simp only [Nat.bit_val, Bool.toNat_true]
          rw [show
              2 * value + 1 + 1 =
                2 * (value + 1) by omega,
            natBitEncoding_encode_two_mul,
            ite_eq_right (by omega),
            natBitEncoding_encode_two_mul_add_one]
          simpa [predecessorBits] using
            congrArg (true :: ·) induction

/-- Exact predecessor-kernel cost.  Each propagated borrow contributes one
scan transition and one later restoration transition. -/
def decrementTime : List Bool → ℕ
  | [] => 2
  | false :: bits => decrementTime bits + 2
  | true :: _ => 3

private theorem replicate_true_append_cons
    (count : ℕ)
    (suffix : List Bool) :
    List.replicate count true ++ true :: suffix =
      true ::
        (List.replicate count true ++ suffix) := by
  induction count with
  | zero =>
      rfl
  | succ count induction =>
      simp only [List.replicate_succ,
        List.cons_append]
      rw [induction]

/-- Restoring borrow markers writes one active low-order bit per marker and
then returns to physical list dispatch. -/
def restoreBorrow_evalsInTime
    (buffer : State)
    (input index markers selectedReverse erasedReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .restoreBorrow buffer input []
        index markers selectedReverse erasedReverse output)
      (some
        (cfg .listStart none input []
          (List.replicate markers.length true ++ index)
          [] selectedReverse erasedReverse output))
      (markers.length + 1) := by
  induction markers generalizing buffer index with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreBorrow_nil buffer input index
            selectedReverse erasedReverse output))
  | cons marker markers induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .restoreBorrow buffer input []
              index (marker :: markers) selectedReverse
              erasedReverse output)
            (some
              (cfg .restoreBorrow (some marker) input []
                (true :: index) markers selectedReverse
                erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_restoreBorrow_cons buffer marker input
            index markers selectedReverse erasedReverse
            output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (markers.length + 1)
          (cfg .restoreBorrow buffer input []
            index (marker :: markers) selectedReverse
            erasedReverse output)
          (cfg .restoreBorrow (some marker) input []
            (true :: index) markers selectedReverse
            erasedReverse output)
          (some
            (cfg .listStart none input []
              (List.replicate markers.length true ++
                true :: index)
              [] selectedReverse erasedReverse output))
          firstStep
          (induction (some marker) (true :: index))
      have hindex : List.replicate (marker :: markers).length true ++ index =
          List.replicate markers.length true ++ true :: index := by
        simp only [List.length_cons, List.replicate_succ', List.append_assoc,
          List.singleton_append]
      rw [hindex]
      simpa only [List.length_cons] using complete

/-- Exact in-place predecessor from an arbitrary word and arbitrary
pre-existing borrow suffix. -/
def decrement_evalsInTime
    (buffer : State)
    (input bits markers selectedReverse erasedReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .decrement buffer input []
        bits markers selectedReverse erasedReverse output)
      (some
        (cfg .listStart none input []
          (List.replicate markers.length true ++
            predecessorBits bits)
          [] selectedReverse erasedReverse output))
      (decrementTime bits + markers.length) := by
  induction bits generalizing buffer markers with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .decrement buffer input [] []
              markers selectedReverse erasedReverse output)
            (some
              (cfg .restoreBorrow none input [] []
                markers selectedReverse erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_decrement_nil buffer input markers
            selectedReverse erasedReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (markers.length + 1)
          (cfg .decrement buffer input [] []
            markers selectedReverse erasedReverse output)
          (cfg .restoreBorrow none input [] []
            markers selectedReverse erasedReverse output)
          (some
            (cfg .listStart none input []
              (List.replicate markers.length true)
              [] selectedReverse erasedReverse output))
          firstStep
          (by
            simpa using
              (restoreBorrow_evalsInTime none input []
                markers selectedReverse erasedReverse output))
      simpa [decrementTime, predecessorBits,
        Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using complete
  | cons bit bits induction =>
      cases bit with
      | false =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .decrement buffer input []
                  (false :: bits) markers selectedReverse
                  erasedReverse output)
                (some
                  (cfg .decrement (some false) input []
                    bits (true :: markers) selectedReverse
                    erasedReverse output))
                1 :=
            evalsToInTime_one machine.step
              (step_decrement_false buffer input bits
                markers selectedReverse erasedReverse
                output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1
              (decrementTime bits +
                (true :: markers).length)
              (cfg .decrement buffer input []
                (false :: bits) markers selectedReverse
                erasedReverse output)
              (cfg .decrement (some false) input []
                bits (true :: markers) selectedReverse
                erasedReverse output)
              (some
                (cfg .listStart none input []
                  (List.replicate
                      (true :: markers).length true ++
                    predecessorBits bits)
                  [] selectedReverse erasedReverse output))
              firstStep
              (induction (some false)
                (true :: markers))
          convert complete using 1
          · simp only [predecessorBits_false,
              List.length_cons,
              List.replicate_succ,
              List.cons_append]
            exact
              congrArg some
                (congrArg
                  (fun replacement =>
                    cfg .listStart none input []
                      replacement [] selectedReverse
                      erasedReverse output)
                  (by exact replicate_true_append_cons markers.length (predecessorBits bits)))
          · simp [decrementTime]
            omega
      | true =>
          cases bits with
          | nil =>
              have firstStep :
                  StateTransition.EvalsToInTime
                    machine.step
                    (cfg .decrement buffer input []
                      [true] markers selectedReverse
                      erasedReverse output)
                    (some
                      (cfg .decrementTop (some true)
                        input [] [] markers selectedReverse
                        erasedReverse output))
                    1 :=
                evalsToInTime_one machine.step
                  (step_decrement_true buffer input []
                    markers selectedReverse erasedReverse
                    output)
              have secondStep :
                  StateTransition.EvalsToInTime
                    machine.step
                    (cfg .decrementTop (some true)
                      input [] [] markers selectedReverse
                      erasedReverse output)
                    (some
                      (cfg .restoreBorrow none input [] []
                        markers selectedReverse erasedReverse
                        output))
                    1 :=
                evalsToInTime_one machine.step
                  (step_decrementTop_nil (some true)
                    input markers selectedReverse
                    erasedReverse output)
              have firstTwo :=
                StateTransition.EvalsToInTime.trans
                  machine.step 1 1
                  (cfg .decrement buffer input []
                    [true] markers selectedReverse
                    erasedReverse output)
                  (cfg .decrementTop (some true)
                    input [] [] markers selectedReverse
                    erasedReverse output)
                  (some
                    (cfg .restoreBorrow none input [] []
                      markers selectedReverse erasedReverse
                      output))
                  firstStep secondStep
              have complete :=
                StateTransition.EvalsToInTime.trans
                  machine.step 2 (markers.length + 1)
                  (cfg .decrement buffer input []
                    [true] markers selectedReverse
                    erasedReverse output)
                  (cfg .restoreBorrow none input [] []
                    markers selectedReverse erasedReverse
                    output)
                  (some
                    (cfg .listStart none input []
                      (List.replicate markers.length true)
                      [] selectedReverse erasedReverse output))
                  (by simpa using firstTwo)
                  (by
                    simpa using
                      (restoreBorrow_evalsInTime none input
                        [] markers selectedReverse
                        erasedReverse output))
              simpa [decrementTime, predecessorBits,
                Nat.add_comm, Nat.add_left_comm,
                Nat.add_assoc] using complete
          | cons head tail =>
              have firstStep :
                  StateTransition.EvalsToInTime
                    machine.step
                    (cfg .decrement buffer input []
                      (true :: head :: tail) markers
                      selectedReverse erasedReverse output)
                    (some
                      (cfg .decrementTop (some true)
                        input [] (head :: tail) markers
                        selectedReverse erasedReverse output))
                    1 :=
                evalsToInTime_one machine.step
                  (step_decrement_true buffer input
                    (head :: tail) markers selectedReverse
                    erasedReverse output)
              have secondStep :
                  StateTransition.EvalsToInTime
                    machine.step
                    (cfg .decrementTop (some true)
                      input [] (head :: tail) markers
                      selectedReverse erasedReverse output)
                    (some
                      (cfg .restoreBorrow (some head)
                        input [] (false :: head :: tail)
                        markers selectedReverse erasedReverse
                        output))
                    1 :=
                evalsToInTime_one machine.step
                  (step_decrementTop_cons (some true)
                    head input tail markers selectedReverse
                    erasedReverse output)
              have firstTwo :=
                StateTransition.EvalsToInTime.trans
                  machine.step 1 1
                  (cfg .decrement buffer input []
                    (true :: head :: tail) markers
                    selectedReverse erasedReverse output)
                  (cfg .decrementTop (some true)
                    input [] (head :: tail) markers
                    selectedReverse erasedReverse output)
                  (some
                    (cfg .restoreBorrow (some head)
                      input [] (false :: head :: tail)
                      markers selectedReverse erasedReverse
                      output))
                  firstStep secondStep
              have complete :=
                StateTransition.EvalsToInTime.trans
                  machine.step 2 (markers.length + 1)
                  (cfg .decrement buffer input []
                    (true :: head :: tail) markers
                    selectedReverse erasedReverse output)
                  (cfg .restoreBorrow (some head)
                    input [] (false :: head :: tail)
                    markers selectedReverse erasedReverse
                    output)
                  (some
                    (cfg .listStart none input []
                      (List.replicate markers.length true ++
                        false :: head :: tail)
                      [] selectedReverse erasedReverse output))
                  (by simpa using firstTwo)
                  (restoreBorrow_evalsInTime
                    (some head) input
                    (false :: head :: tail) markers
                    selectedReverse erasedReverse output)
              simpa [decrementTime, predecessorBits,
                Nat.add_comm, Nat.add_left_comm,
                Nat.add_assoc] using complete

/-- Exact canonical predecessor call used after one retained list frame. -/
def decrementNat_evalsInTime
    (buffer : State)
    (input : List Bool)
    (value : ℕ)
    (selectedReverse erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .decrement buffer input []
        (natBitEncoding.encode (value + 1)) []
        selectedReverse erasedReverse output)
      (some
        (cfg .listStart none input []
          (natBitEncoding.encode value) []
          selectedReverse erasedReverse output))
      (decrementTime
        (natBitEncoding.encode (value + 1))) := by
  have run :=
    decrement_evalsInTime buffer input
      (natBitEncoding.encode (value + 1)) []
      selectedReverse erasedReverse output
  rw [predecessorBits_encodeSucc value] at run
  simpa using run

/-- Predecessor cost is linear in the physical retained-index word. -/
theorem decrementTime_le
    (bits : List Bool) :
    decrementTime bits ≤ 2 * bits.length + 3 := by
  induction bits with
  | nil =>
      simp [decrementTime]
  | cons bit bits induction =>
      cases bit <;>
        simp only [decrementTime,
          List.length_cons] <;>
        omega

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
