module

public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShift.Parse
public import Undec.Core.Holant.Encoding.List

/-!
# Entry routing and addition-input assembly

After nested-product parsing, both offsets are stored in reverse order and
the original entry remains on the input stack.  This module:

1. reads the entry’s least-significant bit;
2. copies the entry to the output without changing its order;
3. frames `false :: selectedOffset` as the first addition operand; and
4. discards the unselected offset before the standard halt.

The complete post-parse cost is

```text
2 * entry.length + vertex.length + boundary.length + 4
```

on all three routes: empty, nonempty even, and odd.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- The product first-component frame is the common doubled payload frame
followed by its single delimiter. -/
theorem productFirstFrame_eq_payload_append
    (bits : List Bool) :
    productFirstFrame bits =
      framedListPayload bits ++ [true] := by
  induction bits with
  | nil => rfl
  | cons bit bits induction =>
      simp [productFirstFrame, framedListPayload, induction]

/-! ## Move the entry onto reversal storage -/

def moveEntryVertex_evalsInTime
    (buffer : State)
    (remaining packedReverse packed vertexReverse
      boundaryReverse stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .moveEntryVertex buffer remaining
        packedReverse packed vertexReverse boundaryReverse
        stored output)
      (some
        (cfg .restoreEntryVertex none [] packedReverse packed
          vertexReverse boundaryReverse
          (remaining.reverse ++ stored) output))
      (remaining.length + 1) := by
  induction remaining generalizing buffer stored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_moveEntryVertex_nil buffer packedReverse
            packed vertexReverse boundaryReverse stored output))
  | cons bit remaining induction =>
      have first :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .moveEntryVertex buffer (bit :: remaining)
              packedReverse packed vertexReverse boundaryReverse
              stored output)
            (some
              (cfg .moveEntryVertex (some bit) remaining
                packedReverse packed vertexReverse boundaryReverse
                (bit :: stored) output))
            1 :=
        evalsToInTime_one machine.step
          (step_moveEntryVertex_cons buffer bit remaining
            packedReverse packed vertexReverse boundaryReverse
            stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (cfg .moveEntryVertex buffer (bit :: remaining)
            packedReverse packed vertexReverse boundaryReverse
            stored output)
          (cfg .moveEntryVertex (some bit) remaining
            packedReverse packed vertexReverse boundaryReverse
            (bit :: stored) output)
          (some
            (cfg .restoreEntryVertex none [] packedReverse packed
              vertexReverse boundaryReverse
              (remaining.reverse ++ bit :: stored) output))
          first
          (induction (some bit) (bit :: stored))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

def moveEntryBoundary_evalsInTime
    (buffer : State)
    (remaining packedReverse packed vertexReverse
      boundaryReverse stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .moveEntryBoundary buffer remaining
        packedReverse packed vertexReverse boundaryReverse
        stored output)
      (some
        (cfg .restoreEntryBoundary none [] packedReverse packed
          vertexReverse boundaryReverse
          (remaining.reverse ++ stored) output))
      (remaining.length + 1) := by
  induction remaining generalizing buffer stored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_moveEntryBoundary_nil buffer packedReverse
            packed vertexReverse boundaryReverse stored output))
  | cons bit remaining induction =>
      have first :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .moveEntryBoundary buffer (bit :: remaining)
              packedReverse packed vertexReverse boundaryReverse
              stored output)
            (some
              (cfg .moveEntryBoundary (some bit) remaining
                packedReverse packed vertexReverse boundaryReverse
                (bit :: stored) output))
            1 :=
        evalsToInTime_one machine.step
          (step_moveEntryBoundary_cons buffer bit remaining
            packedReverse packed vertexReverse boundaryReverse
            stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (cfg .moveEntryBoundary buffer (bit :: remaining)
            packedReverse packed vertexReverse boundaryReverse
            stored output)
          (cfg .moveEntryBoundary (some bit) remaining
            packedReverse packed vertexReverse boundaryReverse
            (bit :: stored) output)
          (some
            (cfg .restoreEntryBoundary none [] packedReverse packed
              vertexReverse boundaryReverse
              (remaining.reverse ++ bit :: stored) output))
          first
          (induction (some bit) (bit :: stored))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-! ## Restore the entry in order and prepend the product delimiter -/

def restoreEntryVertex_evalsInTime
    (buffer : State)
    (stored packedReverse packed vertexReverse
      boundaryReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .restoreEntryVertex buffer [] packedReverse packed
        vertexReverse boundaryReverse stored output)
      (some
        (cfg .emitVertex none [] packedReverse packed
          vertexReverse boundaryReverse []
          (true :: stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreEntryVertex_nil buffer packedReverse
            packed vertexReverse boundaryReverse output))
  | cons bit stored induction =>
      have first :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .restoreEntryVertex buffer [] packedReverse
              packed vertexReverse boundaryReverse
              (bit :: stored) output)
            (some
              (cfg .restoreEntryVertex (some bit) [] packedReverse
                packed vertexReverse boundaryReverse stored
                (bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_restoreEntryVertex_cons buffer bit stored
            packedReverse packed vertexReverse
            boundaryReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .restoreEntryVertex buffer [] packedReverse
            packed vertexReverse boundaryReverse
            (bit :: stored) output)
          (cfg .restoreEntryVertex (some bit) [] packedReverse
            packed vertexReverse boundaryReverse stored
            (bit :: output))
          (some
            (cfg .emitVertex none [] packedReverse packed
              vertexReverse boundaryReverse []
              (true :: stored.reverse ++ bit :: output)))
          first
          (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

def restoreEntryBoundary_evalsInTime
    (buffer : State)
    (stored packedReverse packed vertexReverse
      boundaryReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .restoreEntryBoundary buffer [] packedReverse packed
        vertexReverse boundaryReverse stored output)
      (some
        (cfg .emitBoundary none [] packedReverse packed
          vertexReverse boundaryReverse []
          (true :: stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreEntryBoundary_nil buffer packedReverse
            packed vertexReverse boundaryReverse output))
  | cons bit stored induction =>
      have first :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .restoreEntryBoundary buffer [] packedReverse
              packed vertexReverse boundaryReverse
              (bit :: stored) output)
            (some
              (cfg .restoreEntryBoundary (some bit) [] packedReverse
                packed vertexReverse boundaryReverse stored
                (bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_restoreEntryBoundary_cons buffer bit stored
            packedReverse packed vertexReverse
            boundaryReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .restoreEntryBoundary buffer [] packedReverse
            packed vertexReverse boundaryReverse
            (bit :: stored) output)
          (cfg .restoreEntryBoundary (some bit) [] packedReverse
            packed vertexReverse boundaryReverse stored
            (bit :: output))
          (some
            (cfg .emitBoundary none [] packedReverse packed
              vertexReverse boundaryReverse []
              (true :: stored.reverse ++ bit :: output)))
          first
          (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-! ## Emit the selected doubled offset -/

def emitVertex_evalsInTime
    (buffer : State)
    (stored packedReverse packed boundaryReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .emitVertex buffer [] packedReverse packed
        stored boundaryReverse [] output)
      (some
        (cfg .dropBoundary none [] packedReverse packed
          [] boundaryReverse []
          (false :: false ::
            framedListPayload stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emitVertex_nil buffer packedReverse packed
            boundaryReverse output))
  | cons bit stored induction =>
      have first :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .emitVertex buffer [] packedReverse packed
              (bit :: stored) boundaryReverse [] output)
            (some
              (cfg .emitVertex (some bit) [] packedReverse packed
                stored boundaryReverse []
                (false :: bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_emitVertex_cons buffer bit stored
            packedReverse packed boundaryReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .emitVertex buffer [] packedReverse packed
            (bit :: stored) boundaryReverse [] output)
          (cfg .emitVertex (some bit) [] packedReverse packed
            stored boundaryReverse []
            (false :: bit :: output))
          (some
            (cfg .dropBoundary none [] packedReverse packed
              [] boundaryReverse []
              (false :: false ::
                framedListPayload stored.reverse ++
                  false :: bit :: output)))
          first
          (induction (some bit)
            (false :: bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          framedListPayload_append,
          List.append_assoc]

def emitBoundary_evalsInTime
    (buffer : State)
    (stored packedReverse packed vertexReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .emitBoundary buffer [] packedReverse packed
        vertexReverse stored [] output)
      (some
        (cfg .dropVertex none [] packedReverse packed
          vertexReverse [] []
          (false :: false ::
            framedListPayload stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emitBoundary_nil buffer packedReverse packed
            vertexReverse output))
  | cons bit stored induction =>
      have first :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .emitBoundary buffer [] packedReverse packed
              vertexReverse (bit :: stored) [] output)
            (some
              (cfg .emitBoundary (some bit) [] packedReverse packed
                vertexReverse stored []
                (false :: bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_emitBoundary_cons buffer bit stored
            packedReverse packed vertexReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .emitBoundary buffer [] packedReverse packed
            vertexReverse (bit :: stored) [] output)
          (cfg .emitBoundary (some bit) [] packedReverse packed
            vertexReverse stored []
            (false :: bit :: output))
          (some
            (cfg .dropVertex none [] packedReverse packed
              vertexReverse [] []
              (false :: false ::
                framedListPayload stored.reverse ++
                  false :: bit :: output)))
          first
          (induction (some bit)
            (false :: bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          framedListPayload_append,
          List.append_assoc]

/-! ## Discard the unselected offset and halt -/

def dropVertex_evalsInTime
    (buffer : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .dropVertex buffer [] [] [] stored [] [] output)
      (some (Turing.haltList machine output))
      (stored.length + 1) := by
  induction stored generalizing buffer with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_dropVertex_nil buffer output))
  | cons bit stored induction =>
      have first :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .dropVertex buffer [] [] []
              (bit :: stored) [] [] output)
            (some
              (cfg .dropVertex (some bit) [] [] []
                stored [] [] output))
            1 :=
        evalsToInTime_one machine.step
          (step_dropVertex_cons buffer bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .dropVertex buffer [] [] []
            (bit :: stored) [] [] output)
          (cfg .dropVertex (some bit) [] [] []
            stored [] [] output)
          (some (Turing.haltList machine output))
          first (induction (some bit))
      simpa using complete

def dropBoundary_evalsInTime
    (buffer : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .dropBoundary buffer [] [] [] [] stored [] output)
      (some (Turing.haltList machine output))
      (stored.length + 1) := by
  induction stored generalizing buffer with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_dropBoundary_nil buffer output))
  | cons bit stored induction =>
      have first :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .dropBoundary buffer [] [] [] []
              (bit :: stored) [] output)
            (some
              (cfg .dropBoundary (some bit) [] [] [] []
                stored [] output))
            1 :=
        evalsToInTime_one machine.step
          (step_dropBoundary_cons buffer bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .dropBoundary buffer [] [] [] []
            (bit :: stored) [] output)
          (cfg .dropBoundary (some bit) [] [] [] []
            stored [] output)
          (some (Turing.haltList machine output))
          first (induction (some bit))
      simpa using complete

/-! ## Complete parity routes -/

/-- Exact post-parse cost, independent of the parity branch. -/
def buildTime
    (vertex boundary entry : List Bool) : ℕ :=
  2 * entry.length +
    vertex.length + boundary.length + 4

/-- Empty and even entries take the vertex-offset route. -/
def buildVertex_evalsInTime
    (vertex boundary entry : List Bool)
    (heven :
      entry.head?.getD false = false) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .entryHead none entry [] []
        vertex.reverse boundary.reverse [] [])
      (some
        (Turing.haltList machine
          (additionInputEncoding.encode
            (false :: vertex, entry))))
      (buildTime vertex boundary entry) := by
  cases entry with
  | nil =>
      have head :=
        evalsToInTime_one machine.step
          (step_entryHead_nil none [] []
            vertex.reverse boundary.reverse [] [])
      have restore :=
        restoreEntryVertex_evalsInTime none []
          [] [] vertex.reverse boundary.reverse []
      have emit :=
        emitVertex_evalsInTime none vertex.reverse
          [] [] boundary.reverse [true]
      have drop :=
        dropBoundary_evalsInTime none boundary.reverse
          (false :: false ::
            framedListPayload vertex ++ [true])
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .entryHead none [] [] []
            vertex.reverse boundary.reverse [] [])
          (cfg .restoreEntryVertex none [] [] []
            vertex.reverse boundary.reverse [] [])
          (some
            (cfg .emitVertex none [] [] []
              vertex.reverse boundary.reverse [] [true]))
          head (by simpa using restore)
      have firstThree :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (vertex.length + 1)
          (cfg .entryHead none [] [] []
            vertex.reverse boundary.reverse [] [])
          (cfg .emitVertex none [] [] []
            vertex.reverse boundary.reverse [] [true])
          (some
            (cfg .dropBoundary none [] [] [] []
              boundary.reverse []
              (false :: false ::
                framedListPayload vertex ++ [true])))
          (by simpa using firstTwo)
          (by simpa using emit)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step
          (2 + (vertex.length + 1))
          (boundary.length + 1)
          (cfg .entryHead none [] [] []
            vertex.reverse boundary.reverse [] [])
          (cfg .dropBoundary none [] [] [] []
            boundary.reverse []
            (false :: false ::
              framedListPayload vertex ++ [true]))
          (some
            (Turing.haltList machine
              (false :: false ::
                framedListPayload vertex ++ [true])))
          (by
            simpa [Nat.add_comm, Nat.add_left_comm,
              Nat.add_assoc] using firstThree)
          (by simpa using drop)
      convert complete using 1 <;>
        simp [additionInputEncoding,
          prodBitEncoding_encode, bitstringEncoding_encode,
          productFirstFrame_eq_payload_append, buildTime,
          Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc]
  | cons tag tail =>
      cases tag with
      | false =>
          have head :=
            evalsToInTime_one machine.step
              (step_entryHead_even none tail [] []
                vertex.reverse boundary.reverse [] [])
          have move :=
            moveEntryVertex_evalsInTime (some false)
              tail [] [] vertex.reverse boundary.reverse
              [false] []
          have restore :=
            restoreEntryVertex_evalsInTime none
              (tail.reverse ++ [false])
              [] [] vertex.reverse boundary.reverse []
          have emit :=
            emitVertex_evalsInTime none vertex.reverse
              [] [] boundary.reverse
              (true :: false :: tail)
          have drop :=
            dropBoundary_evalsInTime none boundary.reverse
              (false :: false ::
                framedListPayload vertex ++
                  true :: false :: tail)
          have firstTwo :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 (tail.length + 1)
              (cfg .entryHead none (false :: tail) [] []
                vertex.reverse boundary.reverse [] [])
              (cfg .moveEntryVertex (some false) tail [] []
                vertex.reverse boundary.reverse [false] [])
              (some
                (cfg .restoreEntryVertex none [] [] []
                  vertex.reverse boundary.reverse
                  (tail.reverse ++ [false]) []))
              head move
          have firstThree :=
            StateTransition.EvalsToInTime.trans
              machine.step
              (1 + (tail.length + 1))
              ((tail.reverse ++ [false]).length + 1)
              (cfg .entryHead none (false :: tail) [] []
                vertex.reverse boundary.reverse [] [])
              (cfg .restoreEntryVertex none [] [] []
                vertex.reverse boundary.reverse
                (tail.reverse ++ [false]) [])
              (some
                (cfg .emitVertex none [] [] []
                  vertex.reverse boundary.reverse []
                  (true :: false :: tail)))
              (by
                simpa [Nat.add_comm, Nat.add_left_comm,
                  Nat.add_assoc] using firstTwo)
              (by simpa [List.reverse_append] using restore)
          have firstFour :=
            StateTransition.EvalsToInTime.trans
              machine.step
              ((1 + (tail.length + 1)) +
                ((tail.reverse ++ [false]).length + 1))
              (vertex.length + 1)
              (cfg .entryHead none (false :: tail) [] []
                vertex.reverse boundary.reverse [] [])
              (cfg .emitVertex none [] [] []
                vertex.reverse boundary.reverse []
                (true :: false :: tail))
              (some
                (cfg .dropBoundary none [] [] [] []
                  boundary.reverse []
                  (false :: false ::
                    framedListPayload vertex ++
                      true :: false :: tail)))
              (by
                simpa [Nat.add_comm, Nat.add_left_comm,
                  Nat.add_assoc] using firstThree)
              (by simpa using emit)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step
              (((1 + (tail.length + 1)) +
                ((tail.reverse ++ [false]).length + 1)) +
                (vertex.length + 1))
              (boundary.length + 1)
              (cfg .entryHead none (false :: tail) [] []
                vertex.reverse boundary.reverse [] [])
              (cfg .dropBoundary none [] [] [] []
                boundary.reverse []
                (false :: false ::
                  framedListPayload vertex ++
                    true :: false :: tail))
              (some
                (Turing.haltList machine
                  (false :: false ::
                    framedListPayload vertex ++
                      true :: false :: tail)))
              (by
                simpa [Nat.add_comm, Nat.add_left_comm,
                  Nat.add_assoc] using firstFour)
              (by simpa using drop)
          convert complete using 1 <;>
            simp [additionInputEncoding,
              prodBitEncoding_encode,
              bitstringEncoding_encode,
              productFirstFrame_eq_payload_append,
              buildTime,
              Nat.add_comm, Nat.add_left_comm,
              Nat.add_assoc]
          omega
      | true =>
          simp at heven

/-- Odd entries take the boundary-offset route. -/
def buildBoundary_evalsInTime
    (vertex boundary tail : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .entryHead none (true :: tail) [] []
        vertex.reverse boundary.reverse [] [])
      (some
        (Turing.haltList machine
          (additionInputEncoding.encode
            (false :: boundary, true :: tail))))
      (buildTime vertex boundary (true :: tail)) := by
  have head :=
    evalsToInTime_one machine.step
      (step_entryHead_odd none tail [] []
        vertex.reverse boundary.reverse [] [])
  have move :=
    moveEntryBoundary_evalsInTime (some true)
      tail [] [] vertex.reverse boundary.reverse
      [true] []
  have restore :=
    restoreEntryBoundary_evalsInTime none
      (tail.reverse ++ [true])
      [] [] vertex.reverse boundary.reverse []
  have emit :=
    emitBoundary_evalsInTime none boundary.reverse
      [] [] vertex.reverse
      (true :: true :: tail)
  have drop :=
    dropVertex_evalsInTime none vertex.reverse
      (false :: false ::
        framedListPayload boundary ++
          true :: true :: tail)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 (tail.length + 1)
      (cfg .entryHead none (true :: tail) [] []
        vertex.reverse boundary.reverse [] [])
      (cfg .moveEntryBoundary (some true) tail [] []
        vertex.reverse boundary.reverse [true] [])
      (some
        (cfg .restoreEntryBoundary none [] [] []
          vertex.reverse boundary.reverse
          (tail.reverse ++ [true]) []))
      head move
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (1 + (tail.length + 1))
      ((tail.reverse ++ [true]).length + 1)
      (cfg .entryHead none (true :: tail) [] []
        vertex.reverse boundary.reverse [] [])
      (cfg .restoreEntryBoundary none [] [] []
        vertex.reverse boundary.reverse
        (tail.reverse ++ [true]) [])
      (some
        (cfg .emitBoundary none [] [] []
          vertex.reverse boundary.reverse []
          (true :: true :: tail)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa [List.reverse_append] using restore)
  have firstFour :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((1 + (tail.length + 1)) +
        ((tail.reverse ++ [true]).length + 1))
      (boundary.length + 1)
      (cfg .entryHead none (true :: tail) [] []
        vertex.reverse boundary.reverse [] [])
      (cfg .emitBoundary none [] [] []
        vertex.reverse boundary.reverse []
        (true :: true :: tail))
      (some
        (cfg .dropVertex none [] [] []
          vertex.reverse [] []
          (false :: false ::
            framedListPayload boundary ++
              true :: true :: tail)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by simpa using emit)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (((1 + (tail.length + 1)) +
        ((tail.reverse ++ [true]).length + 1)) +
        (boundary.length + 1))
      (vertex.length + 1)
      (cfg .entryHead none (true :: tail) [] []
        vertex.reverse boundary.reverse [] [])
      (cfg .dropVertex none [] [] []
        vertex.reverse [] []
        (false :: false ::
          framedListPayload boundary ++
            true :: true :: tail))
      (some
        (Turing.haltList machine
          (false :: false ::
            framedListPayload boundary ++
              true :: true :: tail)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstFour)
      (by simpa using drop)
  convert complete using 1 <;>
    simp [additionInputEncoding,
      prodBitEncoding_encode, bitstringEncoding_encode,
      productFirstFrame_eq_payload_append, buildTime,
      Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc]
  omega

/-- Complete post-parse run, with the parity route selected from the
physical least-significant entry bit. -/
def build_evalsInTime
    (vertex boundary entry : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .entryHead none entry [] []
        vertex.reverse boundary.reverse [] [])
      (some
        (Turing.haltList machine
          (additionInputEncoding.encode
            (prepareWords ((vertex, boundary), entry)))))
      (buildTime vertex boundary entry) := by
  cases entry with
  | nil =>
      simpa [prepareWords, selectedOffset] using
        (buildVertex_evalsInTime vertex boundary []
          (by rfl))
  | cons tag tail =>
      cases tag with
      | false =>
          simpa [prepareWords, selectedOffset] using
            (buildVertex_evalsInTime vertex boundary
              (false :: tail) (by rfl))
      | true =>
          simpa [prepareWords, selectedOffset] using
            (buildBoundary_evalsInTime vertex boundary tail)

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift
