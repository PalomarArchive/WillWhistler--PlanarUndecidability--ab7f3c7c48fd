module

public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShift.Local

/-!
# Exact nested-product parsing for attachment shifting

The input is a product whose first component is itself the encoded pair of
offset words.  This module strips the outer frame, restores the packed pair,
parses the vertex word, and reverses the remaining boundary word.  Entry
parity and output assembly are left to the next layer.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Strip one outer first-component frame onto reversal storage. -/
def scanOuter_evalsInTime
    (buffer : State)
    (packed remaining stored work vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .outerToken buffer
        (productFirstFrame packed ++ remaining)
        stored work vertexReverse boundaryReverse
        entryReverse output)
      (some
        (cfg .restorePacked (some true) remaining
          (packed.reverse ++ stored) work vertexReverse
          boundaryReverse entryReverse output))
      (2 * packed.length + 1) := by
  induction packed generalizing buffer stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_outerToken_delimiter buffer remaining
            stored work vertexReverse boundaryReverse
            entryReverse output))
  | cons bit packed induction =>
      have token :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .outerToken buffer
              (productFirstFrame (bit :: packed) ++ remaining)
              stored work vertexReverse boundaryReverse
              entryReverse output)
            (some
              (cfg .outerPayload (some false)
                (bit ::
                  (productFirstFrame packed ++ remaining))
                stored work vertexReverse boundaryReverse
                entryReverse output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [productFirstFrame,
              List.append_assoc] using
              (step_outerToken_payload buffer bit
                (productFirstFrame packed ++ remaining)
                stored work vertexReverse boundaryReverse
                entryReverse output))
      have payload :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .outerPayload (some false)
              (bit ::
                (productFirstFrame packed ++ remaining))
              stored work vertexReverse boundaryReverse
              entryReverse output)
            (some
              (cfg .outerToken (some bit)
                (productFirstFrame packed ++ remaining)
                (bit :: stored) work vertexReverse
                boundaryReverse entryReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_outerPayload (some false) bit
            (productFirstFrame packed ++ remaining)
            stored work vertexReverse boundaryReverse
            entryReverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .outerToken buffer
            (productFirstFrame (bit :: packed) ++ remaining)
            stored work vertexReverse boundaryReverse
            entryReverse output)
          (cfg .outerPayload (some false)
            (bit ::
              (productFirstFrame packed ++ remaining))
            stored work vertexReverse boundaryReverse
            entryReverse output)
          (some
            (cfg .outerToken (some bit)
              (productFirstFrame packed ++ remaining)
              (bit :: stored) work vertexReverse
              boundaryReverse entryReverse output))
          token payload
      have tail :=
        induction (some bit) (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * packed.length + 1)
          (cfg .outerToken buffer
            (productFirstFrame (bit :: packed) ++ remaining)
            stored work vertexReverse boundaryReverse
            entryReverse output)
          (cfg .outerToken (some bit)
            (productFirstFrame packed ++ remaining)
            (bit :: stored) work vertexReverse
            boundaryReverse entryReverse output)
          (some
            (cfg .restorePacked (some true) remaining
              (packed.reverse ++ bit :: stored)
              work vertexReverse boundaryReverse
              entryReverse output))
          (by simpa using firstTwo)
          tail
      convert complete using 1 <;>
        (simp [List.reverse_cons, List.append_assoc] <;>
          omega)

/-- Restore the stripped packed pair in its original order. -/
def restorePacked_evalsInTime
    (buffer : State)
    (stored input packed vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .restorePacked buffer input stored packed
        vertexReverse boundaryReverse entryReverse output)
      (some
        (cfg .innerToken none input []
          (stored.reverse ++ packed) vertexReverse
          boundaryReverse entryReverse output))
      (stored.length + 1) := by
  induction stored generalizing buffer packed with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restorePacked_nil buffer input packed
            vertexReverse boundaryReverse entryReverse output))
  | cons bit stored induction =>
      have first :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .restorePacked buffer input (bit :: stored)
              packed vertexReverse boundaryReverse
              entryReverse output)
            (some
              (cfg .restorePacked (some bit) input stored
                (bit :: packed) vertexReverse boundaryReverse
                entryReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_restorePacked_cons buffer bit stored input
            packed vertexReverse boundaryReverse
            entryReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .restorePacked buffer input (bit :: stored)
            packed vertexReverse boundaryReverse
            entryReverse output)
          (cfg .restorePacked (some bit) input stored
            (bit :: packed) vertexReverse boundaryReverse
            entryReverse output)
          (some
            (cfg .innerToken none input []
              (stored.reverse ++ bit :: packed)
              vertexReverse boundaryReverse
              entryReverse output))
          first
          (induction (some bit) (bit :: packed))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Parse the inner vertex first-component frame. -/
def scanInner_evalsInTime
    (buffer : State)
    (vertex remaining input packedReverse stored
      boundaryReverse entryReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .innerToken buffer input packedReverse
        (productFirstFrame vertex ++ remaining)
        stored boundaryReverse entryReverse output)
      (some
        (cfg .moveBoundary (some true) input packedReverse
          remaining (vertex.reverse ++ stored)
          boundaryReverse entryReverse output))
      (2 * vertex.length + 1) := by
  induction vertex generalizing buffer stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_innerToken_delimiter buffer remaining input
            packedReverse stored boundaryReverse
            entryReverse output))
  | cons bit vertex induction =>
      have token :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .innerToken buffer input packedReverse
              (productFirstFrame (bit :: vertex) ++ remaining)
              stored boundaryReverse entryReverse output)
            (some
              (cfg .innerPayload (some false) input packedReverse
                (bit ::
                  (productFirstFrame vertex ++ remaining))
                stored boundaryReverse entryReverse output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [productFirstFrame,
              List.append_assoc] using
              (step_innerToken_payload buffer bit
                (productFirstFrame vertex ++ remaining)
                input packedReverse stored boundaryReverse
                entryReverse output))
      have payload :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .innerPayload (some false) input packedReverse
              (bit ::
                (productFirstFrame vertex ++ remaining))
              stored boundaryReverse entryReverse output)
            (some
              (cfg .innerToken (some bit) input packedReverse
                (productFirstFrame vertex ++ remaining)
                (bit :: stored) boundaryReverse
                entryReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_innerPayload (some false) bit
            (productFirstFrame vertex ++ remaining)
            input packedReverse stored boundaryReverse
            entryReverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .innerToken buffer input packedReverse
            (productFirstFrame (bit :: vertex) ++ remaining)
            stored boundaryReverse entryReverse output)
          (cfg .innerPayload (some false) input packedReverse
            (bit ::
              (productFirstFrame vertex ++ remaining))
            stored boundaryReverse entryReverse output)
          (some
            (cfg .innerToken (some bit) input packedReverse
              (productFirstFrame vertex ++ remaining)
              (bit :: stored) boundaryReverse
              entryReverse output))
          token payload
      have tail :=
        induction (some bit) (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * vertex.length + 1)
          (cfg .innerToken buffer input packedReverse
            (productFirstFrame (bit :: vertex) ++ remaining)
            stored boundaryReverse entryReverse output)
          (cfg .innerToken (some bit) input packedReverse
            (productFirstFrame vertex ++ remaining)
            (bit :: stored) boundaryReverse
            entryReverse output)
          (some
            (cfg .moveBoundary (some true) input packedReverse
              remaining (vertex.reverse ++ bit :: stored)
              boundaryReverse entryReverse output))
          (by simpa using firstTwo)
          tail
      convert complete using 1 <;>
        (simp [List.reverse_cons, List.append_assoc] <;>
          omega)

/-- Move the unframed boundary word onto reversal storage. -/
def moveBoundary_evalsInTime
    (buffer : State)
    (boundary input packedReverse vertexReverse
      stored entryReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .moveBoundary buffer input packedReverse boundary
        vertexReverse stored entryReverse output)
      (some
        (cfg .entryHead none input packedReverse []
          vertexReverse (boundary.reverse ++ stored)
          entryReverse output))
      (boundary.length + 1) := by
  induction boundary generalizing buffer stored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_moveBoundary_nil buffer input packedReverse
            vertexReverse stored entryReverse output))
  | cons bit boundary induction =>
      have first :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .moveBoundary buffer input packedReverse
              (bit :: boundary) vertexReverse stored
              entryReverse output)
            (some
              (cfg .moveBoundary (some bit) input packedReverse
                boundary vertexReverse (bit :: stored)
                entryReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_moveBoundary_cons buffer bit boundary input
            packedReverse vertexReverse stored
            entryReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (boundary.length + 1)
          (cfg .moveBoundary buffer input packedReverse
            (bit :: boundary) vertexReverse stored
            entryReverse output)
          (cfg .moveBoundary (some bit) input packedReverse
            boundary vertexReverse (bit :: stored)
            entryReverse output)
          (some
            (cfg .entryHead none input packedReverse []
              vertexReverse
              (boundary.reverse ++ bit :: stored)
              entryReverse output))
          first
          (induction (some bit) (bit :: stored))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Exact cost of the complete nested offset parse. -/
def parseTime
    (vertex boundary : List Bool) : ℕ :=
  let packed := productFirstFrame vertex ++ boundary
  (2 * packed.length + 1) +
    (packed.length + 1) +
    (2 * vertex.length + 1) +
    (boundary.length + 1)

/-- Complete parse from the standard nested-product word to reversed
vertex and boundary offset stacks. -/
def parseOffsets_evalsInTime
    (vertex boundary entry : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .outerToken none
        (productFirstFrame
            (productFirstFrame vertex ++ boundary) ++
          entry)
        [] [] [] [] [] [])
      (some
        (cfg .entryHead none entry [] []
          vertex.reverse boundary.reverse [] []))
      (parseTime vertex boundary) := by
  let packed := productFirstFrame vertex ++ boundary
  have outer :=
    scanOuter_evalsInTime none packed entry
      [] [] [] [] [] []
  have restore :=
    restorePacked_evalsInTime (some true)
      packed.reverse entry [] [] [] [] []
  have inner :=
    scanInner_evalsInTime none vertex boundary
      entry [] [] [] [] []
  have boundaryRun :=
    moveBoundary_evalsInTime (some true)
      boundary entry [] vertex.reverse [] [] []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * packed.length + 1)
      (packed.reverse.length + 1)
      (cfg .outerToken none
        (productFirstFrame packed ++ entry)
        [] [] [] [] [] [])
      (cfg .restorePacked (some true) entry
        packed.reverse [] [] [] [] [])
      (some
        (cfg .innerToken none entry [] packed
          [] [] [] []))
      (by simpa using outer)
      (by simpa [packed] using restore)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((2 * packed.length + 1) +
        (packed.length + 1))
      (2 * vertex.length + 1)
      (cfg .outerToken none
        (productFirstFrame packed ++ entry)
        [] [] [] [] [] [])
      (cfg .innerToken none entry [] packed
        [] [] [] [])
      (some
        (cfg .moveBoundary (some true) entry []
          boundary vertex.reverse [] [] []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa [packed] using inner)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((2 * packed.length + 1) +
        (packed.length + 1) +
        (2 * vertex.length + 1))
      (boundary.length + 1)
      (cfg .outerToken none
        (productFirstFrame packed ++ entry)
        [] [] [] [] [] [])
      (cfg .moveBoundary (some true) entry []
        boundary vertex.reverse [] [] [])
      (some
        (cfg .entryHead none entry [] []
          vertex.reverse boundary.reverse [] []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by simpa using boundaryRun)
  convert complete using 1
  simp [packed, parseTime,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc]

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift
