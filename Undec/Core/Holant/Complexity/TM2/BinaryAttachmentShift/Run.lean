module

public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShift.Build

/-!
# Complete attachment-shift preparation run

This module composes nested offset parsing with the parity-selected build
phase.  The endpoint is an exact standard initial-to-halt run for arbitrary
little-endian offset and entry words.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift

open Turing

/-- Exact total preparation cost. -/
def preparationTime
    (vertex boundary entry : List Bool) : ℕ :=
  parseTime vertex boundary +
    buildTime vertex boundary entry

/-- Complete standard run for the preparation function. -/
def prepareWords_evalsInTime
    (vertex boundary entry : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (inputEncoding.encode
          ((vertex, boundary), entry)))
      (some
        (Turing.haltList machine
          (additionInputEncoding.encode
            (prepareWords
              ((vertex, boundary), entry)))))
      (preparationTime vertex boundary entry) := by
  rw [initList_eq_cfg]
  have parsed :=
    parseOffsets_evalsInTime vertex boundary entry
  have built :=
    build_evalsInTime vertex boundary entry
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (parseTime vertex boundary)
      (buildTime vertex boundary entry)
      (cfg .outerToken none
        (productFirstFrame
            (productFirstFrame vertex ++ boundary) ++
          entry)
        [] [] [] [] [] [])
      (cfg .entryHead none entry [] []
        vertex.reverse boundary.reverse [] [])
      (some
        (Turing.haltList machine
          (additionInputEncoding.encode
            (prepareWords
              ((vertex, boundary), entry)))))
      parsed built
  simpa [inputEncoding, offsetEncoding,
    prodBitEncoding_encode, bitstringEncoding_encode,
    preparationTime, Nat.add_comm] using complete

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift
