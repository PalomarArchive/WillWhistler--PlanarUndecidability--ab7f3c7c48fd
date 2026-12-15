module

public import Undec.Core.Holant.Complexity.TM2.BinaryCompressOne.Finish
public import Undec.Core.Holant.Encoding.IndexRemoval

/-!
# Binary one-index compression: complete exact run

The representation-level operation is total on arbitrary little-endian
words.  It interprets both words as naturals and always emits the canonical
encoding of `compressOne`.  The exact run composes parsing, retaining
comparison, and the branch-specific terminal route.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryCompressOne

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison
open Undec.Core.Holant.Encoding.IndexRemoval

/-- Total raw-word one-index compression. -/
def compressOneWords
    (words : List Bool × List Bool) : List Bool :=
  natBitEncoding.encode
    (compressOne
      (littleEndianValue words.1)
      (littleEndianValue words.2))

/-- The terminal branch word is exactly canonical one-index compression. -/
theorem finishWord_eq_compressOneWords
    (removed index : List Bool) :
    finishWord
        (binaryBorrowOut false removed index)
        index =
      compressOneWords (removed, index) := by
  by_cases hlt :
      littleEndianValue removed <
        littleEndianValue index
  · have hborrow :
        binaryBorrowOut false removed index = true := by
      rw [binaryBorrowOut_false_eq_decide_lt]
      simp [hlt]
    rw [finishWord, hborrow]
    simp only [↓reduceIte]
    rw [binaryTruncatedDifferenceBits_eq_encode]
    simp [compressOneWords, compressOne,
      removedBelowOne, littleEndianValue, hlt]
  · have hborrow :
        binaryBorrowOut false removed index = false := by
      rw [binaryBorrowOut_false_eq_decide_lt]
      simp [hlt]
    rw [finishWord, hborrow]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [canonicalLittleEndian_eq_encode]
    simp [compressOneWords, compressOne,
      removedBelowOne, hlt]

/-- Exact complete running time on two arbitrary input words. -/
def compressionTime
    (removed index : List Bool) : ℕ :=
  3 * removed.length + 2 +
    buildTime removed index +
    finishTime
      (binaryBorrowOut false removed index)
      index

/-- Complete exact run under the public self-delimiting raw-word product
encoding. -/
def compressOneWords_evalsInTime
    (removed index : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        ((prodBitEncoding
            bitstringEncoding bitstringEncoding).encode
          (removed, index)))
      (some
        (Turing.haltList machine
          (bitstringEncoding.encode
            (compressOneWords (removed, index)))))
      (compressionTime removed index) := by
  rw [initList_eq_cfg]
  have preparation :=
    prepare_evalsInTime removed index [] [] []
  have comparison :=
    build_evalsInTime false
      removed index [] [] []
  let finalBorrow :=
    binaryBorrowOut false removed index
  have finish :=
    finish_evalsInTime finalBorrow index []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (3 * removed.length + 2)
      (buildTime removed index)
      (cfg .firstToken (columnState false)
        (productFirstFrame removed ++ index)
        [] [] [] [] [])
      (cfg .columnFirst (columnState false)
        index [] removed [] [] [])
      (some
        (cfg .columnFirst
          (columnState finalBorrow)
          [] [] [] [] index.reverse []))
      preparation
      (by simpa [finalBorrow] using comparison)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (3 * removed.length + 2 +
        buildTime removed index)
      (finishTime finalBorrow index)
      (cfg .firstToken (columnState false)
        (productFirstFrame removed ++ index)
        [] [] [] [] [])
      (cfg .columnFirst (columnState finalBorrow)
        [] [] [] [] index.reverse [])
      (some
        (Turing.haltList machine
          (finishWord finalBorrow index ++ [])))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      finish
  convert complete using 1 <;>
    simp [prodBitEncoding_encode,
      bitstringEncoding_encode,
      finishWord_eq_compressOneWords,
      compressionTime, finalBorrow,
      Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc]

end Undec.Core.Holant.Complexity.TM2BinaryCompressOne
