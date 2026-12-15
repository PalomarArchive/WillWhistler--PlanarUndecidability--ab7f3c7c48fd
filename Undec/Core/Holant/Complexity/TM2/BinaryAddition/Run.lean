module

public import Undec.Core.Holant.Complexity.TM2.BinaryAddition.Finish

/-!
# Complete exact binary-addition run

This module composes input preparation, the padded carry scan, and canonical
output finalisation.  The resulting theorem starts at mathlib's standard
initial configuration and ends at its standard halted-output
configuration, under Undec.Core.Holant's exact product encoding of two raw Boolean
words.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAddition

open Turing
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Semantic raw-word addition operation with a fixed incoming carry. -/
def sumWords
    (incomingCarry : Bool)
    (words : List Bool × List Bool) :
    List Bool :=
  binarySumWords incomingCarry words.1 words.2

/-- Exact complete running time of raw binary addition. -/
def additionTime
    (incomingCarry : Bool)
    (first second : List Bool) : ℕ :=
  3 * first.length + 2 +
    buildTime first second +
    finishTime
      (binaryCarryOut incomingCarry first second)
      (binarySumBits incomingCarry first second)

/-- Complete exact run under Undec.Core.Holant's self-delimiting raw-word product
encoding. -/
def sumWords_evalsInTime
    (incomingCarry : Bool)
    (first second : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingCarry).step
      (Turing.initList
        (machine incomingCarry)
        ((prodBitEncoding
            bitstringEncoding bitstringEncoding).encode
          (first, second)))
      (some
        (Turing.haltList
          (machine incomingCarry)
          (bitstringEncoding.encode
            (sumWords incomingCarry
              (first, second)))))
      (additionTime incomingCarry first second) := by
  rw [initList_eq_cfg]
  have preparation :=
    prepare_evalsInTime incomingCarry
      first second [] []
  have building :=
    build_evalsInTime incomingCarry
      incomingCarry first second [] []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine incomingCarry).step
      (3 * first.length + 2)
      (buildTime first second)
      (cfg incomingCarry .firstToken
        (columnState incomingCarry)
        (productFirstFrame first ++ second)
        [] [] [] [])
      (cfg incomingCarry .columnFirst
        (columnState incomingCarry)
        second [] first [] [])
      (some
        (cfg incomingCarry .columnFirst
          (columnState
            (binaryCarryOut incomingCarry
              first second))
          [] [] []
          ((binarySumBits incomingCarry
              first second).reverse ++ [])
          []))
      preparation building
  have finishing :=
    finish_evalsInTime incomingCarry
      (binaryCarryOut incomingCarry first second)
      (binarySumBits incomingCarry first second)
      []
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine incomingCarry).step
      (3 * first.length + 2 +
        buildTime first second)
      (finishTime
        (binaryCarryOut incomingCarry first second)
        (binarySumBits incomingCarry first second))
      (cfg incomingCarry .firstToken
        (columnState incomingCarry)
        (productFirstFrame first ++ second)
        [] [] [] [])
      (cfg incomingCarry .columnFirst
        (columnState
          (binaryCarryOut incomingCarry first second))
        [] [] []
        (binarySumBits incomingCarry
          first second).reverse
        [])
      (some
        (Turing.haltList
          (machine incomingCarry)
          (finishWord
              (binaryCarryOut incomingCarry first second)
              (binarySumBits incomingCarry first second) ++
            [])))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      finishing
  convert complete using 1 <;>
    simp [prodBitEncoding_encode,
      bitstringEncoding_encode,
      sumWords, binarySumWords, finishWord,
      additionTime, Nat.add_comm,
      Nat.add_assoc]
  all_goals rfl

end Undec.Core.Holant.Complexity.TM2BinaryAddition
