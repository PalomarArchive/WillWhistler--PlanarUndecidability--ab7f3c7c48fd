module

public import Undec.Core.Holant.Complexity.TM2.ProductMapSecond.Emit

/-!
# Complete retained-context product run

The parsing, client, collection, and literal product-emission phases are
joined here.  The resulting exact cost keeps client time and client-output
length visible.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductMapSecond

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {Context Input Output : Type}
variable {contextEncoding : BitEncoding Context}
variable {inputEncoding : BitEncoding Input}
variable {outputEncoding : BitEncoding Output}
variable {function : Input → Output}

variable (witness :
  ClientWitness inputEncoding outputEncoding function)

/-- Exact canonical host cost. -/
def runTime
    (context : Context)
    (input : Input) : ℕ :=
  3 * contextEncoding.size context +
    2 * inputEncoding.size input +
    clientTime witness input +
    2 * outputEncoding.size (function input) + 7

/-- Complete initial-to-halt retained-context run. -/
def mapSecond_evalsInTime
    (context : Context)
    (input : Input) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (Turing.initList
        (machine witness)
        ((TM2ProductMapSecond.inputEncoding
          contextEncoding inputEncoding).encode
            (context, input)))
      (some
        (Turing.haltList
          (machine witness)
          ((TM2ProductMapSecond.outputEncoding
            contextEncoding outputEncoding).encode
              (mapSecond function (context, input)))))
      (runTime
        (contextEncoding := contextEncoding)
        witness context input) := by
  let contextWord :=
    contextEncoding.encode context
  let inputWord :=
    inputEncoding.encode input
  let resultWord :=
    outputEncoding.encode (function input)
  have prepare :=
    prepare_evalsInTime witness
      contextEncoding context input
  have invoke :=
    invoke_evalsInTime witness input
      contextWord.reverse [] []
  have collect :=
    collect_evalsInTime witness none
      resultWord contextWord.reverse [] []
  have emit :=
    emitProduct_evalsInTime witness
      contextWord resultWord
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (prepareTime contextWord inputWord)
      (clientTime witness input)
      (Turing.initList
        (machine witness)
        ((TM2ProductMapSecond.inputEncoding
          contextEncoding inputEncoding).encode
            (context, input)))
      (cfg witness (.inr (inner witness).main) none
        [] contextWord.reverse [] [] []
        (inner witness).initialState
        (initInnerStacks witness inputWord))
      (some
        (cfg witness (.inl .collect) none
          [] contextWord.reverse [] [] []
          (inner witness).initialState
          (haltInnerStacks witness resultWord)))
      (by simpa [contextWord, inputWord] using prepare)
      (by simpa [contextWord, resultWord] using invoke)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (clientTime witness input +
        prepareTime contextWord inputWord)
      (resultWord.length + 1)
      (Turing.initList
        (machine witness)
        ((TM2ProductMapSecond.inputEncoding
          contextEncoding inputEncoding).encode
            (context, input)))
      (cfg witness (.inl .collect) none
        [] contextWord.reverse [] [] []
        (inner witness).initialState
        (haltInnerStacks witness resultWord))
      (some
        (cfg witness (.inl .emitResult) none
          [] contextWord.reverse []
          resultWord.reverse []
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by simpa using firstTwo)
      (by simpa using collect)
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (resultWord.length + 1 +
        (clientTime witness input +
          prepareTime contextWord inputWord))
      (emitTime contextWord resultWord)
      (Turing.initList
        (machine witness)
        ((TM2ProductMapSecond.inputEncoding
          contextEncoding inputEncoding).encode
            (context, input)))
      (cfg witness (.inl .emitResult) none
        [] contextWord.reverse []
        resultWord.reverse []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList
          (machine witness)
          (productFirstFrame contextWord ++ resultWord)))
      (by simpa using firstThree)
      emit
  convert complete using 1
  · simp [TM2ProductMapSecond.outputEncoding,
      prodBitEncoding_encode, mapSecond,
      contextWord, resultWord]
  · simp [runTime, prepareTime, emitTime,
      clientTime, contextWord, inputWord,
      resultWord, BitEncoding.size]
    omega

end

end Undec.Core.Holant.Complexity.TM2ProductMapSecond
