module

public import Undec.Core.Holant.Complexity.TM2.FramedListFirstIndex.Local

/-!
# Exact target parse for framed-list first index

The first product component is scanned once into literal reverse storage.
The complete self-delimiting list remains untouched.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListFirstIndex

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Parse one product first-component frame into reverse target storage. -/
def scanTarget_evalsInTime
    (state : State)
    (bits remaining targetReverse targetRestore elementReverse carry output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .targetToken state
        (productFirstFrame bits ++ remaining)
        targetReverse targetRestore elementReverse carry output)
      (some
        (cfg .listToken initialState remaining
          (bits.reverse ++ targetReverse)
          targetRestore elementReverse carry output))
      (2 * bits.length + 1) := by
  induction bits generalizing state targetReverse with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_targetToken_delimiter state remaining
            targetReverse targetRestore elementReverse carry output))
  | cons bit bits induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .targetToken state
              (productFirstFrame (bit :: bits) ++ remaining)
              targetReverse targetRestore elementReverse carry output)
            (some
              (cfg .targetPayload
                (storeElement state (some false))
                (bit :: productFirstFrame bits ++ remaining)
                targetReverse targetRestore elementReverse carry output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [productFirstFrame,
              List.append_assoc] using
                (step_targetToken_payload state bit
                  (productFirstFrame bits ++ remaining)
                  targetReverse targetRestore elementReverse carry output))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .targetPayload
              (storeElement state (some false))
              (bit :: productFirstFrame bits ++ remaining)
              targetReverse targetRestore elementReverse carry output)
            (some
              (cfg .targetToken
                (storeElement
                  (storeElement state (some false))
                  (some bit))
                (productFirstFrame bits ++ remaining)
                (bit :: targetReverse) targetRestore
                elementReverse carry output))
            1 :=
        evalsToInTime_one machine.step
          (step_targetPayload
            (storeElement state (some false))
            bit (productFirstFrame bits ++ remaining)
            targetReverse targetRestore elementReverse carry output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .targetToken state
            (productFirstFrame (bit :: bits) ++ remaining)
            targetReverse targetRestore elementReverse carry output)
          (cfg .targetPayload
            (storeElement state (some false))
            (bit :: productFirstFrame bits ++ remaining)
            targetReverse targetRestore elementReverse carry output)
          (some
            (cfg .targetToken
              (storeElement
                (storeElement state (some false))
                (some bit))
              (productFirstFrame bits ++ remaining)
              (bit :: targetReverse) targetRestore
              elementReverse carry output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * bits.length + 1)
          (cfg .targetToken state
            (productFirstFrame (bit :: bits) ++ remaining)
            targetReverse targetRestore elementReverse carry output)
          (cfg .targetToken
            (storeElement
              (storeElement state (some false))
              (some bit))
            (productFirstFrame bits ++ remaining)
            (bit :: targetReverse) targetRestore
            elementReverse carry output)
          (some
            (cfg .listToken initialState remaining
              (bits.reverse ++ bit :: targetReverse)
              targetRestore elementReverse carry output))
          (by simpa using firstTwo)
          (induction
            (storeElement
              (storeElement state (some false))
              (some bit))
            (bit :: targetReverse))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc] <;> omega

/-- Exact public input parse from standard initial configuration to the
first physical list token. -/
def parseInput_evalsInTime
    (target : List Bool)
    (values : List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (inputEncoding.encode (target, values)))
      (some
        (cfg .listToken initialState
          ((listBitEncoding bitstringEncoding).encode values)
          target.reverse [] [] [] []))
      (2 * target.length + 1) := by
  rw [initList_eq_cfg]
  simpa [inputEncoding, prodBitEncoding_encode] using
    (scanTarget_evalsInTime initialState target
      ((listBitEncoding bitstringEncoding).encode values)
      [] [] [] [] [])

end Undec.Core.Holant.Complexity.TM2FramedListFirstIndex
