module

public import Undec.Core.Holant.Bridge.ChallengeRecoveryPairMachine.Local
public import Undec.Core.Holant.Complexity.TM2.Composition
public import Mathlib.Tactic

/-! Exact linear-time runs of the recovery-pair representation adapter. -/

@[expose] public section

namespace Undec.Core.Holant.Bridge.RecoveryPairMachine

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Turing

/-- Scan the doubled first component and insert the statement comma. -/
def first_evalsInTime
    (bits : List Bool) (state : State)
    (remaining scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .first state
        (productFirstFrame bits ++ remaining) scratch output)
      (some (cfg .second (some true) remaining
        ((encodeAlphabetSymbol .comma).reverse ++
          bits.reverse ++ scratch) output))
      (bits.length + 1) := by
  induction bits generalizing state scratch with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_first_delimiter state remaining scratch output))
  | cons bit bits ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .first state
              (false :: bit ::
                (productFirstFrame bits ++ remaining)) scratch output)
            (some (cfg .first (some bit)
              (productFirstFrame bits ++ remaining)
              (bit :: scratch) output)) 1 :=
        evalsToInTime_one machine.step
          (step_first_payload state bit
            (productFirstFrame bits ++ remaining) scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (bits.length + 1)
          (cfg .first state
            (false :: bit ::
              (productFirstFrame bits ++ remaining)) scratch output)
          (cfg .first (some bit)
            (productFirstFrame bits ++ remaining)
            (bit :: scratch) output)
          (some (cfg .second (some true) remaining
            ((encodeAlphabetSymbol .comma).reverse ++
              bits.reverse ++ bit :: scratch) output))
          firstStep (ih (some bit) (bit :: scratch))
      convert complete using 1 <;>
        simp [productFirstFrame, List.reverse_cons,
          List.append_assoc]

/-- Copy the raw second component, then add the statement closing bracket. -/
def second_evalsInTime
    (bits : List Bool) (state : State)
    (scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .second state bits scratch output)
      (some (cfg .emit none []
        ((encodeAlphabetSymbol .ket).reverse ++
          bits.reverse ++ scratch) output))
      (bits.length + 1) := by
  induction bits generalizing state scratch with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_second_nil state scratch output)
  | cons bit bits ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .second state (bit :: bits) scratch output)
            (some (cfg .second (some bit) bits
              (bit :: scratch) output)) 1 :=
        evalsToInTime_one machine.step
          (step_second_cons state bit bits scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (bits.length + 1)
          (cfg .second state (bit :: bits) scratch output)
          (cfg .second (some bit) bits (bit :: scratch) output)
          (some (cfg .emit none []
            ((encodeAlphabetSymbol .ket).reverse ++
              bits.reverse ++ bit :: scratch) output))
          firstStep (ih (some bit) (bit :: scratch))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Reverse the fully assembled bitized statement pair onto output. -/
def emit_evalsInTime
    (state : State) (scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emit state [] scratch output)
      (some (Turing.haltList machine
        (scratch.reverse ++ output)))
      (scratch.length + 1) := by
  induction scratch generalizing state output with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_emit_nil state output)
  | cons bit scratch ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .emit state [] (bit :: scratch) output)
            (some (cfg .emit (some bit) [] scratch
              (bit :: output))) 1 :=
        evalsToInTime_one machine.step
          (step_emit_cons state bit scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (scratch.length + 1)
          (cfg .emit state [] (bit :: scratch) output)
          (cfg .emit (some bit) [] scratch (bit :: output))
          (some (Turing.haltList machine
            (scratch.reverse ++ bit :: output)))
          firstStep (ih (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Complete run for arbitrary statement words, including empty components. -/
noncomputable def pair_evalsInTime
    (first second : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        (productFirstFrame (encodeAlphabetWord first) ++
          encodeAlphabetWord second))
      (some (Turing.haltList machine
        (encodeAlphabetWord (encodePair id id (first, second)))))
      (4 * (productFirstFrame (encodeAlphabetWord first) ++
        encodeAlphabetWord second).length + 20) := by
  let firstBits := encodeAlphabetWord first
  let secondBits := encodeAlphabetWord second
  let braCode := encodeAlphabetSymbol .bra
  let commaCode := encodeAlphabetSymbol .comma
  let ketCode := encodeAlphabetSymbol .ket
  let input := productFirstFrame firstBits ++ secondBits
  let scratchFirst := commaCode.reverse ++ firstBits.reverse ++ braCode.reverse
  let scratchFinal := ketCode.reverse ++ secondBits.reverse ++ scratchFirst
  let outputWord := encodeAlphabetWord (encodePair id id (first, second))
  have outputShape :
      outputWord = braCode ++ firstBits ++ commaCode ++
        secondBits ++ ketCode := by
    simp [outputWord, braCode, firstBits, commaCode,
      secondBits, ketCode, encodePair, encodeAlphabetWord,
      List.flatMap_append, List.append_assoc]
  have scratchReverse : scratchFinal.reverse = outputWord := by
    simp [scratchFinal, scratchFirst, outputShape,
      List.reverse_append, List.append_assoc]
  have initStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .initialise none input [] [])
        (some (cfg .first none input braCode.reverse [])) 1 :=
    evalsToInTime_one machine.step
      (step_initialise none input [] [])
  have firstRun :
      StateTransition.EvalsToInTime machine.step
        (cfg .first none input braCode.reverse [])
        (some (cfg .second (some true) secondBits scratchFirst []))
        (firstBits.length + 1) := by
    simpa only [input, scratchFirst, commaCode,
      firstBits, List.append_assoc] using
      (first_evalsInTime firstBits none secondBits braCode.reverse [])
  have secondRun :
      StateTransition.EvalsToInTime machine.step
        (cfg .second (some true) secondBits scratchFirst [])
        (some (cfg .emit none [] scratchFinal []))
        (secondBits.length + 1) := by
    simpa only [scratchFinal, scratchFirst, ketCode,
      secondBits, List.append_assoc] using
      (second_evalsInTime secondBits (some true) scratchFirst [])
  have emitRun :
      StateTransition.EvalsToInTime machine.step
        (cfg .emit none [] scratchFinal [])
        (some (Turing.haltList machine outputWord))
        (scratchFinal.length + 1) := by
    simpa only [scratchReverse, List.append_nil] using
      (emit_evalsInTime none scratchFinal [])
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step
      1 (firstBits.length + 1)
      (cfg .initialise none input [] [])
      (cfg .first none input braCode.reverse [])
      (some (cfg .second (some true) secondBits scratchFirst []))
      initStep firstRun
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step
      (firstBits.length + 1 + 1) (secondBits.length + 1)
      (cfg .initialise none input [] [])
      (cfg .second (some true) secondBits scratchFirst [])
      (some (cfg .emit none [] scratchFinal []))
      firstTwo secondRun
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step
      ((secondBits.length + 1) + (firstBits.length + 1 + 1))
      (scratchFinal.length + 1)
      (cfg .initialise none input [] [])
      (cfg .emit none [] scratchFinal [])
      (some (Turing.haltList machine outputWord))
      firstThree emitRun
  have hbound :
      (scratchFinal.length + 1) +
        ((secondBits.length + 1) + (firstBits.length + 1 + 1)) ≤
      4 * input.length + 20 := by
    have hfirst := productFirstFrame_length firstBits
    simp [input, scratchFinal, scratchFirst, braCode,
      commaCode, ketCode] at *
    omega
  convert EvalsToInTime.mono complete hbound using 1;
    simp [initList_eq_cfg, input, firstBits, secondBits]

/-- The generic physical representation change is polynomial-time. -/
noncomputable def pairWitness :
    Turing.TM2ComputableInPolyTime
      (fun pair : List Alphabet × List Alphabet =>
        productFirstFrame (encodeAlphabetWord pair.1) ++
          encodeAlphabetWord pair.2)
      (fun pair : List Alphabet × List Alphabet =>
        encodeAlphabetWord (encodePair id id pair))
      (id : List Alphabet × List Alphabet →
        List Alphabet × List Alphabet) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 20 + Polynomial.C 4 * Polynomial.X
  outputsFun pair := by
    unfold Turing.TM2OutputsInTime
    simpa [Nat.add_comm] using pair_evalsInTime pair.1 pair.2

end Undec.Core.Holant.Bridge.RecoveryPairMachine
