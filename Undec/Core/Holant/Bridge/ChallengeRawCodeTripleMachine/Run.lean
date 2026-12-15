module

public import Undec.Core.Holant.Bridge.ChallengeRawCodeTripleMachine.Local
public import Undec.Core.Holant.Complexity.TM2.Composition
public import Mathlib.Tactic

/-! Exact linear-time run of the three-field statement-code assembler. -/

@[expose] public section

namespace Undec.Core.Holant.Bridge.RawCodeTripleMachine

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Turing

/-- Assemble three already serialized fields into the statement raw-code word. -/
def tripleWord (fields :
    List Alphabet × (List Alphabet × List Alphabet)) :
    List Alphabet :=
  [.bra] ++ fields.1 ++ [.comma] ++ fields.2.1 ++
    [.comma] ++ fields.2.2 ++ [.ket]

/-- Scan the first framed component and insert the first comma. -/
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

/-- Scan the second framed component and insert the second comma. -/
def second_evalsInTime
    (bits : List Bool) (state : State)
    (remaining scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .second state
        (productFirstFrame bits ++ remaining) scratch output)
      (some (cfg .third (some true) remaining
        ((encodeAlphabetSymbol .comma).reverse ++
          bits.reverse ++ scratch) output))
      (bits.length + 1) := by
  induction bits generalizing state scratch with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_second_delimiter state remaining scratch output))
  | cons bit bits ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .second state
              (false :: bit ::
                (productFirstFrame bits ++ remaining)) scratch output)
            (some (cfg .second (some bit)
              (productFirstFrame bits ++ remaining)
              (bit :: scratch) output)) 1 :=
        evalsToInTime_one machine.step
          (step_second_payload state bit
            (productFirstFrame bits ++ remaining) scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (bits.length + 1)
          (cfg .second state
            (false :: bit ::
              (productFirstFrame bits ++ remaining)) scratch output)
          (cfg .second (some bit)
            (productFirstFrame bits ++ remaining)
            (bit :: scratch) output)
          (some (cfg .third (some true) remaining
            ((encodeAlphabetSymbol .comma).reverse ++
              bits.reverse ++ bit :: scratch) output))
          firstStep (ih (some bit) (bit :: scratch))
      convert complete using 1 <;>
        simp [productFirstFrame, List.reverse_cons,
          List.append_assoc]

/-- Copy the unframed third component and close the outer code. -/
def third_evalsInTime
    (bits : List Bool) (state : State)
    (scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .third state bits scratch output)
      (some (cfg .emit none []
        ((encodeAlphabetSymbol .ket).reverse ++
          bits.reverse ++ scratch) output))
      (bits.length + 1) := by
  induction bits generalizing state scratch with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_third_nil state scratch output)
  | cons bit bits ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .third state (bit :: bits) scratch output)
            (some (cfg .third (some bit) bits
              (bit :: scratch) output)) 1 :=
        evalsToInTime_one machine.step
          (step_third_cons state bit bits scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (bits.length + 1)
          (cfg .third state (bit :: bits) scratch output)
          (cfg .third (some bit) bits (bit :: scratch) output)
          (some (cfg .emit none []
            ((encodeAlphabetSymbol .ket).reverse ++
              bits.reverse ++ bit :: scratch) output))
          firstStep (ih (some bit) (bit :: scratch))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Reverse the assembled code onto the output stack. -/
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

/-- Exact output and a linear bound for arbitrary three statement fields. -/
noncomputable def triple_evalsInTime
    (first second third : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        (productFirstFrame (encodeAlphabetWord first) ++
          productFirstFrame (encodeAlphabetWord second) ++
          encodeAlphabetWord third))
      (some (Turing.haltList machine
        (encodeAlphabetWord (tripleWord (first, (second, third))))))
      (4 * (productFirstFrame (encodeAlphabetWord first) ++
        productFirstFrame (encodeAlphabetWord second) ++
        encodeAlphabetWord third).length + 30) := by
  let firstBits := encodeAlphabetWord first
  let secondBits := encodeAlphabetWord second
  let thirdBits := encodeAlphabetWord third
  let braCode := encodeAlphabetSymbol .bra
  let commaCode := encodeAlphabetSymbol .comma
  let ketCode := encodeAlphabetSymbol .ket
  let input := productFirstFrame firstBits ++
    productFirstFrame secondBits ++ thirdBits
  let scratchFirst := commaCode.reverse ++ firstBits.reverse ++ braCode.reverse
  let scratchSecond := commaCode.reverse ++ secondBits.reverse ++ scratchFirst
  let scratchFinal := ketCode.reverse ++ thirdBits.reverse ++ scratchSecond
  let outputWord := encodeAlphabetWord (tripleWord (first, (second, third)))
  have outputShape :
      outputWord = braCode ++ firstBits ++ commaCode ++
        secondBits ++ commaCode ++ thirdBits ++ ketCode := by
    simp [outputWord, braCode, commaCode, ketCode,
      firstBits, secondBits, thirdBits, tripleWord,
      encodeAlphabetWord, List.flatMap_append, List.append_assoc]
  have scratchReverse : scratchFinal.reverse = outputWord := by
    simp [scratchFinal, scratchSecond, scratchFirst,
      outputShape, List.reverse_append, List.append_assoc]
  have initStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .initialise none input [] [])
        (some (cfg .first none input braCode.reverse [])) 1 :=
    evalsToInTime_one machine.step
      (step_initialise none input [] [])
  have firstRun :
      StateTransition.EvalsToInTime machine.step
        (cfg .first none input braCode.reverse [])
        (some (cfg .second (some true)
          (productFirstFrame secondBits ++ thirdBits)
          scratchFirst [])) (firstBits.length + 1) := by
    simpa only [input, scratchFirst, commaCode,
      firstBits, List.append_assoc] using
      (first_evalsInTime firstBits none
        (productFirstFrame secondBits ++ thirdBits) braCode.reverse [])
  have secondRun :
      StateTransition.EvalsToInTime machine.step
        (cfg .second (some true)
          (productFirstFrame secondBits ++ thirdBits)
          scratchFirst [])
        (some (cfg .third (some true) thirdBits scratchSecond []))
        (secondBits.length + 1) := by
    simpa only [scratchSecond, scratchFirst, commaCode,
      secondBits, List.append_assoc] using
      (second_evalsInTime secondBits (some true)
        thirdBits scratchFirst [])
  have thirdRun :
      StateTransition.EvalsToInTime machine.step
        (cfg .third (some true) thirdBits scratchSecond [])
        (some (cfg .emit none [] scratchFinal []))
        (thirdBits.length + 1) := by
    simpa only [scratchFinal, scratchSecond, ketCode,
      thirdBits, List.append_assoc] using
      (third_evalsInTime thirdBits (some true) scratchSecond [])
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
      (some (cfg .second (some true)
        (productFirstFrame secondBits ++ thirdBits) scratchFirst []))
      initStep firstRun
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step
      (firstBits.length + 1 + 1) (secondBits.length + 1)
      (cfg .initialise none input [] [])
      (cfg .second (some true)
        (productFirstFrame secondBits ++ thirdBits) scratchFirst [])
      (some (cfg .third (some true) thirdBits scratchSecond []))
      firstTwo secondRun
  have firstFour :=
    StateTransition.EvalsToInTime.trans machine.step
      ((secondBits.length + 1) + (firstBits.length + 1 + 1))
      (thirdBits.length + 1)
      (cfg .initialise none input [] [])
      (cfg .third (some true) thirdBits scratchSecond [])
      (some (cfg .emit none [] scratchFinal []))
      firstThree thirdRun
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step
      ((thirdBits.length + 1) +
        ((secondBits.length + 1) + (firstBits.length + 1 + 1)))
      (scratchFinal.length + 1)
      (cfg .initialise none input [] [])
      (cfg .emit none [] scratchFinal [])
      (some (Turing.haltList machine outputWord))
      firstFour emitRun
  have hbound :
      (scratchFinal.length + 1) +
        ((thirdBits.length + 1) +
          ((secondBits.length + 1) + (firstBits.length + 1 + 1))) ≤
      4 * input.length + 30 := by
    have hfirst := productFirstFrame_length firstBits
    have hsecond := productFirstFrame_length secondBits
    simp [input, scratchFinal, scratchSecond, scratchFirst,
      braCode, commaCode, ketCode] at *
    omega
  convert EvalsToInTime.mono complete hbound using 1;
    simp [initList_eq_cfg, input, firstBits, secondBits, thirdBits]

/-- A finite polynomial-time machine for the physical triple adapter. -/
noncomputable def tripleWitness :
    Turing.TM2ComputableInPolyTime
      (fun fields : List Alphabet × (List Alphabet × List Alphabet) =>
        productFirstFrame (encodeAlphabetWord fields.1) ++
          productFirstFrame (encodeAlphabetWord fields.2.1) ++
          encodeAlphabetWord fields.2.2)
      (fun fields : List Alphabet × (List Alphabet × List Alphabet) =>
        encodeAlphabetWord (tripleWord fields))
      (id : List Alphabet × (List Alphabet × List Alphabet) →
        List Alphabet × (List Alphabet × List Alphabet)) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 30 + Polynomial.C 4 * Polynomial.X
  outputsFun fields := by
    unfold Turing.TM2OutputsInTime
    simpa [Nat.add_comm] using
      triple_evalsInTime fields.1 fields.2.1 fields.2.2

end Undec.Core.Holant.Bridge.RawCodeTripleMachine
