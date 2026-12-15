module

public import Undec.Core.Holant.Bridge.ChallengeRawCodeScannerMachine
public import Undec.Core.Holant.Complexity.TM2.Composition
public import Mathlib.Tactic

/-! Exact run and polynomial-time bound of the raw-code scanner machine. -/

@[expose] public section

namespace Undec.Core.Holant.Bridge.RawCodeScannerMachine

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge.RawCodeScanner
open Undec.Core.Holant.Complexity.TM2Run
open Turing

/-- The first pass stores source-order phase annotations backward on the
scratch stack. -/
def scan_evalsInTime (phase : Phase)
    (word : List Alphabet) (scratch : List Token)
    (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan (phase, none, 0) word scratch output)
      (some (cfg .read
        ((annotate phase word).1, none, 0) []
        ((annotate phase word).2.reverse ++ scratch) output))
      (word.length + 1) := by
  induction word generalizing phase scratch with
  | nil =>
      simpa [annotate] using
        (evalsToInTime_one machine.step
          (step_scan_nil phase scratch output))
  | cons symbol rest ih =>
      let token : Token := (phase, symbol)
      let next := nextPhase token
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .scan (phase, none, 0)
              (symbol :: rest) scratch output)
            (some (cfg .scan (next, none, 0)
              rest (token :: scratch) output)) 1 :=
        evalsToInTime_one machine.step
          (step_scan_cons phase symbol rest scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (rest.length + 1)
          (cfg .scan (phase, none, 0)
            (symbol :: rest) scratch output)
          (cfg .scan (next, none, 0)
            rest (token :: scratch) output)
          (some (cfg .read
            ((annotate next rest).1, none, 0) []
            ((annotate next rest).2.reverse ++ token :: scratch)
            output))
          firstStep (ih next (token :: scratch))
      convert complete using 1
      simp [annotate, token, next, List.reverse_cons, List.append_assoc]

/-- Starting at index `n`, the emission loop pushes the first `n` bits
of a chunk onto output in their original order. -/
def emit_count_evalsInTime (phase : Phase)
    (token : Token) (n : ℕ)
    (hn : n ≤ 16)
    (hchunk : n ≤ (chunk token).length)
    (scratch : List Token) (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emit (phase, some token, ⟨n, by omega⟩)
        [] scratch output)
      (some (cfg .read (phase, some token, 0)
        [] scratch ((chunk token).take n ++ output)))
      (n + 1) := by
  induction n generalizing output with
  | zero =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emit_zero phase token scratch output))
  | succ n ih =>
      have hpos :
          0 < (⟨n + 1, by omega⟩ : Fin 17).val := by
        simp
      have hprevious :
          previous (⟨n + 1, by omega⟩ : Fin 17) =
            (⟨n, by omega⟩ : Fin 17) := by
        apply Fin.ext
        simp [previous]
      let bit := (chunk token).getD n false
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .emit (phase, some token,
              ⟨n + 1, by omega⟩) [] scratch output)
            (some (cfg .emit (phase, some token,
              ⟨n, by omega⟩) [] scratch (bit :: output))) 1 := by
        simpa [bit, hprevious] using
          (evalsToInTime_one machine.step
            (step_emit_pos phase token
              ⟨n + 1, by omega⟩ hpos scratch output))
      have htail := ih (by omega) (by omega)
        (bit :: output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (n + 1)
          (cfg .emit (phase, some token,
            ⟨n + 1, by omega⟩) [] scratch output)
          (cfg .emit (phase, some token,
            ⟨n, by omega⟩) [] scratch (bit :: output))
          (some (cfg .read (phase, some token, 0)
            [] scratch
              ((chunk token).take n ++ bit :: output)))
          firstStep htail
      convert complete using 1
      have take_succ : (chunk token).take (n + 1) = (chunk token).take n ++ [bit] := by
        have hindex : n < (chunk token).length := by omega
        dsimp only [bit]
        rw [List.getD_eq_getElem (l := chunk token) (d := false) hindex]
        exact (List.take_concat_get' (chunk token) n hindex).symm
      simp [take_succ, List.append_assoc]

/-- Emit all bits of one annotated source symbol. -/
def emit_chunk_evalsInTime (phase : Phase)
    (token : Token) (scratch : List Token)
    (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emit (phase, some token, chunkCount token)
        [] scratch output)
      (some (cfg .read (phase, some token, 0)
        [] scratch (chunk token ++ output)))
      ((chunk token).length + 1) := by
  have h := emit_count_evalsInTime phase token
    (chunk token).length
    (by
      have := transition_output_length_le_sixteen
        token.1 token.2
      simpa [chunk] using this)
    (Nat.le_refl _) scratch output
  simpa [chunkCount] using h

/-- Exact time of the second pass, including its final empty-stack read. -/
def emissionTime : List Token → ℕ
  | [] => 1
  | token :: remaining =>
      (chunk token).length + 2 + emissionTime remaining

theorem emissionTime_le (scratch : List Token) :
    emissionTime scratch ≤ 18 * scratch.length + 1 := by
  induction scratch with
  | nil => simp [emissionTime]
  | cons token rest ih =>
      have hchunk : (chunk token).length ≤ 16 :=
        transition_output_length_le_sixteen token.1 token.2
      simp only [emissionTime, List.length_cons]
      omega

/-- Reading the reversed annotations prepends their chunks in source
order to the output stack. -/
def read_evalsInTime (state : State)
    (scratch : List Token) (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .read state [] scratch output)
      (some (Turing.haltList machine
        (scratch.reverse.flatMap chunk ++ output)))
      (emissionTime scratch) := by
  induction scratch generalizing state output with
  | nil =>
      simpa [emissionTime] using
        (evalsToInTime_one machine.step
          (step_read_nil state output))
  | cons token rest ih =>
      let payload := chunk token
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .read state [] (token :: rest) output)
            (some (cfg .emit
              (state.1, some token, chunkCount token)
              [] rest output)) 1 :=
        evalsToInTime_one machine.step
          (step_read_cons state token rest output)
      have chunkRun :=
        emit_chunk_evalsInTime state.1 token rest output
      have firstTwo :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (payload.length + 1)
          (cfg .read state [] (token :: rest) output)
          (cfg .emit
            (state.1, some token, chunkCount token)
            [] rest output)
          (some (cfg .read
            (state.1, some token, 0)
            [] rest (payload ++ output)))
          firstStep chunkRun
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          (payload.length + 1 + 1)
          (emissionTime rest)
          (cfg .read state [] (token :: rest) output)
          (cfg .read (state.1, some token, 0)
            [] rest (payload ++ output))
          (some (Turing.haltList machine
            (rest.reverse.flatMap chunk ++
              (payload ++ output))))
          firstTwo
          (ih (state.1, some token, 0)
            (payload ++ output))
      convert complete using 1 <;>
        simp [emissionTime, payload,
          List.reverse_cons, List.flatMap_append,
          List.append_assoc]
      omega

@[simp] theorem annotate_length (phase : Phase)
    (word : List Alphabet) :
    (annotate phase word).2.length = word.length := by
  induction word generalizing phase with
  | nil => rfl
  | cons symbol rest ih =>
      simp [annotate, ih]

/-- The standard machine realizes the word-level scanner for every source
word and starting phase, within nineteen steps per source symbol. -/
def word_evalsInTime (phase : Phase)
    (word : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan (phase, none, 0) word [] [])
      (some (Turing.haltList machine (scan phase word).2))
      (19 * word.length + 2) := by
  let annotations := (annotate phase word).2
  let finalPhase := (annotate phase word).1
  have firstRun := scan_evalsInTime phase word [] []
  have secondRun :=
    read_evalsInTime (finalPhase, none, 0)
      annotations.reverse []
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step
      (word.length + 1)
      (emissionTime annotations.reverse)
      (cfg .scan (phase, none, 0) word [] [])
      (cfg .read (finalPhase, none, 0)
        [] annotations.reverse [])
      (some (Turing.haltList machine
        ((annotations.reverse).reverse.flatMap chunk ++ [])))
      (by simpa [annotations, finalPhase] using firstRun)
      secondRun
  have houtput :
      annotations.flatMap chunk =
        (scan phase word).2 := by
    have h := (annotate_eq_scan phase word).2
    simpa [annotations] using h
  have htime :
      emissionTime annotations.reverse +
        (word.length + 1) ≤
          19 * word.length + 2 := by
    have hem := emissionTime_le annotations.reverse
    simp only [List.length_reverse] at hem
    have hlen : annotations.length = word.length := by
      simpa only [annotations] using annotate_length phase word
    omega
  rw [← houtput]
  simpa [annotations] using
    (EvalsToInTime.mono complete htime)

/-- Exact raw-code output under the statement's finite-alphabet input. -/
def encodeRawCode_evalsInTime (code : RawCode) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine (encodeRawCode code))
      (some (Turing.haltList machine
        (rawCodeBitEncoding.encode code)))
      (19 * (encodeRawCode code).length + 2) := by
  simpa [initList_eq_cfg, initialState,
    RawCodeScanner.scan_encodeRawCode] using
    word_evalsInTime .outerStart (encodeRawCode code)

/-- Uniform standard polynomial-time witness from the statement alphabet
to the reusable Boolean raw-code encoding. -/
noncomputable def rawCodeWitness :
    Turing.TM2ComputableInPolyTime
      encodeRawCode rawCodeBitEncoding.encode
      (id : RawCode → RawCode) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 + Polynomial.C 19 * Polynomial.X
  outputsFun code := by
    unfold Turing.TM2OutputsInTime
    simpa [Nat.add_comm] using encodeRawCode_evalsInTime code

end Undec.Core.Holant.Bridge.RawCodeScannerMachine
