module

public import Undec.Core.Holant.Bridge.ChallengeFramedEncoding
public import Undec.Core.Holant.Complexity.TM2.Run

/-!
# Linear word transcoder from the statement alphabet to Boolean bits

This explicit three-stack TM2 converts a raw `Γ'` word to the concatenation
of its fixed three-bit symbol codes. It first reverses the input symbols onto
a scratch stack, then writes each three-bit code onto the output stack. The
exact run below is uniform in the word length.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.AlphabetMachine

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Turing

inductive Stack
  | input
  | scratch
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by
    cases stack <;> simp

abbrev stackAlphabet : Stack → Type
  | .input => Alphabet
  | .scratch => Alphabet
  | .output => Bool

inductive Label
  | scan
  | emit
  | second
  | first
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .emit, .second, .first}
  complete label := by
    cases label <;> simp

abbrev State := Option Alphabet

def firstBit : Alphabet → Bool
  | .bit true => true
  | .blank => true
  | _ => false

def secondBit : Alphabet → Bool
  | .comma => true
  | .bit false => true
  | _ => false

def thirdBit : Alphabet → Bool
  | .ket => true
  | .bit false => true
  | .blank => true
  | _ => false

@[simp] theorem symbolCode_eq_bits (symbol : Alphabet) :
    encodeAlphabetSymbol symbol =
      [firstBit symbol, secondBit symbol, thirdBit symbol] := by
  cases symbol with
  | bra => rfl
  | ket => rfl
  | comma => rfl
  | bit bit => cases bit <;> rfl
  | blank => rfl

/-- Two passes preserve the order of symbols and of bits within each code. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet
  Γk₀Fin := inferInstanceAs (Fintype Alphabet)
  Λ := Label
  main := .scan
  σ := State
  initialState := none
  m
    | .scan =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .scratch (fun state => state.getD .blank)
              (.goto fun _ => .scan))
            (.goto fun _ => .emit))
    | .emit =>
        .pop .scratch (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => thirdBit (state.getD .blank))
              (.goto fun _ => .second))
            .halt)
    | .second =>
        .push .output
          (fun state => secondBit (state.getD .blank))
          (.goto fun _ => .first)
    | .first =>
        .push .output
          (fun state => firstBit (state.getD .blank))
          (.goto fun _ => .emit)

def wordStacks (input scratch : List Alphabet)
    (output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .scratch => scratch
  | .output => output

@[simp] theorem wordStacks_input
    (input scratch : List Alphabet) (output : List Bool) :
    wordStacks input scratch output .input = input := rfl

@[simp] theorem wordStacks_scratch
    (input scratch : List Alphabet) (output : List Bool) :
    wordStacks input scratch output .scratch = scratch := rfl

@[simp] theorem wordStacks_output
    (input scratch : List Alphabet) (output : List Bool) :
    wordStacks input scratch output .output = output := rfl

def cfg (label : Label) (state : State)
    (input scratch : List Alphabet)
    (output : List Bool) : machine.Cfg :=
  ⟨label, state, wordStacks input scratch output⟩

@[simp] theorem wordStacks_update_input
    (input replacement scratch : List Alphabet)
    (output : List Bool) :
    Function.update (wordStacks input scratch output)
      .input replacement =
        wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_scratch
    (input scratch replacement : List Alphabet)
    (output : List Bool) :
    Function.update (wordStacks input scratch output)
      .scratch replacement =
        wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_output
    (input scratch : List Alphabet)
    (output replacement : List Bool) :
    Function.update (wordStacks input scratch output)
      .output replacement =
        wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

theorem initList_eq_cfg (word : List Alphabet) :
    Turing.initList machine word =
      cfg .scan none word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_scan_cons (state : State)
    (symbol : Alphabet) (remaining scratch : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .scan state (symbol :: remaining) scratch output) =
    some (cfg .scan (some symbol) remaining
      (symbol :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_scan_nil (state : State)
    (scratch : List Alphabet) (output : List Bool) :
    machine.step (cfg .scan state [] scratch output) =
      some (cfg .emit none [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emit_cons (state : State)
    (symbol : Alphabet) (remaining : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .emit state [] (symbol :: remaining) output) =
    some (cfg .second (some symbol) [] remaining
      (thirdBit symbol :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_second (symbol : Alphabet)
    (remaining : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .second (some symbol) [] remaining output) =
    some (cfg .first (some symbol) [] remaining
      (secondBit symbol :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_first (symbol : Alphabet)
    (remaining : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .first (some symbol) [] remaining output) =
    some (cfg .emit (some symbol) [] remaining
      (firstBit symbol :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emit_nil (state : State) (output : List Bool) :
    machine.step (cfg .emit state [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Scan all input symbols onto scratch in reverse order. -/
def scan_evalsInTime (state : State)
    (input scratch : List Alphabet) (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state input scratch output)
      (some (cfg .emit none []
        (input.reverse ++ scratch) output))
      (input.length + 1) := by
  induction input generalizing state scratch with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_scan_nil state scratch output))
  | cons symbol remaining ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .scan state (symbol :: remaining)
              scratch output)
            (some (cfg .scan (some symbol)
              remaining (symbol :: scratch) output))
            1 :=
        evalsToInTime_one machine.step
          (step_scan_cons state symbol remaining scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (cfg .scan state (symbol :: remaining)
            scratch output)
          (cfg .scan (some symbol)
            remaining (symbol :: scratch) output)
          (some (cfg .emit none []
            (remaining.reverse ++ symbol :: scratch)
            output))
          firstStep (ih (some symbol) (symbol :: scratch))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Emit all scratch symbols as three-bit codes, in original word order. -/
def emit_evalsInTime (state : State)
    (scratch : List Alphabet) (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emit state [] scratch output)
      (some (Turing.haltList machine
        (encodeAlphabetWord scratch.reverse ++ output)))
      (3 * scratch.length + 1) := by
  induction scratch generalizing state output with
  | nil =>
      simpa [encodeAlphabetWord] using
        (evalsToInTime_one machine.step
          (step_emit_nil state output))
  | cons symbol remaining ih =>
      let nextOutput :=
        firstBit symbol :: secondBit symbol ::
          thirdBit symbol :: output
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .emit state [] (symbol :: remaining) output)
            (some (cfg .second (some symbol) [] remaining
              (thirdBit symbol :: output))) 1 :=
        evalsToInTime_one machine.step
          (step_emit_cons state symbol remaining output)
      have secondStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .second (some symbol) [] remaining
              (thirdBit symbol :: output))
            (some (cfg .first (some symbol) [] remaining
              (secondBit symbol :: thirdBit symbol :: output))) 1 :=
        evalsToInTime_one machine.step
          (step_second symbol remaining
            (thirdBit symbol :: output))
      have thirdStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .first (some symbol) [] remaining
              (secondBit symbol :: thirdBit symbol :: output))
            (some (cfg .emit (some symbol) [] remaining nextOutput)) 1 :=
        evalsToInTime_one machine.step
          (step_first symbol remaining
            (secondBit symbol :: thirdBit symbol :: output))
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .emit state [] (symbol :: remaining) output)
          (cfg .second (some symbol) [] remaining
            (thirdBit symbol :: output))
          (some (cfg .first (some symbol) [] remaining
            (secondBit symbol :: thirdBit symbol :: output)))
          firstStep secondStep
      have firstThree :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 1
          (cfg .emit state [] (symbol :: remaining) output)
          (cfg .first (some symbol) [] remaining
            (secondBit symbol :: thirdBit symbol :: output))
          (some (cfg .emit (some symbol) [] remaining nextOutput))
          (by simpa using firstTwo) thirdStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 3 (3 * remaining.length + 1)
          (cfg .emit state [] (symbol :: remaining) output)
          (cfg .emit (some symbol) [] remaining nextOutput)
          (some (Turing.haltList machine
            (encodeAlphabetWord remaining.reverse ++ nextOutput)))
          (by simpa using firstThree)
          (ih (some symbol) nextOutput)
      convert complete using 1 <;>
        simp [nextOutput, encodeAlphabetWord,
          List.reverse_cons, List.flatMap_append,
          symbolCode_eq_bits, List.append_assoc] <;> omega

/-- The complete machine converts a word in exactly `4n + 2` steps. -/
def encodeWord_evalsInTime (word : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine word)
      (some (Turing.haltList machine
        (encodeAlphabetWord word)))
      (4 * word.length + 2) := by
  have scan := scan_evalsInTime none word [] []
  have emit := emit_evalsInTime none word.reverse []
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step (word.length + 1)
      (3 * word.reverse.length + 1)
      (cfg .scan none word [] [])
      (cfg .emit none [] word.reverse [])
      (some (Turing.haltList machine
        (encodeAlphabetWord word.reverse.reverse ++ [])))
      (by simpa using scan)
      emit
  convert complete using 1 <;>
    simp [initList_eq_cfg, List.length_reverse,
      List.reverse_reverse];
    omega

/-- The raw alphabet-word transcoder has a concrete linear-time TM2. -/
noncomputable def encodeWordPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (id : List Alphabet → List Alphabet)
      (id : List Bool → List Bool)
      encodeAlphabetWord where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 + Polynomial.C 4 * Polynomial.X
  outputsFun word := by
    unfold Turing.TM2OutputsInTime
    convert encodeWord_evalsInTime word using 1 <;>
      simp; omega

/-- Reuse the same physical machine to change the output alphabet of any
semantic type with an injective statement-word encoding. -/
noncomputable def bitizeOutputWitness {α : Type}
    (encode : α → List Alphabet)
    (hinj : Function.Injective encode) :
    Turing.TM2ComputableInPolyTime
      encode
      (bitizedEncoding encode hinj).encode
      (id : α → α) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := encodeWordPolytimeWitness.time
  outputsFun value := by
    simpa [bitizedEncoding_encode, encodeWordPolytimeWitness] using
      encodeWordPolytimeWitness.outputsFun (encode value)

end Undec.Core.Holant.Bridge.AlphabetMachine
