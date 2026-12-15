module

public import Undec.Core.Holant.Bridge.ChallengeRawCodeScanner
public import Undec.Core.Holant.Complexity.TM2.Run

/-!
# Standard TM2 for the finite-state raw-code scanner

The first pass annotates each source symbol with the scanner phase at that
position. The scratch stack therefore holds annotated symbols in reverse
source order. The second pass takes each annotation's bounded output chunk
from right to left and pushes its bits onto the output stack. Because every
chunk has at most sixteen bits, the output index is a `Fin 17` control
state; no unbounded data is hidden in the machine's finite state.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.RawCodeScannerMachine

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge.RawCodeScanner
open Turing

abbrev Token := Phase × Alphabet

def chunk (token : Token) : List Bool :=
  (transition token.1 token.2).2

def nextPhase (token : Token) : Phase :=
  (transition token.1 token.2).1

def chunkCount (token : Token) : Fin 17 :=
  ⟨(chunk token).length, by
    have h := transition_output_length_le_sixteen token.1 token.2
    dsimp [chunk] at *
    omega⟩

def previous (index : Fin 17) : Fin 17 :=
  ⟨index.val - 1, by omega⟩

inductive Stack
  | input
  | scratch
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by cases stack <;> simp

abbrev stackAlphabet : Stack → Type
  | .input => Alphabet
  | .scratch => Token
  | .output => Bool

inductive Label
  | scan
  | read
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .read, .emit}
  complete label := by cases label <;> simp

abbrev State := Phase × Option Token × Fin 17

def initialState : State := (.outerStart, none, 0)

def scanState (state : State) (symbol : Option Alphabet) : State :=
  (state.1, symbol.map (fun value => (state.1, value)), 0)

def afterScan (state : State) : State :=
  (nextPhase (state.2.1.getD (.outerStart, .blank)), none, 0)

def readState (state : State) (token : Option Token) : State :=
  (state.1, token, token.elim 0 chunkCount)

def afterEmit (state : State) : State :=
  (state.1, state.2.1, previous state.2.2)

/-- This program uses one TM2 transition to record a source symbol, one to
read an annotated symbol, and one for each bit emitted. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet
  Γk₀Fin := inferInstanceAs (Fintype Alphabet)
  Λ := Label
  main := .scan
  σ := State
  initialState := initialState
  m
    | .scan =>
        .pop .input scanState
          (.branch (fun state => state.2.1.isSome)
            (.push .scratch
              (fun state => state.2.1.getD (.outerStart, .blank))
              (.load afterScan (.goto fun _ => .scan)))
            (.goto fun _ => .read))
    | .read =>
        .pop .scratch readState
          (.branch (fun state => state.2.1.isSome)
            (.goto fun _ => .emit)
            (.load (fun _ => initialState) .halt))
    | .emit =>
        .branch (fun state => state.2.2.val > 0)
          (.push .output
            (fun state =>
              (chunk (state.2.1.getD (.outerStart, .blank))).getD
                (state.2.2.val - 1) false)
            (.load afterEmit (.goto fun _ => .emit)))
          (.goto fun _ => .read)

def wordStacks (input : List Alphabet)
    (scratch : List Token) (output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .scratch => scratch
  | .output => output

def cfg (label : Label) (state : State)
    (input : List Alphabet) (scratch : List Token)
    (output : List Bool) : machine.Cfg :=
  ⟨label, state, wordStacks input scratch output⟩

/-- Source-order phase annotations; the physical scratch stack stores this
list in reverse order after the scan pass. -/
def annotate : Phase → List Alphabet → Phase × List Token
  | phase, [] => (phase, [])
  | phase, symbol :: rest =>
      let token := (phase, symbol)
      let later := annotate (nextPhase token) rest
      (later.1, token :: later.2)

/-- Annotation and the earlier streaming specification have exactly the
same final phase and output chunks. -/
theorem annotate_eq_scan (phase : Phase)
    (word : List Alphabet) :
    (annotate phase word).1 = (scan phase word).1 ∧
      ((annotate phase word).2.flatMap chunk) =
        (scan phase word).2 := by
  induction word generalizing phase with
  | nil => simp [annotate, scan]
  | cons symbol rest ih =>
      have hsuffix := ih (nextPhase (phase, symbol))
      simp only [annotate, scan, nextPhase, chunk,
        List.flatMap_cons]
      cases h : transition phase symbol with
      | mk next bits =>
          simpa [nextPhase, chunk, h] using hsuffix

@[simp] theorem wordStacks_update_input
    (input replacement : List Alphabet)
    (scratch : List Token) (output : List Bool) :
    Function.update (wordStacks input scratch output)
      .input replacement =
        wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_scratch
    (input : List Alphabet)
    (scratch replacement : List Token) (output : List Bool) :
    Function.update (wordStacks input scratch output)
      .scratch replacement =
        wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_output
    (input : List Alphabet) (scratch : List Token)
    (output replacement : List Bool) :
    Function.update (wordStacks input scratch output)
      .output replacement =
        wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

theorem initList_eq_cfg (word : List Alphabet) :
    Turing.initList machine word =
      cfg .scan initialState word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_scan_cons (phase : Phase)
    (symbol : Alphabet) (remaining : List Alphabet)
    (scratch : List Token) (output : List Bool) :
    machine.step
      (cfg .scan (phase, none, 0)
        (symbol :: remaining) scratch output) =
      some (cfg .scan (nextPhase (phase, symbol), none, 0)
        remaining ((phase, symbol) :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, scanState,
    afterScan]
  rfl

theorem step_scan_nil (phase : Phase)
    (scratch : List Token) (output : List Bool) :
    machine.step
      (cfg .scan (phase, none, 0) [] scratch output) =
      some (cfg .read (phase, none, 0) [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, scanState]
  rfl

theorem step_read_cons (state : State)
    (token : Token) (remaining : List Token)
    (output : List Bool) :
    machine.step
      (cfg .read state
        [] (token :: remaining) output) =
      some (cfg .emit (state.1, some token, chunkCount token)
        [] remaining output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, readState]
  rfl

theorem step_read_nil (state : State)
    (output : List Bool) :
    machine.step
      (cfg .read state [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg,
    readState, initialState, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_emit_pos (phase : Phase)
    (token : Token) (index : Fin 17)
    (hpos : 0 < index.val) (scratch : List Token)
    (output : List Bool) :
    machine.step
      (cfg .emit (phase, some token, index)
        [] scratch output) =
      some (cfg .emit (phase, some token, previous index)
        [] scratch
          ((chunk token).getD (index.val - 1) false :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, hpos,
    afterEmit]
  rfl

theorem step_emit_zero (phase : Phase)
    (token : Token) (scratch : List Token)
    (output : List Bool) :
    machine.step
      (cfg .emit (phase, some token, 0)
        [] scratch output) =
      some (cfg .read (phase, some token, 0)
        [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

end Undec.Core.Holant.Bridge.RawCodeScannerMachine
