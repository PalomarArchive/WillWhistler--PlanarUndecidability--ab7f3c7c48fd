module

public import Undec.Core.Holant.Bridge.ChallengeFramedEncoding
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Encoding.Product
public import Undec.Core.Holant.Complexity.TM2.Run

/-!
# Three-field statement raw-code assembler

The input contains three already bitized statement words in a nested
Boolean product: edge count, left row list, and right row list. This finite
machine removes the two product frames and inserts the raw-code outer
brackets and two commas. The output is the three-bit representation of the
exact challenge raw-code word.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.RawCodeTripleMachine

open Undec.Core.Holant.Statement
open Turing

inductive Stack
  | input
  | scratch
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by cases stack <;> simp

abbrev stackAlphabet : Stack → Type
  | .input => Bool
  | .scratch => Bool
  | .output => Bool

inductive Label
  | initialise
  | first
  | second
  | third
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.initialise, .first, .second, .third, .emit}
  complete label := by cases label <;> simp

abbrev State := Option Bool

/-- Push one statement-symbol code in reverse onto scratch. -/
def pushCode (symbol : Alphabet)
    (next : Turing.TM2.Stmt stackAlphabet Label State) :
    Turing.TM2.Stmt stackAlphabet Label State :=
  .push .scratch (fun _ => AlphabetMachine.firstBit symbol)
    (.push .scratch (fun _ => AlphabetMachine.secondBit symbol)
      (.push .scratch (fun _ => AlphabetMachine.thirdBit symbol)
        next))

abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet
  Λ := Label
  main := .initialise
  σ := State
  initialState := none
  m
    | .initialise =>
        pushCode .bra (.goto fun _ => .first)
    | .first =>
        .pop .input (fun _ bit => bit)
          (.branch Option.isSome
            (.branch (fun state => decide (state = some false))
              (.pop .input (fun _ bit => bit)
                (.push .scratch (fun state => state.getD false)
                  (.goto fun _ => .first)))
              (pushCode .comma (.goto fun _ => .second)))
            .halt)
    | .second =>
        .pop .input (fun _ bit => bit)
          (.branch Option.isSome
            (.branch (fun state => decide (state = some false))
              (.pop .input (fun _ bit => bit)
                (.push .scratch (fun state => state.getD false)
                  (.goto fun _ => .second)))
              (pushCode .comma (.goto fun _ => .third)))
            .halt)
    | .third =>
        .pop .input (fun _ bit => bit)
          (.branch Option.isSome
            (.push .scratch (fun state => state.getD false)
              (.goto fun _ => .third))
            (pushCode .ket (.goto fun _ => .emit)))
    | .emit =>
        .pop .scratch (fun _ bit => bit)
          (.branch Option.isSome
            (.push .output (fun state => state.getD false)
              (.goto fun _ => .emit))
            (.load (fun _ => none) .halt))

def wordStacks (input scratch output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .scratch => scratch
  | .output => output

def cfg (label : Label) (state : State)
    (input scratch output : List Bool) : machine.Cfg :=
  ⟨label, state, wordStacks input scratch output⟩

@[simp] theorem wordStacks_update_input
    (input replacement scratch output : List Bool) :
    Function.update (wordStacks input scratch output) .input replacement =
      wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_scratch
    (input scratch replacement output : List Bool) :
    Function.update (wordStacks input scratch output) .scratch replacement =
      wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_output
    (input scratch output replacement : List Bool) :
    Function.update (wordStacks input scratch output) .output replacement =
      wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

end Undec.Core.Holant.Bridge.RawCodeTripleMachine
