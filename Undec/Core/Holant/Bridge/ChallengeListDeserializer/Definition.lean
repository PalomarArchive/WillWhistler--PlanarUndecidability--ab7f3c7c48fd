module

public import Undec.Core.Holant.Bridge.ChallengeNesting
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.TM2.Run

/-!
# Boolean-framed list to bitized bracketed list

This finite machine scans the two-bit framed format from left to right. It
copies payload bits, emits a comma before the first bit of each element,
and emits the two outer brackets. It collects the reverse of the resulting
three-bit-coded statement word on scratch, then transfers scratch to output.
The separate alphabet decoder converts that bitized word to `Γ'` symbols.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ListDeserializer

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
  | scan
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.initialise, .scan, .emit}
  complete label := by cases label <;> simp

/-- Buffered bit and a flag indicating that the next payload bit starts a
new list element. -/
abbrev State := Option Bool × Bool

def reset : State := (none, true)

def inside : State := (none, false)

/-- Push a three-bit statement-symbol code onto scratch. Since scratch is
last-in-first-out, the visible word is the reverse of the code. -/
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
  initialState := reset
  m
    | .initialise =>
        pushCode .bra (.goto fun _ => .scan)
    | .scan =>
        .pop .input (fun state bit => (bit, state.2))
          (.branch (fun state => state.1.isSome)
            (.branch (fun state => state.1.getD false)
              (.pop .input (fun state bit => (bit, state.2))
                (.branch (fun state => state.1.getD false)
                  (pushCode .ket (.goto fun _ => .emit))
                  (.branch (fun state => state.2)
                    (pushCode .comma
                      (.load (fun _ => reset) (.goto fun _ => .scan)))
                    (.load (fun _ => reset) (.goto fun _ => .scan)))))
              (.pop .input (fun state bit => (bit, state.2))
                (.branch (fun state => state.2)
                  (pushCode .comma
                    (.push .scratch (fun state => state.1.getD false)
                      (.load (fun _ => inside) (.goto fun _ => .scan))))
                  (.push .scratch (fun state => state.1.getD false)
                    (.goto fun _ => .scan)))))
            .halt)
    | .emit =>
        .pop .scratch (fun _ bit => (bit, false))
          (.branch (fun state => state.1.isSome)
            (.push .output (fun state => state.1.getD false)
              (.goto fun _ => .emit))
            (.load (fun _ => reset) .halt))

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

end Undec.Core.Holant.Bridge.ListDeserializer
