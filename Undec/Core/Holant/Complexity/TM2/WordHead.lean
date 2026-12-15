module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.Run

/-!
# Linear scan for the first bit of a raw word

This finite two-stack machine remembers the first input bit, consumes the
entire input so that it reaches the standard halted configuration, and emits
that bit.  The empty word emits `false`.

The exact cost is `n + 1`: one step per bit and one final empty-stack step.
The primitive is representation-level; canonical binary-natural parity is a
separate client.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2WordHead

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Input and one-bit output stacks. -/
inductive Stack
  | input
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .output}
  complete stack := by
    cases stack <;> simp

/-- The state stores the latest pop and the first bit seen so far. -/
abbrev State :=
  Option Bool × Option Bool

/-- Keep an earlier remembered bit, otherwise adopt the new optional bit. -/
def rememberFirst
    (remembered current : Option Bool) :
    Option Bool :=
  match remembered with
  | some bit => some bit
  | none => current

@[simp]
theorem rememberFirst_none_left
    (current : Option Bool) :
    rememberFirst none current = current :=
  rfl

@[simp]
theorem rememberFirst_some_left
    (bit : Bool) (current : Option Bool) :
    rememberFirst (some bit) current = some bit :=
  rfl

@[simp]
theorem rememberFirst_none_right
    (remembered : Option Bool) :
    rememberFirst remembered none = remembered := by
  cases remembered <;> rfl

/-- Preserve the first remembered bit while recording whether the current
pop succeeded. -/
def scanUpdate
    (state : State)
    (value : Option Bool) : State :=
  (value, rememberFirst state.2 value)

/-- Consume the input, remember its first bit, then emit that bit or `false`
for the empty word. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := State
  initialState := (none, none)
  m _ :=
    .pop .input scanUpdate
      (.branch (fun state => state.1.isSome)
        (.goto fun _ => ())
        (.push .output
          (fun state => state.2.getD false)
          (.load (fun _ => (none, none))
            .halt)))

/-- Complete two-stack invariant. -/
def wordStacks
    (input output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .output => output

@[simp]
theorem wordStacks_update_input
    (input replacement output : List Bool) :
    Function.update (wordStacks input output)
        .input replacement =
      wordStacks replacement output := by
  funext stack
  cases stack <;> simp [wordStacks]

@[simp]
theorem wordStacks_update_output
    (input output replacement : List Bool) :
    Function.update (wordStacks input output)
        .output replacement =
      wordStacks input replacement := by
  funext stack
  cases stack <;> simp [wordStacks]

/-- Scanning configuration with an exposed finite-control state. -/
def scanCfg
    (state : State)
    (remaining output : List Bool) :
    machine.Cfg where
  l := some ()
  var := state
  stk := wordStacks remaining output

theorem initList_eq_scanCfg
    (word : List Bool) :
    Turing.initList machine word =
      scanCfg (none, none) word [] := by
  unfold Turing.initList scanCfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- One nonempty scan consumes a bit and records it only if no earlier bit
has been remembered. -/
theorem step_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (scanCfg state (bit :: remaining) output) =
      some
        (scanCfg
          (some bit,
            rememberFirst state.2 (some bit))
          remaining output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, scanCfg, wordStacks,
    scanUpdate]
  rfl

/-- The empty-stack step emits the remembered head, defaulting to `false`. -/
theorem step_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (scanCfg state [] output) =
      some
        (Turing.haltList machine
          (state.2.getD false :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, scanCfg,
    wordStacks, scanUpdate]
  congr 2
  funext stack
  cases stack <;> rfl

/-- The head selected from a remembered prefix or the remaining word. -/
def selectedHead
    (remembered : Option Bool)
    (remaining : List Bool) : Bool :=
  (rememberFirst remembered remaining.head?).getD
    false

/-- Exact scan: one step per remaining bit and one final output step. -/
def scan_evalsInTime
    (state : State)
    (remaining output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (scanCfg state remaining output)
      (some
        (Turing.haltList machine
          (selectedHead state.2 remaining :: output)))
      (remaining.length + 1) := by
  induction remaining generalizing state output with
  | nil =>
      rcases state with ⟨current, remembered⟩
      cases remembered with
      | none =>
          simpa [selectedHead, rememberFirst] using
            (evalsToInTime_one machine.step
              (step_nil (current, none) output))
      | some bit =>
          simpa [selectedHead, rememberFirst] using
            (evalsToInTime_one machine.step
              (step_nil (current, some bit) output))
  | cons bit remaining induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (scanCfg state
              (bit :: remaining) output)
            (some
              (scanCfg
                (some bit,
                  rememberFirst state.2 (some bit))
                remaining output))
            1 :=
        evalsToInTime_one machine.step
          (step_cons state bit remaining output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1
          (remaining.length + 1)
          (scanCfg state
            (bit :: remaining) output)
          (scanCfg
            (some bit,
              rememberFirst state.2 (some bit))
            remaining output)
          (some
            (Turing.haltList machine
              (selectedHead
                  (rememberFirst state.2 (some bit))
                  remaining ::
                output)))
          firstStep
          (induction
            (some bit,
              rememberFirst state.2 (some bit))
            output)
      convert complete using 1 <;>
        cases state.2 <;>
        simp [selectedHead, rememberFirst]

/-- Public raw-word head operation, defaulting to `false` on empty input. -/
def headDFalse
    (word : List Bool) : Bool :=
  word.head?.getD false

/-- Complete exact canonical run. -/
def head_evalsInTime
    (word : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine word)
      (some
        (Turing.haltList machine
          [headDFalse word]))
      (word.length + 1) := by
  rw [initList_eq_scanCfg]
  simpa [headDFalse, selectedHead] using
    scan_evalsInTime (none, none) word []

/-- Explicit standard-machine witness with time polynomial `X + 1`. -/
noncomputable def headPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode
      boolBitEncoding.encode
      headDFalse where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun word := by
    unfold Turing.TM2OutputsInTime
    simpa using head_evalsInTime word

/-- The one-bit result has constant encoded output size. -/
theorem head_polynomialOutputSize :
    PolynomialOutputSize
      bitstringEncoding boolBitEncoding
      headDFalse := by
  refine ⟨1, 0, ?_⟩
  intro word
  simp

/-- Raw-word head reaches the standard polynomial-time endpoint. -/
theorem head_polytime :
    PolytimeComputable
      bitstringEncoding boolBitEncoding
      headDFalse :=
  ⟨headPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2WordHead
