module

public import Undec.Core.Holant.Complexity.TM2.Run
public import Mathlib.Tactic

/-!
# A uniform finite-symbol word map

A standard three-stack TM2 first reverses a word onto scratch, then emits
one mapped symbol per scratch symbol. The run and time bound are independent
of the finite source and target alphabets and of the particular map.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2SymbolMap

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

inductive Label
  | scan
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .emit}
  complete label := by
    cases label <;> simp

abbrev stackAlphabet (Source Target : Type) : Stack → Type
  | .input => Source
  | .scratch => Source
  | .output => Target

/-- A finite standard machine for `List.map f`. -/
abbrev machine {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet Source Target
  Γk₀Fin := inferInstanceAs (Fintype Source)
  Λ := Label
  main := .scan
  σ := Option Source
  initialState := none
  m
    | .scan =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .scratch (fun state => state.getD default)
              (.goto fun _ => .scan))
            (.goto fun _ => .emit))
    | .emit =>
        .pop .scratch (fun _ value => value)
          (.branch Option.isSome
            (.push .output (fun state => f (state.getD default))
              (.goto fun _ => .emit))
            .halt)

def wordStacks {Source Target : Type}
    (input scratch : List Source) (output : List Target) :
    ∀ stack : Stack, List (stackAlphabet Source Target stack)
  | .input => input
  | .scratch => scratch
  | .output => output

@[simp] theorem wordStacks_input {Source Target : Type}
    (input scratch : List Source) (output : List Target) :
    wordStacks input scratch output .input = input := rfl

@[simp] theorem wordStacks_scratch {Source Target : Type}
    (input scratch : List Source) (output : List Target) :
    wordStacks input scratch output .scratch = scratch := rfl

@[simp] theorem wordStacks_output {Source Target : Type}
    (input scratch : List Source) (output : List Target) :
    wordStacks input scratch output .output = output := rfl

def cfg {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) (label : Label)
    (state : Option Source)
    (input scratch : List Source) (output : List Target) :
    (machine f).Cfg :=
  ⟨label, state, wordStacks input scratch output⟩

@[simp] theorem wordStacks_update_input {Source Target : Type}
    (input replacement scratch : List Source)
    (output : List Target) :
    Function.update (wordStacks input scratch output)
      .input replacement =
        wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_scratch {Source Target : Type}
    (input scratch replacement : List Source)
    (output : List Target) :
    Function.update (wordStacks input scratch output)
      .scratch replacement =
        wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_output {Source Target : Type}
    (input scratch : List Source)
    (output replacement : List Target) :
    Function.update (wordStacks input scratch output)
      .output replacement =
        wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

theorem initList_eq_cfg {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) (word : List Source) :
    Turing.initList (machine f) word =
      cfg f .scan none word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_scan_cons {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) (state : Option Source)
    (symbol : Source) (remaining scratch : List Source)
    (output : List Target) :
    (machine f).step
      (cfg f .scan state (symbol :: remaining) scratch output) =
    some (cfg f .scan (some symbol) remaining
      (symbol :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_scan_nil {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) (state : Option Source)
    (scratch : List Source) (output : List Target) :
    (machine f).step (cfg f .scan state [] scratch output) =
      some (cfg f .emit none [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emit_cons {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) (state : Option Source)
    (symbol : Source) (remaining : List Source)
    (output : List Target) :
    (machine f).step
      (cfg f .emit state [] (symbol :: remaining) output) =
    some (cfg f .emit (some symbol) [] remaining
      (f symbol :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emit_nil {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) (state : Option Source)
    (output : List Target) :
    (machine f).step (cfg f .emit state [] [] output) =
      some (Turing.haltList (machine f) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg]
  congr 2
  funext stack
  cases stack <;> rfl

/-- The first pass reverses the source word. -/
def scan_evalsInTime {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) (state : Option Source)
    (input scratch : List Source) (output : List Target) :
    StateTransition.EvalsToInTime (machine f).step
      (cfg f .scan state input scratch output)
      (some (cfg f .emit none []
        (input.reverse ++ scratch) output))
      (input.length + 1) := by
  induction input generalizing state scratch with
  | nil =>
      simpa using
        (evalsToInTime_one (machine f).step
          (step_scan_nil f state scratch output))
  | cons symbol remaining ih =>
      have firstStep :
          StateTransition.EvalsToInTime (machine f).step
            (cfg f .scan state (symbol :: remaining)
              scratch output)
            (some (cfg f .scan (some symbol)
              remaining (symbol :: scratch) output)) 1 :=
        evalsToInTime_one (machine f).step
          (step_scan_cons f state symbol remaining scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine f).step 1 (remaining.length + 1)
          (cfg f .scan state (symbol :: remaining)
            scratch output)
          (cfg f .scan (some symbol)
            remaining (symbol :: scratch) output)
          (some (cfg f .emit none []
            (remaining.reverse ++ symbol :: scratch) output))
          firstStep (ih (some symbol) (symbol :: scratch))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- The second pass restores order and emits the mapped symbols. -/
def emit_evalsInTime {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) (state : Option Source)
    (scratch : List Source) (output : List Target) :
    StateTransition.EvalsToInTime (machine f).step
      (cfg f .emit state [] scratch output)
      (some (Turing.haltList (machine f)
        (scratch.reverse.map f ++ output)))
      (scratch.length + 1) := by
  induction scratch generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one (machine f).step
          (step_emit_nil f state output))
  | cons symbol remaining ih =>
      have firstStep :
          StateTransition.EvalsToInTime (machine f).step
            (cfg f .emit state []
              (symbol :: remaining) output)
            (some (cfg f .emit (some symbol) [] remaining
              (f symbol :: output))) 1 :=
        evalsToInTime_one (machine f).step
          (step_emit_cons f state symbol remaining output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine f).step 1 (remaining.length + 1)
          (cfg f .emit state []
            (symbol :: remaining) output)
          (cfg f .emit (some symbol) [] remaining
            (f symbol :: output))
          (some (Turing.haltList (machine f)
            (remaining.reverse.map f ++ f symbol :: output)))
          firstStep (ih (some symbol) (f symbol :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.map_append,
          List.append_assoc]

/-- Mapping every source symbol takes exactly two passes plus two steps. -/
def mapWord_evalsInTime {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) (word : List Source) :
    StateTransition.EvalsToInTime (machine f).step
      (Turing.initList (machine f) word)
      (some (Turing.haltList (machine f) (word.map f)))
      (2 * word.length + 2) := by
  have scan := scan_evalsInTime f none word [] []
  have emit := emit_evalsInTime f none word.reverse []
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine f).step (word.length + 1)
      (word.reverse.length + 1)
      (cfg f .scan none word [] [])
      (cfg f .emit none [] word.reverse [])
      (some (Turing.haltList (machine f)
        (word.reverse.reverse.map f ++ [])))
      (by simpa using scan) emit
  convert complete using 1 <;>
    simp [initList_eq_cfg, List.length_reverse,
      List.reverse_reverse]; omega

/-- Uniform standard-machine polynomial-time witness for a finite-symbol
word map. -/
noncomputable def mapWordPolytimeWitness
    {Source Target : Type}
    [Fintype Source] [Inhabited Source]
    (f : Source → Target) :
    Turing.TM2ComputableInPolyTime
      (id : List Source → List Source)
      (id : List Target → List Target)
      (fun word => word.map f) where
  tm := machine f
  inputAlphabet := Equiv.refl Source
  outputAlphabet := Equiv.refl Target
  time := Polynomial.C 2 + Polynomial.C 2 * Polynomial.X
  outputsFun word := by
    unfold Turing.TM2OutputsInTime
    convert mapWord_evalsInTime f word using 1 <;>
      simp; omega

end Undec.Core.Holant.Complexity.TM2SymbolMap
