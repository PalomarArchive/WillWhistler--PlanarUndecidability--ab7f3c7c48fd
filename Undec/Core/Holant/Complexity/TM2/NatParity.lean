module

public import Undec.Core.Holant.Complexity.TM2.NatShift

/-!
# Linear-time parity on canonical binary naturals

The natural-number code is little-endian. Its first bit is parity; an empty
code represents zero and has false parity. The finite two-stack machine
remembers the first bit, consumes the rest of the input, and writes one
Boolean bit on its separate output stack.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NatParity

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- The first encoded bit, with false for the empty word, is natural
parity. -/
theorem encodeNat_headI (n : ℕ) :
    (Computability.encodeNat n).headI = n.bodd := by
  rw [TM2NatShift.encodeNat_eq_bits]
  exact (Nat.bodd_eq_bits_head n).symm

inductive Stack
  | input
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .output}
  complete stack := by cases stack <;> simp

inductive Label
  | start
  | drain
  deriving DecidableEq

instance : Fintype Label where
  elems := {.start, .drain}
  complete label := by cases label <;> simp

/-- Remember the first bit and whether the last input pop succeeded. -/
abbrev State := Bool × Option Bool

/-- Read the least significant bit, drain the input stack, and write one
canonical Boolean bit. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .start
  σ := State
  initialState := (false, none)
  m
    | .start =>
        .pop .input (fun _ value => (value.getD false, value))
          (.branch (fun state => state.2.isSome)
            (.goto fun _ => .drain)
            (.push .output (fun state => state.1)
              (.load (fun _ => (false, none)) .halt)))
    | .drain =>
        .pop .input (fun state value => (state.1, value))
          (.branch (fun state => state.2.isSome)
            (.goto fun _ => .drain)
            (.push .output (fun state => state.1)
              (.load (fun _ => (false, none)) .halt)))

def wordStacks (input output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .output => output

def cfg (label : Label) (state : State)
    (input output : List Bool) : machine.Cfg where
  l := some label
  var := state
  stk := wordStacks input output

theorem initList_eq_cfg (word : List Bool) :
    Turing.initList machine word =
      cfg .start (false, none) word [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_start_nil :
    machine.step (cfg .start (false, none) [] []) =
      some (Turing.haltList machine [false]) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg,
    Turing.haltList, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_start_cons (bit : Bool) (tail : List Bool) :
    machine.step (cfg .start (false, none) (bit :: tail) []) =
      some (cfg .drain (bit, some bit) tail []) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_drain_cons (head : Bool) (last : Option Bool)
    (bit : Bool) (tail : List Bool) :
    machine.step (cfg .drain (head, last) (bit :: tail) []) =
      some (cfg .drain (head, some bit) tail []) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_drain_nil (head : Bool) (last : Option Bool) :
    machine.step (cfg .drain (head, last) [] []) =
      some (Turing.haltList machine [head]) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg,
    Turing.haltList, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

def drain_evalsInTime (head : Bool) (last : Option Bool)
    (tail : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .drain (head, last) tail [])
      (some (Turing.haltList machine [head]))
      (tail.length + 1) := by
  induction tail generalizing last with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_drain_nil head last)
  | cons bit tail ih =>
      have first := evalsToInTime_one machine.step
        (step_drain_cons head last bit tail)
      have rest := ih (some bit)
      have complete := StateTransition.EvalsToInTime.trans
        machine.step 1 (tail.length + 1)
        (cfg .drain (head, last) (bit :: tail) [])
        (cfg .drain (head, some bit) tail [])
        (some (Turing.haltList machine [head]))
        first rest
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using complete

def evalsInTime (word : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine word)
      (some (Turing.haltList machine [word.headI]))
      (word.length + 1) := by
  cases word with
  | nil =>
      simpa [initList_eq_cfg, List.headI] using
        evalsToInTime_one machine.step step_start_nil
  | cons bit tail =>
      have first := evalsToInTime_one machine.step
        (step_start_cons bit tail)
      have rest := drain_evalsInTime bit (some bit) tail
      have complete := StateTransition.EvalsToInTime.trans
        machine.step 1 (tail.length + 1)
        (cfg .start (false, none) (bit :: tail) [])
        (cfg .drain (bit, some bit) tail [])
        (some (Turing.haltList machine [bit]))
        first rest
      simpa only [initList_eq_cfg, List.headI_cons,
        List.length_cons, Nat.succ_eq_add_one] using complete

/-- Explicit standard-machine witness for parity of a binary natural. -/
noncomputable def polytimeWitness :
    Turing.TM2ComputableInPolyTime
      natBitEncoding.encode boolBitEncoding.encode Nat.bodd where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun n := by
    unfold Turing.TM2OutputsInTime
    simpa [natBitEncoding_encode, boolBitEncoding_encode,
      encodeNat_headI] using evalsInTime (Computability.encodeNat n)

theorem polytime :
    PolytimeComputable natBitEncoding boolBitEncoding Nat.bodd :=
  ⟨polytimeWitness⟩

theorem polynomialOutputSize :
    PolynomialOutputSize natBitEncoding boolBitEncoding Nat.bodd := by
  refine ⟨1, 1, ?_⟩
  intro n
  simp

/-- Parity registered for later structured binary arithmetic. -/
noncomputable def program :
    Structured.Program ℕ Bool natBitEncoding boolBitEncoding where
  run := Nat.bodd
  outputSize := polynomialOutputSize
  polytime := polytime

end Undec.Core.Holant.Complexity.TM2NatParity
