module

public import Undec.Core.Holant.Bridge.ChallengeRationalPairMachine
public import Undec.Core.Holant.Complexity.TM2.Run
public import Mathlib.Tactic

/-!
# Writing the statement's rational-pair envelope

The Boolean product frame is parsed from its left edge. Numerator and
denominator bits are saved on separate scratch stacks. The machine then
writes the bracketed alphabet pair from right to left. This is the inverse
representation step to `ChallengeRationalPairMachine` on canonical words.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.RationalPairDecodeMachine

open Undec.Core.Holant
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Bridge
open Turing

inductive Stack
  | input
  | numerator
  | denominator
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .numerator, .denominator, .output}
  complete stack := by
    cases stack <;> simp

abbrev stackAlphabet : Stack → Type
  | .input => Bool
  | .numerator => Bool
  | .denominator => Bool
  | .output => Alphabet

inductive Label
  | scanFirst
  | scanPayload
  | scanSecond
  | emitDenominator
  | emitNumerator
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scanFirst, .scanPayload, .scanSecond,
    .emitDenominator, .emitNumerator}
  complete label := by
    cases label <;> simp

abbrev State := Option Bool

abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Label
  main := .scanFirst
  σ := State
  initialState := none
  m
    | .scanFirst =>
        .pop .input (fun _ value => value)
          (.branch (fun state => state.getD false)
            (.goto fun _ => .scanSecond)
            (.goto fun _ => .scanPayload))
    | .scanPayload =>
        .pop .input (fun _ value => value)
          (.push .numerator (fun state => state.getD false)
            (.goto fun _ => .scanFirst))
    | .scanSecond =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .denominator (fun state => state.getD false)
              (.goto fun _ => .scanSecond))
            (.push .output (fun _ => .ket)
              (.goto fun _ => .emitDenominator)))
    | .emitDenominator =>
        .pop .denominator (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => .bit (state.getD false))
              (.goto fun _ => .emitDenominator))
            (.push .output (fun _ => .comma)
              (.goto fun _ => .emitNumerator)))
    | .emitNumerator =>
        .pop .numerator (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => .bit (state.getD false))
              (.goto fun _ => .emitNumerator))
            (.push .output (fun _ => .bra)
              (.load (fun _ => none) .halt)))

def wordStacks (input numerator denominator : List Bool)
    (output : List Alphabet) :
    ∀ stack : Stack, List (stackAlphabet stack)
  | .input => input
  | .numerator => numerator
  | .denominator => denominator
  | .output => output

def cfg (label : Label) (state : State)
    (input numerator denominator : List Bool)
    (output : List Alphabet) : machine.Cfg :=
  ⟨label, state,
    wordStacks input numerator denominator output⟩

@[simp] theorem wordStacks_update_input
    (input replacement numerator denominator : List Bool)
    (output : List Alphabet) :
    Function.update
      (wordStacks input numerator denominator output)
      .input replacement =
        wordStacks replacement numerator denominator output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_numerator
    (input numerator replacement denominator : List Bool)
    (output : List Alphabet) :
    Function.update
      (wordStacks input numerator denominator output)
      .numerator replacement =
        wordStacks input replacement denominator output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_denominator
    (input numerator denominator replacement : List Bool)
    (output : List Alphabet) :
    Function.update
      (wordStacks input numerator denominator output)
      .denominator replacement =
        wordStacks input numerator replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_output
    (input numerator denominator : List Bool)
    (output replacement : List Alphabet) :
    Function.update
      (wordStacks input numerator denominator output)
      .output replacement =
        wordStacks input numerator denominator replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

theorem initList_eq_cfg (word : List Bool) :
    Turing.initList machine word =
      cfg .scanFirst none word [] [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_scanFirst_payload (state : State)
    (bit : Bool) (remaining numerator denominator : List Bool)
    (output : List Alphabet) :
    machine.step
      (cfg .scanFirst state
        (false :: bit :: remaining)
        numerator denominator output) =
    some (cfg .scanPayload (some false)
      (bit :: remaining) numerator denominator output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_scanPayload (state : State)
    (bit : Bool) (remaining numerator denominator : List Bool)
    (output : List Alphabet) :
    machine.step
      (cfg .scanPayload state (bit :: remaining)
        numerator denominator output) =
    some (cfg .scanFirst (some bit) remaining
      (bit :: numerator) denominator output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_scanFirst_delimiter (state : State)
    (remaining numerator denominator : List Bool)
    (output : List Alphabet) :
    machine.step
      (cfg .scanFirst state (true :: remaining)
        numerator denominator output) =
    some (cfg .scanSecond (some true) remaining
      numerator denominator output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_scanSecond_bit (state : State)
    (bit : Bool) (remaining numerator denominator : List Bool)
    (output : List Alphabet) :
    machine.step
      (cfg .scanSecond state (bit :: remaining)
        numerator denominator output) =
    some (cfg .scanSecond (some bit) remaining
      numerator (bit :: denominator) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_scanSecond_nil (state : State)
    (numerator denominator : List Bool)
    (output : List Alphabet) :
    machine.step
      (cfg .scanSecond state [] numerator denominator output) =
    some (cfg .emitDenominator none [] numerator denominator
      (.ket :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emitDenominator_bit (state : State)
    (bit : Bool) (remaining numerator : List Bool)
    (output : List Alphabet) :
    machine.step
      (cfg .emitDenominator state [] numerator
        (bit :: remaining) output) =
    some (cfg .emitDenominator (some bit) [] numerator
      remaining (.bit bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emitDenominator_nil (state : State)
    (numerator : List Bool) (output : List Alphabet) :
    machine.step
      (cfg .emitDenominator state [] numerator [] output) =
    some (cfg .emitNumerator none [] numerator []
      (.comma :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emitNumerator_bit (state : State)
    (bit : Bool) (remaining : List Bool)
    (output : List Alphabet) :
    machine.step
      (cfg .emitNumerator state []
        (bit :: remaining) [] output) =
    some (cfg .emitNumerator (some bit) [] remaining []
      (.bit bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emitNumerator_nil (state : State)
    (output : List Alphabet) :
    machine.step
      (cfg .emitNumerator state [] [] [] output) =
    some (Turing.haltList machine (.bra :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg,
    wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Read the framed first component and store its payload backwards. -/
def scanFirst_evalsInTime (state : State)
    (bits remaining numerator denominator : List Bool)
    (output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scanFirst state
        (productFirstFrame bits ++ remaining)
        numerator denominator output)
      (some (cfg .scanSecond (some true) remaining
        (bits.reverse ++ numerator) denominator output))
      (2 * bits.length + 1) := by
  induction bits generalizing state numerator with
  | nil =>
      simpa [productFirstFrame] using
        evalsToInTime_one machine.step
          (step_scanFirst_delimiter state remaining
            numerator denominator output)
  | cons bit bits ih =>
      have first := evalsToInTime_one machine.step
        (step_scanFirst_payload state bit
          (productFirstFrame bits ++ remaining)
          numerator denominator output)
      have second := evalsToInTime_one machine.step
        (step_scanPayload (some false) bit
          (productFirstFrame bits ++ remaining)
          numerator denominator output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .scanFirst state
            (false :: bit ::
              (productFirstFrame bits ++ remaining))
            numerator denominator output)
          (cfg .scanPayload (some false)
            (bit :: productFirstFrame bits ++ remaining)
            numerator denominator output)
          (some (cfg .scanFirst (some bit)
            (productFirstFrame bits ++ remaining)
            (bit :: numerator) denominator output))
          first second
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * bits.length + 1)
          (cfg .scanFirst state
            (false :: bit ::
              (productFirstFrame bits ++ remaining))
            numerator denominator output)
          (cfg .scanFirst (some bit)
            (productFirstFrame bits ++ remaining)
            (bit :: numerator) denominator output)
          (some (cfg .scanSecond (some true) remaining
            (bits.reverse ++ bit :: numerator)
            denominator output))
          (by simpa using firstTwo)
          (ih (some bit) (bit :: numerator))
      convert complete using 1 <;>
        simp [productFirstFrame, List.reverse_cons,
          List.append_assoc]

/-- Read the unframed denominator and start the output with its closing
bracket. -/
def scanSecond_evalsInTime (state : State)
    (bits numerator denominator : List Bool)
    (output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scanSecond state bits numerator denominator output)
      (some (cfg .emitDenominator none [] numerator
        (bits.reverse ++ denominator) (.ket :: output)))
      (bits.length + 1) := by
  induction bits generalizing state denominator with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_scanSecond_nil state numerator denominator output)
  | cons bit bits ih =>
      have first := evalsToInTime_one machine.step
        (step_scanSecond_bit state bit bits
          numerator denominator output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          (cfg .scanSecond state (bit :: bits)
            numerator denominator output)
          (cfg .scanSecond (some bit) bits
            numerator (bit :: denominator) output)
          (some (cfg .emitDenominator none [] numerator
            (bits.reverse ++ bit :: denominator)
            (.ket :: output)))
          first (ih (some bit) (bit :: denominator))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Emit the saved denominator in source order, then its preceding comma. -/
def emitDenominator_evalsInTime (state : State)
    (bits numerator : List Bool) (output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emitDenominator state [] numerator bits output)
      (some (cfg .emitNumerator none [] numerator []
        (.comma :: bits.reverse.map Computability.Γ'.bit ++ output)))
      (bits.length + 1) := by
  induction bits generalizing state output with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_emitDenominator_nil state numerator output)
  | cons bit bits ih =>
      have first := evalsToInTime_one machine.step
        (step_emitDenominator_bit state bit bits numerator output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          (cfg .emitDenominator state [] numerator
            (bit :: bits) output)
          (cfg .emitDenominator (some bit) [] numerator bits
            (.bit bit :: output))
          (some (cfg .emitNumerator none [] numerator []
            (.comma :: bits.reverse.map Computability.Γ'.bit ++
              .bit bit :: output)))
          first (ih (some bit) (.bit bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.map_append,
          List.append_assoc]

/-- Emit the saved numerator in source order, then its preceding opening
bracket. -/
def emitNumerator_evalsInTime (state : State)
    (bits : List Bool) (output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emitNumerator state [] bits [] output)
      (some (Turing.haltList machine
        (.bra :: bits.reverse.map Computability.Γ'.bit ++ output)))
      (bits.length + 1) := by
  induction bits generalizing state output with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_emitNumerator_nil state output)
  | cons bit bits ih =>
      have first := evalsToInTime_one machine.step
        (step_emitNumerator_bit state bit bits output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          (cfg .emitNumerator state [] (bit :: bits) [] output)
          (cfg .emitNumerator (some bit) [] bits []
            (.bit bit :: output))
          (some (Turing.haltList machine
            (.bra :: bits.reverse.map Computability.Γ'.bit ++
              .bit bit :: output)))
          first (ih (some bit) (.bit bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.map_append,
          List.append_assoc]

/-- The complete machine writes exactly the statement's bracketed
integer/natural pair on every canonical Boolean product word. -/
def pair_evalsInTime (numerator : ℤ) (denominator : ℕ) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        ((prodBitEncoding signedMagnitudeBitEncoding
          natBitEncoding).encode (numerator, denominator)))
      (some (Turing.haltList machine
        (encodePair encodeInt encodeNat
          (numerator, denominator))))
      (3 * (signedMagnitudeWord numerator).length +
        2 * (natBitEncoding.encode denominator).length + 4) := by
  let numBits := signedMagnitudeWord numerator
  let denBits := natBitEncoding.encode denominator
  have hinput :
      (prodBitEncoding signedMagnitudeBitEncoding
        natBitEncoding).encode (numerator, denominator) =
          productFirstFrame numBits ++ denBits := by
    rfl
  have houtput :
      encodePair encodeInt encodeNat (numerator, denominator) =
        .bra :: numBits.map Computability.Γ'.bit ++
          .comma :: denBits.map Computability.Γ'.bit ++ [.ket] := by
    simp [encodePair, encodeNat,
      signedMagnitudeWord_map_bit, numBits, denBits,
      List.append_assoc]
  have first := scanFirst_evalsInTime none
    numBits denBits [] [] []
  have second := scanSecond_evalsInTime (some true)
    denBits numBits.reverse [] []
  have third := emitDenominator_evalsInTime none
    denBits.reverse numBits.reverse [.ket]
  have fourth := emitNumerator_evalsInTime none
    numBits.reverse
    (.comma :: denBits.map Computability.Γ'.bit ++ [.ket])
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step (2 * numBits.length + 1)
      (denBits.length + 1)
      (cfg .scanFirst none
        (productFirstFrame numBits ++ denBits) [] [] [])
      (cfg .scanSecond (some true) denBits
        numBits.reverse [] [])
      (some (cfg .emitDenominator none []
        numBits.reverse denBits.reverse [.ket]))
      (by simpa using first)
      (by simpa using second)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * numBits.length + 1 + (denBits.length + 1))
      (denBits.reverse.length + 1)
      (cfg .scanFirst none
        (productFirstFrame numBits ++ denBits) [] [] [])
      (cfg .emitDenominator none []
        numBits.reverse denBits.reverse [.ket])
      (some (cfg .emitNumerator none [] numBits.reverse []
        (.comma :: denBits.map Computability.Γ'.bit ++ [.ket])))
      (by convert firstTwo using 1; omega)
      (by simpa using third)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * numBits.length + 1 +
        (denBits.length + 1) + (denBits.reverse.length + 1))
      (numBits.reverse.length + 1)
      (cfg .scanFirst none
        (productFirstFrame numBits ++ denBits) [] [] [])
      (cfg .emitNumerator none [] numBits.reverse []
        (.comma :: denBits.map Computability.Γ'.bit ++ [.ket]))
      (some (Turing.haltList machine
        (.bra :: numBits.map Computability.Γ'.bit ++
          .comma :: denBits.map Computability.Γ'.bit ++ [.ket])))
      (by convert firstThree using 1; omega)
      (by simpa using fourth)
  convert complete using 1 <;>
    simp [initList_eq_cfg, hinput, houtput,
      numBits, denBits, List.length_reverse]; omega

/-- The whole bracketed pair writer has a uniform linear-time standard
TM2 witness. -/
noncomputable def pairPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding signedMagnitudeBitEncoding
        natBitEncoding).encode
      (encodePair encodeInt encodeNat)
      (id : ℤ × ℕ → ℤ × ℕ) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Alphabet
  time := Polynomial.C 4 + Polynomial.C 3 * Polynomial.X
  outputsFun pair := by
    unfold Turing.TM2OutputsInTime
    rcases pair with ⟨numerator, denominator⟩
    have run := pair_evalsInTime numerator denominator
    have hsize :
        ((prodBitEncoding signedMagnitudeBitEncoding
          natBitEncoding).encode
          (numerator, denominator)).length =
            2 * (signedMagnitudeWord numerator).length + 1 +
              (natBitEncoding.encode denominator).length := by
      rw [prodBitEncoding_encode]
      simp [productFirstFrame_length,
        signedMagnitudeBitEncoding]
    have htime :
        3 * (signedMagnitudeWord numerator).length +
          2 * (natBitEncoding.encode denominator).length + 4 ≤
        (Polynomial.C 4 +
          Polynomial.C 3 * Polynomial.X).eval
          ((prodBitEncoding signedMagnitudeBitEncoding
            natBitEncoding).encode
              (numerator, denominator)).length := by
      rw [hsize]
      simp [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X]
      omega
    convert EvalsToInTime.mono run htime using 1 <;>
      simp

end Undec.Core.Holant.Bridge.RationalPairDecodeMachine
