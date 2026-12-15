module

public import Undec.Core.Holant.Bridge.ChallengeIntegerMachine
public import Undec.Core.Holant.Complexity.TM2.Run
public import Mathlib.Tactic

/-!
# Parsing the statement's rational-pair envelope

The numerator and denominator of a rational use two different encodings:
the statement brackets two alphabet words, while the integrated product
encoding doubles every bit of its first component. This finite three-stack
TM2 reads the bracketed word backwards and writes the Boolean product word.
The numerator's signed-magnitude representation is retained; its conversion
to the canonical integer code is a separate proved program.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.RationalPairMachine

open Undec.Core.Holant
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Bridge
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
  | denominator
  | numerator
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .denominator, .numerator}
  complete label := by
    cases label <;> simp

abbrev State := Option Alphabet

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
            (.goto fun _ => .denominator))
    | .denominator =>
        .pop .scratch (fun _ value => value)
          (.branch (fun state => decide (state = some .ket))
            (.goto fun _ => .denominator)
            (.branch (fun state => decide (state = some .comma))
              (.push .output (fun _ => true)
                (.goto fun _ => .numerator))
              (.push .output
                (fun state => bitOfAlphabet (state.getD .blank))
                (.goto fun _ => .denominator))))
    | .numerator =>
        .pop .scratch (fun _ value => value)
          (.branch (fun state => decide (state = some .bra))
            (.load (fun _ => none) .halt)
            (.push .output
              (fun state => bitOfAlphabet (state.getD .blank))
              (.push .output (fun _ => false)
                (.goto fun _ => .numerator))))

def wordStacks (input scratch : List Alphabet)
    (output : List Bool) :
    ∀ stack : Stack, List (stackAlphabet stack)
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
      some (cfg .denominator none [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_denominator_ket (state : State)
    (remaining : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .denominator state [] (.ket :: remaining) output) =
    some (cfg .denominator (some .ket) [] remaining output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_denominator_bit (state : State)
    (bit : Bool) (remaining : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .denominator state []
        (.bit bit :: remaining) output) =
    some (cfg .denominator (some (.bit bit)) [] remaining
      (bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, bitOfAlphabet]
  rfl

theorem step_denominator_comma (state : State)
    (remaining : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .denominator state [] (.comma :: remaining) output) =
    some (cfg .numerator (some .comma) [] remaining
      (true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_numerator_bit (state : State)
    (bit : Bool) (remaining : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .numerator state []
        (.bit bit :: remaining) output) =
    some (cfg .numerator (some (.bit bit)) [] remaining
      (false :: bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, bitOfAlphabet]
  rfl

theorem step_numerator_bra (state : State)
    (output : List Bool) :
    machine.step (cfg .numerator state [] [.bra] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Reverse the bracketed input onto scratch. -/
def scan_evalsInTime (state : State)
    (input scratch : List Alphabet) (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state input scratch output)
      (some (cfg .denominator none []
        (input.reverse ++ scratch) output))
      (input.length + 1) := by
  induction input generalizing state scratch with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_scan_nil state scratch output)
  | cons symbol remaining ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .scan state (symbol :: remaining)
              scratch output)
            (some (cfg .scan (some symbol)
              remaining (symbol :: scratch) output)) 1 :=
        evalsToInTime_one machine.step
          (step_scan_cons state symbol remaining scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (cfg .scan state (symbol :: remaining)
            scratch output)
          (cfg .scan (some symbol)
            remaining (symbol :: scratch) output)
          (some (cfg .denominator none []
            (remaining.reverse ++ symbol :: scratch) output))
          firstStep (ih (some symbol) (symbol :: scratch))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Read the reversed denominator bits, then its comma separator. -/
def denominatorBits_evalsInTime
    (state : State) (reversedBits : List Bool)
    (remaining : List Alphabet) (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .denominator state []
        (reversedBits.map Computability.Γ'.bit ++
          .comma :: remaining) output)
      (some (cfg .numerator (some .comma) [] remaining
        (true :: reversedBits.reverse ++ output)))
      (reversedBits.length + 1) := by
  induction reversedBits generalizing state output with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_denominator_comma state remaining output)
  | cons bit bits ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .denominator state []
              (.bit bit ::
                (bits.map Computability.Γ'.bit ++ .comma :: remaining))
              output)
            (some (cfg .denominator (some (.bit bit)) []
              (bits.map Computability.Γ'.bit ++ .comma :: remaining)
              (bit :: output))) 1 :=
        evalsToInTime_one machine.step
          (step_denominator_bit state bit _ output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          (cfg .denominator state []
            (.bit bit ::
              (bits.map Computability.Γ'.bit ++ .comma :: remaining))
            output)
          (cfg .denominator (some (.bit bit)) []
            (bits.map Computability.Γ'.bit ++ .comma :: remaining)
            (bit :: output))
          (some (cfg .numerator (some .comma) [] remaining
            (true :: bits.reverse ++ bit :: output)))
          firstStep (ih (some (.bit bit)) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Read the reversed numerator bits and wrap them as the first component
of a Boolean product. -/
def numeratorBits_evalsInTime
    (state : State) (reversedBits : List Bool)
    (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .numerator state []
        (reversedBits.map Computability.Γ'.bit ++ [.bra]) output)
      (some (Turing.haltList machine
        (productFirstPayload reversedBits.reverse ++ output)))
      (reversedBits.length + 1) := by
  induction reversedBits generalizing state output with
  | nil =>
      simpa [productFirstPayload] using
        evalsToInTime_one machine.step
          (step_numerator_bra state output)
  | cons bit bits ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .numerator state []
              (.bit bit :: (bits.map Computability.Γ'.bit ++ [.bra]))
              output)
            (some (cfg .numerator (some (.bit bit)) []
              (bits.map Computability.Γ'.bit ++ [.bra])
              (false :: bit :: output))) 1 :=
        evalsToInTime_one machine.step
          (step_numerator_bit state bit _ output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          (cfg .numerator state []
            (.bit bit :: (bits.map Computability.Γ'.bit ++ [.bra]))
            output)
          (cfg .numerator (some (.bit bit)) []
            (bits.map Computability.Γ'.bit ++ [.bra])
            (false :: bit :: output))
          (some (Turing.haltList machine
            (productFirstPayload bits.reverse ++
              false :: bit :: output)))
          firstStep
          (ih (some (.bit bit)) (false :: bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          productFirstPayload, productFirstPayload_append,
          List.append_assoc]

/-- The pair parser's exact Boolean output is the integrated product
encoding of the signed-magnitude numerator and natural denominator. -/
def pair_evalsInTime (numerator : ℤ) (denominator : ℕ) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        (encodePair encodeInt encodeNat
          (numerator, denominator)))
      (some (Turing.haltList machine
        ((prodBitEncoding signedMagnitudeBitEncoding
          natBitEncoding).encode
            (numerator, denominator))))
      (2 * (encodePair encodeInt encodeNat
        (numerator, denominator)).length + 1) := by
  let input := encodePair encodeInt encodeNat
    (numerator, denominator)
  let numBits := signedMagnitudeWord numerator
  let denBits := natBitEncoding.encode denominator
  have hinput :
      input.reverse =
        .ket :: denBits.reverse.map Computability.Γ'.bit ++
          .comma :: numBits.reverse.map Computability.Γ'.bit ++ [.bra] := by
    simp [input, numBits, denBits, encodePair,
      encodeNat, ← signedMagnitudeWord_map_bit,
      List.reverse_append, List.map_reverse,
      List.append_assoc]
  have houtput :
      (prodBitEncoding signedMagnitudeBitEncoding
        natBitEncoding).encode
          (numerator, denominator) =
        productFirstPayload numBits ++ true :: denBits := by
    simp [prodBitEncoding_encode,
      productFirstFrame_eq_payload_append,
      numBits, denBits, signedMagnitudeBitEncoding,
      List.append_assoc]
  have scan := scan_evalsInTime none input [] []
  have ket := evalsToInTime_one machine.step
    (step_denominator_ket none
      (denBits.reverse.map Computability.Γ'.bit ++
        .comma :: numBits.reverse.map Computability.Γ'.bit ++ [.bra]) [])
  have den := denominatorBits_evalsInTime
    (some .ket) denBits.reverse
    (numBits.reverse.map Computability.Γ'.bit ++ [.bra]) []
  have num := numeratorBits_evalsInTime
    (some .comma) numBits.reverse (true :: denBits)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step (input.length + 1) 1
      (cfg .scan none input [] [])
      (cfg .denominator none [] input.reverse [])
      (some (cfg .denominator (some .ket) []
        (denBits.reverse.map Computability.Γ'.bit ++
          .comma :: numBits.reverse.map Computability.Γ'.bit ++ [.bra]) []))
      (by simpa using scan)
      (by simpa [hinput] using ket)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step (input.length + 2)
      (denBits.reverse.length + 1)
      (cfg .scan none input [] [])
      (cfg .denominator (some .ket) []
        (denBits.reverse.map Computability.Γ'.bit ++
          .comma :: numBits.reverse.map Computability.Γ'.bit ++ [.bra]) [])
      (some (cfg .numerator (some .comma) []
        (numBits.reverse.map Computability.Γ'.bit ++ [.bra])
        (true :: denBits)))
      (by convert firstTwo using 1; omega)
      (by simpa using den)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (input.length + 2 + (denBits.reverse.length + 1))
      (numBits.reverse.length + 1)
      (cfg .scan none input [] [])
      (cfg .numerator (some .comma) []
        (numBits.reverse.map Computability.Γ'.bit ++ [.bra])
        (true :: denBits))
      (some (Turing.haltList machine
        (productFirstPayload numBits ++ true :: denBits)))
      (by convert firstThree using 1; omega)
      (by simpa using num)
  convert complete using 1 <;>
    simp [initList_eq_cfg, houtput, input,
      numBits, denBits, encodePair, encodeInt_length,
      encodeNat_length, List.length_reverse]; omega

noncomputable def pairPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (encodePair encodeInt encodeNat)
      (prodBitEncoding signedMagnitudeBitEncoding
        natBitEncoding).encode
      (id : ℤ × ℕ → ℤ × ℕ) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
  outputsFun pair := by
    unfold Turing.TM2OutputsInTime
    rcases pair with ⟨numerator, denominator⟩
    convert pair_evalsInTime numerator denominator using 1 <;>
      simp; omega

end Undec.Core.Holant.Bridge.RationalPairMachine
