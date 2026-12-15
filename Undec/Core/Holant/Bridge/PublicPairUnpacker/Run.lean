module

public import Undec.Core.Holant.Bridge.PublicPairUnpacker.Local
public import Undec.Core.Holant.Statement.EncodingSize
public import Mathlib.Tactic

/-!
# Exact and bounded run of the public pair unpacker
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.PublicPairUnpacker

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Turing

def first_evalsInTime
    (state : State) (first : List Alphabet)
    (hnoComma : ∀ symbol ∈ first, symbol ≠ .comma)
    (remaining scratchFirst scratchSecond : List Alphabet)
    (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .first state
        (first ++ .comma :: remaining)
        scratchFirst scratchSecond output)
      (some (cfg .second (some .comma)
        remaining (first.reverse ++ scratchFirst)
        scratchSecond output))
      (first.length + 1) := by
  induction first generalizing state scratchFirst with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_first_comma state remaining
          scratchFirst scratchSecond output)
  | cons symbol tail ih =>
      have hsymbol : symbol ≠ .comma :=
        hnoComma symbol (by simp)
      have htail : ∀ value ∈ tail, value ≠ .comma := by
        intro value hvalue
        exact hnoComma value (by simp [hvalue])
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .first state
              (symbol :: (tail ++ .comma :: remaining))
              scratchFirst scratchSecond output)
            (some (cfg .first (some symbol)
              (tail ++ .comma :: remaining)
              (symbol :: scratchFirst) scratchSecond output)) 1 :=
        evalsToInTime_one machine.step
          (step_first_cons state symbol hsymbol _
            scratchFirst scratchSecond output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (tail.length + 1)
          (cfg .first state
            (symbol :: (tail ++ .comma :: remaining))
            scratchFirst scratchSecond output)
          (cfg .first (some symbol)
            (tail ++ .comma :: remaining)
            (symbol :: scratchFirst) scratchSecond output)
          (some (cfg .second (some .comma) remaining
            (tail.reverse ++ symbol :: scratchFirst)
            scratchSecond output))
          firstStep (ih (some symbol) htail
            (symbol :: scratchFirst))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

def second_evalsInTime
    (state : State) (word scratchFirst scratchSecond : List Alphabet)
    (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .second state word scratchFirst scratchSecond output)
      (some (cfg .skipOuterKet none []
        scratchFirst (word.reverse ++ scratchSecond) output))
      (word.length + 1) := by
  induction word generalizing state scratchSecond with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_second_nil state scratchFirst scratchSecond output)
  | cons symbol tail ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .second state (symbol :: tail)
              scratchFirst scratchSecond output)
            (some (cfg .second (some symbol) tail
              scratchFirst (symbol :: scratchSecond) output)) 1 :=
        evalsToInTime_one machine.step
          (step_second_cons state symbol tail
            scratchFirst scratchSecond output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (tail.length + 1)
          (cfg .second state (symbol :: tail)
            scratchFirst scratchSecond output)
          (cfg .second (some symbol) tail
            scratchFirst (symbol :: scratchSecond) output)
          (some (cfg .skipOuterKet none []
            scratchFirst (tail.reverse ++ symbol :: scratchSecond)
            output))
          firstStep (ih (some symbol) (symbol :: scratchSecond))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

def emitSecond_evalsInTime
    (state : State) (reversed scratchFirst : List Alphabet)
    (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emitSecond state [] scratchFirst reversed output)
      (some (cfg .delimiter none [] scratchFirst []
        (encodeAlphabetWord reversed.reverse ++ output)))
      (reversed.length + 1) := by
  induction reversed generalizing state output with
  | nil =>
      simpa [encodeAlphabetWord] using
        evalsToInTime_one machine.step
          (step_emitSecond_nil state scratchFirst output)
  | cons symbol tail ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .emitSecond state [] scratchFirst
              (symbol :: tail) output)
            (some (cfg .emitSecond (some symbol) []
              scratchFirst tail
              (encodeAlphabetSymbol symbol ++ output))) 1 :=
        evalsToInTime_one machine.step
          (step_emitSecond_cons state symbol tail scratchFirst output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (tail.length + 1)
          (cfg .emitSecond state [] scratchFirst
            (symbol :: tail) output)
          (cfg .emitSecond (some symbol) [] scratchFirst tail
            (encodeAlphabetSymbol symbol ++ output))
          (some (cfg .delimiter none [] scratchFirst []
            (encodeAlphabetWord tail.reverse ++
              (encodeAlphabetSymbol symbol ++ output))))
          firstStep (ih (some symbol)
            (encodeAlphabetSymbol symbol ++ output))
      convert complete using 1 <;>
        simp [encodeAlphabetWord, List.reverse_cons,
          List.flatMap_append, List.append_assoc]

def emitFirst_evalsInTime
    (state : State) (reversed : List Alphabet)
    (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emitFirst state [] reversed [] output)
      (some (Turing.haltList machine
        (productFirstPayload
          (encodeAlphabetWord reversed.reverse) ++ output)))
      (reversed.length + 1) := by
  induction reversed generalizing state output with
  | nil =>
      simpa [encodeAlphabetWord, productFirstPayload] using
        evalsToInTime_one machine.step
          (step_emitFirst_nil state output)
  | cons symbol tail ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .emitFirst state [] (symbol :: tail) [] output)
            (some (cfg .emitFirst (some symbol)
              [] tail []
              (productFirstPayload
                (encodeAlphabetSymbol symbol) ++ output))) 1 :=
        evalsToInTime_one machine.step
          (step_emitFirst_cons state symbol tail output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (tail.length + 1)
          (cfg .emitFirst state [] (symbol :: tail) [] output)
          (cfg .emitFirst (some symbol) [] tail []
            (productFirstPayload
              (encodeAlphabetSymbol symbol) ++ output))
          (some (Turing.haltList machine
            (productFirstPayload
                (encodeAlphabetWord tail.reverse) ++
              (productFirstPayload
                (encodeAlphabetSymbol symbol) ++ output))))
          firstStep (ih (some symbol)
            (productFirstPayload
              (encodeAlphabetSymbol symbol) ++ output))
      convert complete using 1 <;>
        simp [encodeAlphabetWord, List.reverse_cons,
          List.flatMap_append, productFirstPayload_append,
          List.append_assoc]

/-- The complete machine converts a public pair with comma-free first
payload into the product of its bitized payloads. The second payload is
unrestricted. -/
def pair_evalsInTime
    (first second : List Alphabet)
    (hnoComma : ∀ symbol ∈ first, symbol ≠ .comma) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        (encodePair id id (first, second)))
      (some (Turing.haltList machine
        ((prodBitEncoding alphabetWordBitEncoding
          alphabetWordBitEncoding).encode
            (first, second))))
      (2 * (encodePair id id (first, second)).length + 2) := by
  have hstart :
      StateTransition.EvalsToInTime machine.step
        (Turing.initList machine
          (encodePair id id (first, second)))
        (some (cfg .first (some .bra)
          (first ++ .comma :: (second ++ [.ket]))
          [] [] [])) 1 := by
    convert evalsToInTime_one machine.step
      (step_start none
        (first ++ .comma :: (second ++ [.ket])) [] [] []) using 1 <;>
      simp [initList_eq_cfg, encodePair, List.append_assoc]
  have hfirst :
      StateTransition.EvalsToInTime machine.step
        (cfg .first (some .bra)
          (first ++ .comma :: (second ++ [.ket])) [] [] [])
        (some (cfg .second (some .comma)
          (second ++ [.ket]) first.reverse [] []))
        (first.length + 1) := by
    simpa using first_evalsInTime (some .bra)
      first hnoComma (second ++ [.ket]) [] [] []
  have hsecond :
      StateTransition.EvalsToInTime machine.step
        (cfg .second (some .comma)
          (second ++ [.ket]) first.reverse [] [])
        (some (cfg .skipOuterKet none []
          first.reverse
          ((second ++ [Computability.Γ'.ket]).reverse ++ []) []))
        ((second ++ [Computability.Γ'.ket]).length + 1) :=
    second_evalsInTime (some .comma)
      (second ++ [.ket]) first.reverse [] []
  have hskip :
      StateTransition.EvalsToInTime machine.step
        (cfg .skipOuterKet none []
          first.reverse
          ((second ++ [Computability.Γ'.ket]).reverse ++ []) [])
        (some (cfg .emitSecond (some .ket)
          [] first.reverse second.reverse [])) 1 := by
    convert evalsToInTime_one machine.step
      (step_skip_outerKet none second.reverse first.reverse []) using 1 <;>
      simp [List.reverse_append]
  have hemitSecond :
      StateTransition.EvalsToInTime machine.step
        (cfg .emitSecond (some .ket)
          [] first.reverse second.reverse [])
        (some (cfg .delimiter none []
          first.reverse [] (encodeAlphabetWord second)))
        (second.length + 1) := by
    simpa using emitSecond_evalsInTime
      (some .ket) second.reverse first.reverse []
  have hdelimiter :
      StateTransition.EvalsToInTime machine.step
        (cfg .delimiter none []
          first.reverse [] (encodeAlphabetWord second))
        (some (cfg .emitFirst none []
          first.reverse []
          (true :: encodeAlphabetWord second))) 1 :=
    evalsToInTime_one machine.step
      (step_delimiter none first.reverse
        (encodeAlphabetWord second))
  have hemitFirst :
      StateTransition.EvalsToInTime machine.step
        (cfg .emitFirst none []
          first.reverse []
          (true :: encodeAlphabetWord second))
        (some (Turing.haltList machine
          (productFirstPayload
            (encodeAlphabetWord first) ++
            true :: encodeAlphabetWord second)))
        (first.length + 1) := by
    simpa using emitFirst_evalsInTime
      none first.reverse
      (true :: encodeAlphabetWord second)
  have h12 := StateTransition.EvalsToInTime.trans
    machine.step _ _ _ _ _ hstart hfirst
  have h123 := StateTransition.EvalsToInTime.trans
    machine.step _ _ _ _ _ h12 hsecond
  have h1234 := StateTransition.EvalsToInTime.trans
    machine.step _ _ _ _ _ h123 hskip
  have h12345 := StateTransition.EvalsToInTime.trans
    machine.step _ _ _ _ _ h1234 hemitSecond
  have h123456 := StateTransition.EvalsToInTime.trans
    machine.step _ _ _ _ _ h12345 hdelimiter
  have complete := StateTransition.EvalsToInTime.trans
    machine.step _ _ _ _ _ h123456 hemitFirst
  convert complete using 1 <;>
    simp [prodBitEncoding_encode,
      alphabetWordBitEncoding,
      productFirstFrame_eq_payload_append,
      encodePair_length, List.append_assoc] <;>
    omega

/-- Machine-certified public-pair conversion for any injectively encoded
source with no comma symbols and any injectively encoded second payload. -/
noncomputable def pairPolytimeWitness
    {Source Value : Type}
    (encodeSource : Source → List Alphabet)
    (encodeValue : Value → List Alphabet)
    (hinjSource : Function.Injective encodeSource)
    (hinjValue : Function.Injective encodeValue)
    (hnoComma : ∀ source symbol,
      symbol ∈ encodeSource source → symbol ≠ .comma) :
    Turing.TM2ComputableInPolyTime
      (encodePair encodeSource encodeValue)
      (prodBitEncoding
        (bitizedEncoding encodeSource hinjSource)
        (bitizedEncoding encodeValue hinjValue)).encode
      (id : Source × Value → Source × Value) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 + Polynomial.C 2 * Polynomial.X
  outputsFun pair := by
    unfold Turing.TM2OutputsInTime
    convert pair_evalsInTime
      (encodeSource pair.1) (encodeValue pair.2)
      (hnoComma pair.1) using 1 <;>
      simp [bitizedEncoding_encode,
        prodBitEncoding_encode, encodePair_length,
        encodePair, alphabetWordBitEncoding] <;>
      omega

end Undec.Core.Holant.Bridge.PublicPairUnpacker
