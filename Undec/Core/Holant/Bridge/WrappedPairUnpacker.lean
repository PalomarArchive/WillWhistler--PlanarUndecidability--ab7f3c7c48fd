module

public import Undec.Core.Holant.Bridge.ChallengeListReserializer.Run
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.TM2.OutputSize

/-!
# Reading a pair of wrapped public words

The public pair `[first,second]` differs from the two-element public list
`[,first,second]` by one leading comma. A three-step standard TM2 inserts
that comma after the outer opening bracket. The existing depth-aware
wrapped-list scanner can then parse both entries without inspecting their
interiors. This handles sources whose encodings themselves contain commas.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.WrappedPairUnpacker

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2Run
open Turing

inductive Label
  | removeOpening
  | insertComma
  | restoreOpening
  deriving DecidableEq

instance : Fintype Label where
  elems := {.removeOpening, .insertComma, .restoreOpening}
  complete label := by cases label <;> simp

/-- The input and output are the same finite-alphabet stack. -/
abbrev machine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Alphabet
  Λ := Label
  main := .removeOpening
  σ := Unit
  initialState := ()
  m
    | .removeOpening =>
        .pop () (fun _ _ => ())
          (.goto fun _ => .insertComma)
    | .insertComma =>
        .push () (fun _ => .comma)
          (.goto fun _ => .restoreOpening)
    | .restoreOpening =>
        .push () (fun _ => .bra) .halt

private def cfg (label : Label) (word : List Alphabet) :
    machine.Cfg :=
  ⟨some label, (), fun _ => word⟩

private theorem init_eq_cfg (word : List Alphabet) :
    Turing.initList machine word =
      cfg .removeOpening word := by
  rfl

private theorem remove_step (rest : List Alphabet) :
    machine.step (cfg .removeOpening (.bra :: rest)) =
      some (cfg .insertComma rest) := by
  rfl

private theorem comma_step (rest : List Alphabet) :
    machine.step (cfg .insertComma rest) =
      some (cfg .restoreOpening (.comma :: rest)) := by
  rfl

private theorem opening_step (rest : List Alphabet) :
    machine.step (cfg .restoreOpening (.comma :: rest)) =
      some (Turing.haltList machine (.bra :: .comma :: rest)) := by
  rfl

/-- Exact three-step insertion after the first opening bracket. -/
@[no_expose]
def insert_evalsInTime (rest : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine (.bra :: rest))
      (some (Turing.haltList machine
        (.bra :: .comma :: rest))) 3 := by
  have hfirst := evalsToInTime_one machine.step
    (remove_step rest)
  have hsecond := evalsToInTime_one machine.step
    (comma_step rest)
  have hthird := evalsToInTime_one machine.step
    (opening_step rest)
  have h12 := StateTransition.EvalsToInTime.trans
    machine.step 1 1 _ _ _ hfirst hsecond
  have h123 := StateTransition.EvalsToInTime.trans
    machine.step 2 1 _ _ _ h12 hthird
  simpa [init_eq_cfg] using h123

/-- Both public fields are one wrapped balanced word. -/
def wrapFirst {Source : Type}
    (encodeSource : Source → List Alphabet)
    (hwrapped : ∀ source,
      WrappedBracketWord (encodeSource source))
    (source : Source) : WrappedWord :=
  ⟨encodeSource source, hwrapped source⟩

def wrapSecond {Value : Type}
    (encodeValue : Value → List Alphabet)
    (hwrapped : ∀ value,
      WrappedBracketWord (encodeValue value))
    (value : Value) : WrappedWord :=
  ⟨encodeValue value, hwrapped value⟩

/-- Inserting one comma turns the public pair word into the standard
two-element wrapped-list word, including all internal commas unchanged. -/
theorem pair_to_wrappedList
    {Source Value : Type}
    (encodeSource : Source → List Alphabet)
    (encodeValue : Value → List Alphabet)
    (hsource : ∀ source,
      WrappedBracketWord (encodeSource source))
    (hvalue : ∀ value,
      WrappedBracketWord (encodeValue value))
    (pair : Source × Value) :
    .bra :: .comma ::
      (encodeSource pair.1 ++ .comma ::
        encodeValue pair.2 ++ [.ket]) =
      encodeList Subtype.val
        [wrapFirst encodeSource hsource pair.1,
          wrapSecond encodeValue hvalue pair.2] := by
  simp [encodeList, wrapFirst, wrapSecond,
    List.append_assoc]

/-- A finite machine performs the exact public-pair-to-list conversion. -/
noncomputable def pairToListWitness
    {Source Value : Type}
    (encodeSource : Source → List Alphabet)
    (encodeValue : Value → List Alphabet)
    (hsource : ∀ source,
      WrappedBracketWord (encodeSource source))
    (hvalue : ∀ value,
      WrappedBracketWord (encodeValue value)) :
    Turing.TM2ComputableInPolyTime
      (encodePair encodeSource encodeValue)
      (encodeList Subtype.val)
      (fun pair : Source × Value =>
        [wrapFirst encodeSource hsource pair.1,
          wrapSecond encodeValue hvalue pair.2]) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Alphabet
  time := Polynomial.C 3
  outputsFun pair := by
    unfold Turing.TM2OutputsInTime
    have h := insert_evalsInTime
      (encodeSource pair.1 ++ .comma ::
        encodeValue pair.2 ++ [.ket])
    simpa [encodePair, encodeList, wrapFirst, wrapSecond,
      List.append_assoc] using h

/-- A fixed fallback for the total indexed list selector. Canonical pair
inputs always have a second entry, so this word is never returned there. -/
def emptyWrappedWord : WrappedWord :=
  ⟨[.bra, .ket], ⟨[], BracketWord.empty, rfl⟩⟩

/-- Select the second wrapped element after the depth-aware list scan. -/
noncomputable def secondWrappedProgram :
    Program (List WrappedWord) WrappedWord
      (listBitEncoding wrappedWordBitEncoding)
      wrappedWordBitEncoding :=
  (selectFramedListGetD wrappedWordBitEncoding
      emptyWrappedWord).comp
    ((constant (listBitEncoding wrappedWordBitEncoding)
      natBitEncoding 1).fanout
      (Program.identity
        (listBitEncoding wrappedWordBitEncoding)))

@[simp] theorem secondWrappedProgram_run
    (first second : WrappedWord) :
    secondWrappedProgram.run [first, second] = second := by
  simp [secondWrappedProgram]

/-- Recover the second public field of a pair when both fields are
wrapped, even when the first contains nested commas. -/
theorem secondField_polytime
    {Source Value : Type}
    (encodeSource : Source → List Alphabet)
    (encodeValue : Value → List Alphabet)
    (hinjValue : Function.Injective encodeValue)
    (hsource : ∀ source,
      WrappedBracketWord (encodeSource source))
    (hvalue : ∀ value,
      WrappedBracketWord (encodeValue value)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeSource encodeValue)
      (bitizedEncoding encodeValue hinjValue).encode
      (Prod.snd : Source × Value → Value)) := by
  let wrappedPair : Source × Value → List WrappedWord :=
    fun pair =>
      [wrapFirst encodeSource hsource pair.1,
        wrapSecond encodeValue hvalue pair.2]
  have hscan : Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeSource encodeValue)
      (listBitEncoding wrappedWordBitEncoding).encode
      wrappedPair) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨pairToListWitness encodeSource encodeValue
        hsource hvalue⟩
      ⟨ListReserializer.wrappedListWitness⟩
    simpa [wrappedPair, Function.comp_def, id] using h
  have hselected := TM2OutputSize.comp_polytime_witnesses
    hscan secondWrappedProgram.polytime
  obtain ⟨witness⟩ := hselected
  exact ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun pair := by
      have h := witness.outputsFun pair
      simpa [wrappedPair, Function.comp_def,
        secondWrappedProgram_run,
        wrapSecond, wrappedWordBitEncoding,
        bitizedEncoding_encode] using h
  }⟩

end Undec.Core.Holant.Bridge.WrappedPairUnpacker
