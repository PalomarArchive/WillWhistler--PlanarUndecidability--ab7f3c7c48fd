module

public import Undec.Core.Holant.Bridge.WrappedPairUnpacker

/-!
# First field of a pair of wrapped public words

The depth-aware pair scanner already returns a two-element framed list.
Selecting its first element is a standard polynomial-time TM2 even when
both public fields contain internal commas.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.WrappedPairUnpacker

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Select the first wrapped field from a framed pair. -/
noncomputable def firstWrappedProgram :
    Program (List WrappedWord) WrappedWord
      (listBitEncoding wrappedWordBitEncoding)
      wrappedWordBitEncoding :=
  (selectFramedListGetD wrappedWordBitEncoding
      emptyWrappedWord).comp
    ((constant (listBitEncoding wrappedWordBitEncoding)
      natBitEncoding 0).fanout
      (Program.identity
        (listBitEncoding wrappedWordBitEncoding)))

@[simp] theorem firstWrappedProgram_run
    (first second : WrappedWord) :
    firstWrappedProgram.run [first, second] = first := by
  simp [firstWrappedProgram]

/-- Recover the first field when both public fields are wrapped. -/
theorem firstField_polytime
    {Source Value : Type}
    (encodeSource : Source → List Alphabet)
    (encodeValue : Value → List Alphabet)
    (hinjSource : Function.Injective encodeSource)
    (hsource : ∀ source,
      WrappedBracketWord (encodeSource source))
    (hvalue : ∀ value,
      WrappedBracketWord (encodeValue value)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeSource encodeValue)
      (bitizedEncoding encodeSource hinjSource).encode
      (Prod.fst : Source × Value → Source)) := by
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
    hscan firstWrappedProgram.polytime
  obtain ⟨witness⟩ := hselected
  exact ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun pair := by
      have h := witness.outputsFun pair
      simpa [wrappedPair, Function.comp_def,
        firstWrappedProgram_run,
        wrapFirst, wrappedWordBitEncoding,
        bitizedEncoding_encode] using h
  }⟩

/-- Parse both wrapped public fields as one Boolean product. This is
useful when subsequent recovery needs the source and the answer, and
works with arbitrarily nested commas in either field. -/
theorem bothFields_polytime
    {Source Value : Type}
    (encodeSource : Source → List Alphabet)
    (encodeValue : Value → List Alphabet)
    (hinjSource : Function.Injective encodeSource)
    (hinjValue : Function.Injective encodeValue)
    (hsource : ∀ source,
      WrappedBracketWord (encodeSource source))
    (hvalue : ∀ value,
      WrappedBracketWord (encodeValue value)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeSource encodeValue)
      (prodBitEncoding
        (bitizedEncoding encodeSource hinjSource)
        (bitizedEncoding encodeValue hinjValue)).encode
      (id : Source × Value → Source × Value)) := by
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
  let selectBoth :=
    firstWrappedProgram.fanout secondWrappedProgram
  have hselected := TM2OutputSize.comp_polytime_witnesses
    hscan selectBoth.polytime
  let witness := Classical.choice hselected
  refine ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun pair := ?_
  }⟩
  have hpair : selectBoth.run (wrappedPair pair) =
      (wrapFirst encodeSource hsource pair.1,
        wrapSecond encodeValue hvalue pair.2) := by
    simp [selectBoth, wrappedPair]
  have h := witness.outputsFun pair
  simp only [Function.comp_def] at h
  rw [hpair] at h
  simpa [prodBitEncoding_encode, bitizedEncoding_encode,
    wrappedWordBitEncoding, wrapFirst, wrapSecond] using h

end Undec.Core.Holant.Bridge.WrappedPairUnpacker
