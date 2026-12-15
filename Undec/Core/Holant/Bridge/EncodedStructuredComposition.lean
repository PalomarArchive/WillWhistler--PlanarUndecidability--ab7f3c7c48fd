module

public import Undec.Core.Holant.Bridge.EncodedQueryComposition
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram
public import Undec.Core.Holant.Bridge.PublicPairUnpacker.Run
public import Undec.Core.Holant.Reduction.StructuredFiniteQueryComposition

/-!
# Structured recovery for public encoded reductions

The public stage machines are compiled into one compatible Boolean currency:
bitized source/result words, framed query lists, and framed answer lists.
The generic structured composition then supplies the complete nested
recovery algorithm for the semantic finite-query composition.
-/

@[expose] public section

namespace Undec.Core.Holant.Reduction.Exact.EncodedFiniteQuery

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {Source Middle Last SourceValue MiddleValue LastValue : Type}
variable {encodeSource : Source → List Alphabet}
variable {encodeSourceValue : SourceValue → List Alphabet}
variable {encodeMiddle : Middle → List Alphabet}
variable {encodeMiddleValue : MiddleValue → List Alphabet}
variable {encodeLast : Last → List Alphabet}
variable {encodeLastValue : LastValue → List Alphabet}
variable {source : Source → SourceValue}
variable {middle : Middle → MiddleValue}
variable {last : Last → LastValue}

/-- The complete composed recovery has a standard polynomial-time program
under Boolean product and framed-list encodings whenever the public stage
words are injective and query words have the ordinary wrapped grammar. -/
noncomputable def comp_structuredRecoveryProgram
    (initial : EncodedFiniteQuery encodeSource encodeSourceValue
      encodeMiddle encodeMiddleValue source middle)
    (second : EncodedFiniteQuery encodeMiddle encodeMiddleValue
      encodeLast encodeLastValue middle last)
    (hinjSource : Function.Injective encodeSource)
    (hinjMiddle : Function.Injective encodeMiddle)
    (hinjLast : Function.Injective encodeLast)
    (hinjSourceValue : Function.Injective encodeSourceValue)
    (hinjMiddleValue : Function.Injective encodeMiddleValue)
    (hinjLastValue : Function.Injective encodeLastValue)
    (hinjMiddleValueList :
      Function.Injective (encodeList encodeMiddleValue))
    (hinjLastValueList :
      Function.Injective (encodeList encodeLastValue))
    (hwrappedMiddle : ∀ value,
      WrappedBracketWord (encodeMiddle value))
    (hwrappedLast : ∀ value,
      WrappedBracketWord (encodeLast value)) :
    Program (Source × List LastValue) SourceValue
      (prodBitEncoding
        (bitizedEncoding encodeSource hinjSource)
        (listBitEncoding
          (bitizedEncoding encodeLastValue hinjLastValue)))
      (bitizedEncoding encodeSourceValue hinjSourceValue) := by
  let sourceBits := bitizedEncoding encodeSource hinjSource
  let middleBits := bitizedEncoding encodeMiddle hinjMiddle
  let lastBits := bitizedEncoding encodeLast hinjLast
  let sourceValueBits :=
    bitizedEncoding encodeSourceValue hinjSourceValue
  let middleValueBits :=
    bitizedEncoding encodeMiddleValue hinjMiddleValue
  let lastValueBits :=
    bitizedEncoding encodeLastValue hinjLastValue
  let firstQueries : Program Source (List Middle)
      sourceBits (listBitEncoding middleBits) :=
    bracketedQueryToFramedProgram
      encodeSource encodeMiddle
      hinjSource hinjMiddle hwrappedMiddle
      initial.queries initial.queriesPolynomialTime
      initial.queryLengthBound
  let secondQueries : Program Middle (List Last)
      middleBits (listBitEncoding lastBits) :=
    bracketedQueryToFramedProgram
      encodeMiddle encodeLast
      hinjMiddle hinjLast hwrappedLast
      second.queries second.queriesPolynomialTime
      second.queryLengthBound
  let firstRecovery :
      Program (Source × List MiddleValue) SourceValue
        (prodBitEncoding sourceBits
          (listBitEncoding middleValueBits))
        sourceValueBits :=
    publicRecoveryProgram
      encodeSource encodeMiddleValue encodeSourceValue
      hinjSource hinjMiddleValue hinjMiddleValueList
      hinjSourceValue
      (fun pair => initial.recover pair.1 pair.2)
      initial.recoveryPolynomialTime
  let secondRecovery :
      Program (Middle × List LastValue) MiddleValue
        (prodBitEncoding middleBits
          (listBitEncoding lastValueBits))
        middleValueBits :=
    publicRecoveryProgram
      encodeMiddle encodeLastValue encodeMiddleValue
      hinjMiddle hinjLastValue hinjLastValueList
      hinjMiddleValue
      (fun pair => second.recover pair.1 pair.2)
      second.recoveryPolynomialTime
  exact structuredComposedRecoveryProgram
    sourceBits middleBits lastBits
    sourceValueBits middleValueBits lastValueBits
    initial.toFiniteQuery second.toFiniteQuery
    firstQueries secondQueries firstRecovery secondRecovery
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

/-- The composed recovery has an exact public-alphabet polynomial-time
machine when the original source word is comma-free and final answer words
have the wrapped bracket grammar. Both conditions hold for the challenge's
Boolean source and algebraic-number answer encodings. -/
theorem comp_recoveryPolynomialTime
    (initial : EncodedFiniteQuery encodeSource encodeSourceValue
      encodeMiddle encodeMiddleValue source middle)
    (second : EncodedFiniteQuery encodeMiddle encodeMiddleValue
      encodeLast encodeLastValue middle last)
    (hinjSource : Function.Injective encodeSource)
    (hinjMiddle : Function.Injective encodeMiddle)
    (hinjLast : Function.Injective encodeLast)
    (hinjSourceValue : Function.Injective encodeSourceValue)
    (hinjMiddleValue : Function.Injective encodeMiddleValue)
    (hinjLastValue : Function.Injective encodeLastValue)
    (hinjMiddleValueList :
      Function.Injective (encodeList encodeMiddleValue))
    (hinjLastValueList :
      Function.Injective (encodeList encodeLastValue))
    (hwrappedMiddle : ∀ value,
      WrappedBracketWord (encodeMiddle value))
    (hwrappedLast : ∀ value,
      WrappedBracketWord (encodeLast value))
    (hwrappedLastValue : ∀ value,
      WrappedBracketWord (encodeLastValue value))
    (hnoCommaSource : ∀ input symbol,
      symbol ∈ encodeSource input → symbol ≠ .comma) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeSource (encodeList encodeLastValue))
        encodeSourceValue
        (fun xy =>
          (second.toFiniteQuery.comp initial.toFiniteQuery).recover
            xy.1 xy.2)) := by
  let sourceBits := bitizedEncoding encodeSource hinjSource
  let lastValueBits :=
    bitizedEncoding encodeLastValue hinjLastValue
  let lastListBits :=
    bitizedEncoding (encodeList encodeLastValue)
      hinjLastValueList
  let sourceValueBits :=
    bitizedEncoding encodeSourceValue hinjSourceValue
  let parser : Program (List LastValue) (List LastValue)
      lastListBits (listBitEncoding lastValueBits) :=
    bitizedStatementListToFramedProgram
      encodeLastValue hinjLastValue hinjLastValueList
      hwrappedLastValue
  let pairParser := parser.mapSecond sourceBits
  have hpairParser (pair : Source × List LastValue) :
      pairParser.run pair = pair := by
    rcases pair with ⟨input, answers⟩
    change (input, parser.run answers) = (input, answers)
    rfl
  have hpairParserFun :
      pairParser.run =
        (id : Source × List LastValue → Source × List LastValue) :=
    funext hpairParser
  have hinput : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeSource (encodeList encodeLastValue))
        (prodBitEncoding sourceBits
          (listBitEncoding lastValueBits)).encode
        (id : Source × List LastValue → Source × List LastValue)) := by
    have hphysical :=
      PublicPairUnpacker.pairPolytimeWitness
        encodeSource (encodeList encodeLastValue)
        hinjSource hinjLastValueList hnoCommaSource
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨hphysical⟩ pairParser.polytime
    rw [hpairParserFun] at h
    simpa [sourceBits, lastListBits,
      Function.comp_def, id] using h
  let composed := comp_structuredRecoveryProgram
    initial second
    hinjSource hinjMiddle hinjLast
    hinjSourceValue hinjMiddleValue hinjLastValue
    hinjMiddleValueList hinjLastValueList
    hwrappedMiddle hwrappedLast
  have hcomposedRun (pair : Source × List LastValue) :
      composed.run pair =
        (second.toFiniteQuery.comp initial.toFiniteQuery).recover
          pair.1 pair.2 := rfl
  have hcomposedFun :
      composed.run =
        (fun xy =>
          (second.toFiniteQuery.comp initial.toFiniteQuery).recover
            xy.1 xy.2) :=
    funext hcomposedRun
  have hbitized : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeSource (encodeList encodeLastValue))
        sourceValueBits.encode
        (fun xy =>
          (second.toFiniteQuery.comp initial.toFiniteQuery).recover
            xy.1 xy.2)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hinput composed.polytime
    rw [hcomposedFun] at h
    simpa [Function.comp_def, id] using h
  simpa [sourceValueBits, Function.comp_def, id] using
    (TM2OutputSize.comp_polytime_witnesses
      hbitized
      ⟨AlphabetDecodeMachine.unbitizeAnyWitness
        encodeSourceValue⟩)

/-- Compose public encoded finite-query reductions with a fully constructed
query machine, recovery machine, and polynomial transcript bounds. -/
def comp
    (initial : EncodedFiniteQuery encodeSource encodeSourceValue
      encodeMiddle encodeMiddleValue source middle)
    (second : EncodedFiniteQuery encodeMiddle encodeMiddleValue
      encodeLast encodeLastValue middle last)
    (hinjSource : Function.Injective encodeSource)
    (hinjMiddle : Function.Injective encodeMiddle)
    (hinjLast : Function.Injective encodeLast)
    (hinjSourceValue : Function.Injective encodeSourceValue)
    (hinjMiddleValue : Function.Injective encodeMiddleValue)
    (hinjLastValue : Function.Injective encodeLastValue)
    (hinjMiddleValueList :
      Function.Injective (encodeList encodeMiddleValue))
    (hinjLastValueList :
      Function.Injective (encodeList encodeLastValue))
    (hwrappedMiddle : ∀ value,
      WrappedBracketWord (encodeMiddle value))
    (hwrappedLast : ∀ value,
      WrappedBracketWord (encodeLast value))
    (hwrappedLastValue : ∀ value,
      WrappedBracketWord (encodeLastValue value))
    (hnoCommaSource : ∀ input symbol,
      symbol ∈ encodeSource input → symbol ≠ .comma) :
    EncodedFiniteQuery encodeSource encodeSourceValue
      encodeLast encodeLastValue source last :=
  compWithRecoveryMachine initial second
    hinjMiddle hinjLast hwrappedMiddle hwrappedLast
    (comp_recoveryPolynomialTime initial second
      hinjSource hinjMiddle hinjLast
      hinjSourceValue hinjMiddleValue hinjLastValue
      hinjMiddleValueList hinjLastValueList
      hwrappedMiddle hwrappedLast hwrappedLastValue
      hnoCommaSource)

end Undec.Core.Holant.Reduction.Exact.EncodedFiniteQuery
