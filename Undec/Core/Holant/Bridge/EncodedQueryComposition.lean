module

public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Reduction.EncodedFiniteQuery
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.PolynomialBound

/-!
# Machine-certified composition of finite-query generators

Each stage computes a public bracketed query list. For encodings with one
balanced outer bracket pair, the generic scanner converts the first list to
Boolean frames. A structured map runs the second query generator on each
entry and a structured flatten joins the resulting lists. The final scanner
restores the exact public bracketed list word. Polynomial bounds are
derived from the two stage transcript certificates.

The answer-splitting and nested recovery machine is a distinct obligation.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

/-- One public-bracketed query generator can be used as a structured
Boolean-framed list program. -/
noncomputable def bracketedQueryToFramedProgram
    {Middle Last : Type}
    (encodeMiddle : Middle → List Alphabet)
    (encodeLast : Last → List Alphabet)
    (hinjMiddle : Function.Injective encodeMiddle)
    (hinjLast : Function.Injective encodeLast)
    (hwrappedLast : ∀ value,
      WrappedBracketWord (encodeLast value))
    (queries : Middle → List Last)
    (queryMachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        encodeMiddle (encodeList encodeLast) queries))
    (queryBound : ∃ bound : Polynomial ℕ, ∀ input,
      (encodeList encodeLast (queries input)).length ≤
        bound.eval (encodeMiddle input).length) :
    Program Middle (List Last)
      (bitizedEncoding encodeMiddle hinjMiddle)
      (listBitEncoding (bitizedEncoding encodeLast hinjLast)) := by
  let middleBits := bitizedEncoding encodeMiddle hinjMiddle
  let lastBits := bitizedEncoding encodeLast hinjLast
  let bound := Classical.choose queryBound
  have hbound := Classical.choose_spec queryBound
  have hmiddle (input : Middle) :
      (encodeMiddle input).length ≤
        Polynomial.X.eval (middleBits.encode input).length := by
    simp [middleBits, bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  have hraw : Nonempty
      (Turing.TM2ComputableInPolyTime
        middleBits.encode (encodeList encodeLast) queries) := by
    simpa [Function.comp_def, id] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          encodeMiddle hinjMiddle⟩
        queryMachine Polynomial.X hmiddle)
  have hrawBound (input : Middle) :
      (encodeList encodeLast (queries input)).length ≤
        bound.eval (middleBits.encode input).length :=
    (hbound input).trans
      ((polynomial_eval_mono bound) (by simpa using hmiddle input))
  have hframed : Nonempty
      (Turing.TM2ComputableInPolyTime
        middleBits.encode (listBitEncoding lastBits).encode
        queries) := by
    simpa [Function.comp_def, id, lastBits] using
      (tm2Polytime_comp_of_output_length
        hraw
        (statementWrappedListToFramedPolynomialTime
          encodeLast hinjLast hwrappedLast)
        bound hrawBound)
  refine {
    run := queries
    outputSize := ?_
    polytime := hframed
  }
  apply PolynomialOutputSize.of_polynomial_bound
    (Polynomial.C 6 * bound)
  intro input
  have hsize := bitizedList_size_le_six_encodeList_length
    encodeLast hinjLast (queries input)
  change (listBitEncoding lastBits).size (queries input) ≤
    (Polynomial.C 6 * bound).eval (middleBits.size input)
  calc
    (listBitEncoding lastBits).size (queries input) ≤
        6 * (encodeList encodeLast (queries input)).length := hsize
    _ ≤ 6 * bound.eval (middleBits.size input) :=
      Nat.mul_le_mul_left 6 (hrawBound input)
    _ = (Polynomial.C 6 * bound).eval
        (middleBits.size input) := by simp
  exact le_rfl

end Undec.Core.Holant.Bridge

namespace Undec.Core.Holant.Reduction.Exact.EncodedFiniteQuery

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Bridge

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

/-- The composed query generator has a standard polynomial-time TM2
program when intermediate and final query words have the ordinary wrapped
bracket grammar. -/
theorem comp_queriesPolynomialTime
    (initial : EncodedFiniteQuery encodeSource encodeSourceValue
      encodeMiddle encodeMiddleValue source middle)
    (second : EncodedFiniteQuery encodeMiddle encodeMiddleValue
      encodeLast encodeLastValue middle last)
    (hinjMiddle : Function.Injective encodeMiddle)
    (hinjLast : Function.Injective encodeLast)
    (hwrappedMiddle : ∀ value,
      WrappedBracketWord (encodeMiddle value))
    (hwrappedLast : ∀ value,
      WrappedBracketWord (encodeLast value)) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        encodeSource (encodeList encodeLast)
        (fun input =>
          (second.toFiniteQuery.comp initial.toFiniteQuery).queries
            input)) := by
  let middleBits := bitizedEncoding encodeMiddle hinjMiddle
  let lastBits := bitizedEncoding encodeLast hinjLast
  let client : Program Middle (List Last)
      middleBits (listBitEncoding lastBits) :=
    bracketedQueryToFramedProgram
      encodeMiddle encodeLast hinjMiddle hinjLast
      hwrappedLast second.queries second.queriesPolynomialTime
      second.queryLengthBound
  let body : Program (List Middle) (List Last)
      (listBitEncoding middleBits)
      (listBitEncoding lastBits) :=
    (flattenFramedList lastBits).comp
      (mapFramedList client)
  have hbody (queries : List Middle) :
      body.run queries = queries.flatMap second.queries := by
    change (queries.map client.run).flatten =
      queries.flatMap second.queries
    change (queries.map second.queries).flatten =
      queries.flatMap second.queries
    rfl
  obtain ⟨firstBound, hfirstBound⟩ := initial.queryLengthBound
  have hfirst : Nonempty
      (Turing.TM2ComputableInPolyTime encodeSource
        (listBitEncoding middleBits).encode initial.queries) := by
    simpa [middleBits, Function.comp_def, id] using
      (tm2Polytime_comp_of_output_length
        initial.queriesPolynomialTime
        (statementWrappedListToFramedPolynomialTime
          encodeMiddle hinjMiddle hwrappedMiddle)
        firstBound hfirstBound)
  have hfirstFramedBound (input : Source) :
      ((listBitEncoding middleBits).encode
        (initial.queries input)).length ≤
      (Polynomial.C 6 * firstBound).eval
        (encodeSource input).length := by
    have hsize := bitizedList_size_le_six_encodeList_length
      encodeMiddle hinjMiddle (initial.queries input)
    calc
      ((listBitEncoding middleBits).encode
          (initial.queries input)).length =
          (listBitEncoding middleBits).size
            (initial.queries input) := rfl
      _ ≤ 6 *
          (encodeList encodeMiddle (initial.queries input)).length :=
        hsize
      _ ≤ 6 * firstBound.eval (encodeSource input).length :=
        Nat.mul_le_mul_left 6 (hfirstBound input)
      _ = (Polynomial.C 6 * firstBound).eval
          (encodeSource input).length := by simp
    exact le_rfl
  have hframed : Nonempty
      (Turing.TM2ComputableInPolyTime encodeSource
        (listBitEncoding lastBits).encode
        (fun input =>
          (initial.queries input).flatMap second.queries)) := by
    have h := tm2Polytime_comp_of_output_length
      hfirst body.polytime
      (Polynomial.C 6 * firstBound) hfirstFramedBound
    simpa [Function.comp_def, hbody] using h
  obtain ⟨flatBound, hflatBound⟩ :=
    comp_queryLengthBound initial second
  have hlastFramedBound (input : Source) :
      ((listBitEncoding lastBits).encode
        ((initial.queries input).flatMap second.queries)).length ≤
      (Polynomial.C 6 * flatBound).eval
        (encodeSource input).length := by
    have hsize := bitizedList_size_le_six_encodeList_length
      encodeLast hinjLast
        ((initial.queries input).flatMap second.queries)
    calc
      ((listBitEncoding lastBits).encode
          ((initial.queries input).flatMap second.queries)).length =
          (listBitEncoding lastBits).size
            ((initial.queries input).flatMap second.queries) := rfl
      _ ≤ 6 *
          (encodeList encodeLast
            ((initial.queries input).flatMap second.queries)).length :=
        hsize
      _ ≤ 6 * flatBound.eval (encodeSource input).length :=
        Nat.mul_le_mul_left 6 (hflatBound input)
      _ = (Polynomial.C 6 * flatBound).eval
          (encodeSource input).length := by simp
    exact le_rfl
  simpa [Function.comp_def, id, FiniteQuery.comp_queries] using
    (tm2Polytime_comp_of_output_length
      hframed
      (framedListToStatementPolynomialTime
        lastBits encodeLast (fun value => rfl))
      (Polynomial.C 6 * flatBound) hlastFramedBound)

/-- Composition now needs only the machine for regrouping and recovering
the final answer transcript. The complete query machine and both polynomial
transcript bounds are supplied by the library. -/
def compWithRecoveryMachine
    (initial : EncodedFiniteQuery encodeSource encodeSourceValue
      encodeMiddle encodeMiddleValue source middle)
    (second : EncodedFiniteQuery encodeMiddle encodeMiddleValue
      encodeLast encodeLastValue middle last)
    (hinjMiddle : Function.Injective encodeMiddle)
    (hinjLast : Function.Injective encodeLast)
    (hwrappedMiddle : ∀ value,
      WrappedBracketWord (encodeMiddle value))
    (hwrappedLast : ∀ value,
      WrappedBracketWord (encodeLast value))
    (recoveryMachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeSource (encodeList encodeLastValue))
        encodeSourceValue
        (fun xy =>
          (second.toFiniteQuery.comp initial.toFiniteQuery).recover
            xy.1 xy.2))) :
    EncodedFiniteQuery encodeSource encodeSourceValue
      encodeLast encodeLastValue source last :=
  compWithMachines initial second
    (comp_queriesPolynomialTime initial second
      hinjMiddle hinjLast hwrappedMiddle hwrappedLast)
    recoveryMachine

end Undec.Core.Holant.Reduction.Exact.EncodedFiniteQuery
