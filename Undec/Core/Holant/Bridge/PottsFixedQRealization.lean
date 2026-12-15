module

public import Undec.Core.Holant.Problem.PlanarPottsQFixedValue
public import Undec.Core.Holant.Bridge.PottsDirectHardness
public import Undec.Core.Holant.Bridge.WrappedPairUnpacker
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton

/-!
# Actual fixed q-state palette realization of a Potts point

The q-state dart expansion uses four actual signatures in one fixed
bipartite palette. Its public code and numeric writer are independent
of q and of the edge weight. A supplied exact presentation must name
that very palette; all field arithmetic stays in its fixed basis.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

set_option maxHeartbeats 1000000

/-- The old numeric printer writes the same public raw code for every
q-state presentation: the field, palette, and plane certificate add
no symbols to an instance word. -/
theorem qDartExpansionPlaneInput_polytime
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = qFixedPalette q v) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (planeInputBitEncoding P).encode
      (qDartExpansionPlaneInput P v hpalette)) := by
  obtain ⟨machine⟩ :=
    pottsDirectPlaneInput_polytime_of_tablesMachine
      pottsDirectTablesMachine
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun input := by
      have hword :
          (planeInputBitEncoding P).encode
              (qDartExpansionPlaneInput P v hpalette input) =
            (planeInputBitEncoding rationalPottsPresentation).encode
              (dartExpansionPlaneInput input) := rfl
      simpa [hword] using machine.outputsFun input
  }⟩

/-- One official statement query list, with its exact plane
certificate, is printed in polynomial time. -/
theorem qDartExpansionQuery_polytime
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = qFixedPalette q v) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (encodeList (encodePlaneInput P))
      (fun input : PlanarPottsInput =>
        [qDartExpansionPlaneInput P v hpalette input])) := by
  have hplane := qDartExpansionPlaneInput_polytime
    P v hpalette
  have hsingle : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (listBitEncoding (planeInputBitEncoding P)).encode
      (fun input : PlanarPottsInput =>
        [qDartExpansionPlaneInput P v hpalette input])) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hplane (singletonFramedList (planeInputBitEncoding P)).polytime
    simpa [Function.comp_def] using h
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hsingle (framedListToStatementPolynomialTime
      (planeInputBitEncoding P) (encodePlaneInput P)
      (fun _ => rfl))
  simpa [Function.comp_def] using hpublic

/-- The public query is identical, as a word, to the checked
three-state dart expansion; its quadratic source bound therefore
applies to every fixed q and v. -/
theorem qDartExpansionQuery_lengthBound
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = qFixedPalette q v) :
    ∃ bound : Polynomial ℕ,
      ∀ input : PlanarPottsInput,
        (encodeList (encodePlaneInput P)
          [qDartExpansionPlaneInput P v hpalette input]).length ≤
          bound.eval (encodePlanarPottsInput input).length := by
  obtain ⟨bound, hbound⟩ := pottsDirect_query_polynomialBound
  refine ⟨bound, ?_⟩
  intro input
  have hword : encodePlaneInput P
      (qDartExpansionPlaneInput P v hpalette input) =
        encodePlaneInput rationalPottsPresentation
          (dartExpansionPlaneInput input) := rfl
  have h := hbound input
  rw [encodeList_length_cons]
  rw [encodeList_length_cons] at h
  rw [hword]
  exact h

/-- Select the first exact field answer from a Boolean framed list;
the default zero makes recovery total on malformed or empty lists. -/
noncomputable def qPottsFirstAnswerProgram
    {q : ℕ} (P : Presentation q) :
    Program (List P.K) P.K
      (listBitEncoding (valueBitEncoding P))
      (valueBitEncoding P) :=
  (selectFramedListGetD (valueBitEncoding P) (0 : P.K)).comp
    ((constant (listBitEncoding (valueBitEncoding P))
      natBitEncoding 0).fanout
      (Program.identity (listBitEncoding (valueBitEncoding P))))

@[simp] theorem qPottsFirstAnswerProgram_run
    {q : ℕ} (P : Presentation q) (answers : List P.K) :
    (qPottsFirstAnswerProgram P).run answers =
      answers[0]?.getD 0 := by
  simp [qPottsFirstAnswerProgram]

/-- Public `[map,answer-list]` recovery reads the second wrapped
field, parses exact field entries, and emits the first answer's
official value word. Nested commas in both fields are permitted. -/
theorem qPottsFirstAnswer_publicPolytime
    {q : ℕ} (P : Presentation q) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput
        (encodeList (encodeValue P)))
      (encodeValue P)
      (fun pair : PlanarPottsInput × List P.K =>
        pair.2[0]?.getD 0)) := by
  let listBits := answerListBitEncoding P
  let valueBits := valueBitEncoding P
  let parse : Program (List P.K) (List P.K)
      listBits (listBitEncoding valueBits) :=
    bitizedStatementListToFramedProgram
      (encodeValue P) (encodeValue_injective P)
      (encodeValueList_injective P) (wrapped_encodeValue P)
  have hwrappedAnswers (answers : List P.K) :
      WrappedBracketWord (encodeList (encodeValue P) answers) := by
    apply wrapped_encodeList
    intro value _
    exact (wrapped_encodeValue P value).bracketWord
  have hsecond := WrappedPairUnpacker.secondField_polytime
    encodePlanarPottsInput (encodeList (encodeValue P))
    (encodeValueList_injective P)
    wrapped_encodePlanarPottsInput hwrappedAnswers
  have hcanonical := TM2OutputSize.comp_polytime_witnesses
    hsecond ((qPottsFirstAnswerProgram P).comp parse).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcanonical
      ⟨AlphabetDecodeMachine.unbitizeAnyWitness (encodeValue P)⟩
  have hparse : parse.run = (id : List P.K → List P.K) := rfl
  simpa [Function.comp_def, hparse,
    qPottsFirstAnswerProgram_run, valueBits, listBits]
    using hpublic

/-- One actual query over the fixed q-state palette has exactly the
fixed-q Potts point value. Recovery reads its unique field answer. -/
noncomputable def qPottsPointToHolantFiniteQuery
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = qFixedPalette q v) :
    FiniteQuery (planarPottsQPointValue P.K q v)
      (planarHolantTarget P) where
  queries input := [qDartExpansionPlaneInput P v hpalette input]
  recover _ answers := answers[0]?.getD 0
  correct input := by
    change (holant P.palette
      (qDartExpansionPlaneInput P v hpalette input).val) =
        planarPottsQPointValue P.K q v input
    exact qDartExpansionPlaneInput_value P v hpalette input

/-- The realization has complete public TM2 machines and source-paid
query and answer bounds. The exact palette equation is a visible
hypothesis, so this does not silently adjoin signatures to P. -/
noncomputable def qPottsPointToHolantEncoded
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = qFixedPalette q v) :
    EncodedFiniteQuery
      encodePlanarPottsInput (encodeValue P)
      (encodePlaneInput P) (encodeValue P)
      (planarPottsQPointValue P.K q v)
      (planarHolantTarget P) where
  toFiniteQuery := qPottsPointToHolantFiniteQuery P v hpalette
  queriesPolynomialTime := by
    simpa only [qPottsPointToHolantFiniteQuery] using
      qDartExpansionQuery_polytime P v hpalette
  recoveryPolynomialTime := by
    simpa only [qPottsPointToHolantFiniteQuery] using
      qPottsFirstAnswer_publicPolytime P
  queryLengthBound := by
    simpa only [qPottsPointToHolantFiniteQuery] using
      qDartExpansionQuery_lengthBound P v hpalette
  responseLengthBound := by
    obtain ⟨bound, hbound⟩ :=
      qDartExpansionQuery_lengthBound P v hpalette
    refine ⟨Polynomial.C P.responseFactor * bound, ?_⟩
    intro input
    let query := qDartExpansionPlaneInput P v hpalette input
    have hresponse := P.responseList_length_le [query]
    have hquery := hbound input
    change (encodeList (encodeValue P)
        (([query] : List (PlaneInput P)).map
          (planarHolantTarget P))).length ≤ _
    calc
      _ ≤ P.responseFactor *
          (encodeList (encodePlaneInput P) [query]).length :=
        hresponse
      _ ≤ P.responseFactor *
          bound.eval (encodePlanarPottsInput input).length :=
        Nat.mul_le_mul_left _ hquery
      _ = _ := by simp

end Undec.Core.Holant.Bridge
