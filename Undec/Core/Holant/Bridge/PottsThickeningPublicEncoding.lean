module

public import Undec.Core.Holant.Bridge.PottsThickeningStructuredReduction
public import Undec.Core.Holant.Bridge.WrappedPairFirst
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram
public import Undec.Core.Holant.Bridge.ChallengeValueMachine
public import Undec.Core.Holant.Bridge.ChallengeNaturalMachine
public import Undec.Core.Holant.Reduction.EncodedFiniteQuery
public import Mathlib.Tactic

/-!
# Public-word recovery for fixed-scalar Potts interpolation

The structured reduction uses Boolean framed coordinate values. The
challenge's public reduction interface instead supplies one wrapped
map word and one wrapped list of exact field values. A depth-aware
pair scanner, wrapped-list parser, and fixed-presentation coordinate
transcoder connect those physical encodings.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

variable {d : ℕ} (P : Presentation d)

/-- The exact recovery program after entrywise conversion from the
public exact-value encoding to canonical field coordinates. -/
noncomputable def pottsThickeningPublicRecoveryBitProgram
    (v : P.K) :
    Program (PlanarPottsInput × List P.K) ℕ
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding (valueBitEncoding P)))
      natBitEncoding := by
  let answers := mapFramedList
    (presentationValueEncodingAdapters P).toCoordinatesProgram
  let convert := (Program.identity pottsInputBitEncoding).parallel answers
  exact (pottsThickeningPublicRecoveryProgram P v).comp convert

@[simp] theorem pottsThickeningPublicRecoveryBitProgram_run
    (v : P.K) (input : PlanarPottsInput) (answers : List P.K) :
    (pottsThickeningPublicRecoveryBitProgram P v).run
      (input, answers) =
        (pottsThickeningPublicRecoveryProgram P v).run
          (input, answers) := by
  simp [pottsThickeningPublicRecoveryBitProgram,
    ValueEncodingAdapters.toCoordinatesProgram]

/-- The complete official `[map,answer-list]` word is parsed and
recovered by a standard polynomial-time TM2, with output `encodeNat`.
Both fields may contain nested commas. -/
theorem pottsThickeningPublicRecovery_polytime
    (v : P.K) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput
        (encodeList (encodeValue P)))
      encodeNat
      (fun pair : PlanarPottsInput × List P.K =>
        (pottsThickeningPublicRecoveryProgram P v).run pair)) := by
  let sourceBits := pottsInputBitEncoding
  let wholeAnswers := answerListBitEncoding P
  let framedAnswers := listBitEncoding (valueBitEncoding P)
  let parse : Program (List P.K) (List P.K)
      wholeAnswers framedAnswers :=
    bitizedStatementListToFramedProgram
      (encodeValue P) (encodeValue_injective P)
      (encodeValueList_injective P) (wrapped_encodeValue P)
  let pairParser := parse.mapSecond sourceBits
  have hpairParser : pairParser.run =
      (id : PlanarPottsInput × List P.K →
        PlanarPottsInput × List P.K) := by
    funext pair
    rcases pair with ⟨input, answers⟩
    rfl
  have hwrappedAnswers (answers : List P.K) :
      WrappedBracketWord
        (encodeList (encodeValue P) answers) := by
    apply wrapped_encodeList
    intro value _
    exact (wrapped_encodeValue P value).bracketWord
  have hphysical := WrappedPairUnpacker.bothFields_polytime
    encodePlanarPottsInput (encodeList (encodeValue P))
    encodePlanarPottsInput_injective (encodeValueList_injective P)
    wrapped_encodePlanarPottsInput hwrappedAnswers
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput
        (encodeList (encodeValue P)))
      (prodBitEncoding sourceBits framedAnswers).encode
      (id : PlanarPottsInput × List P.K →
        PlanarPottsInput × List P.K)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hphysical pairParser.polytime
    rw [hpairParser] at h
    simpa [sourceBits, wholeAnswers, Function.comp_def, id] using h
  have hcanonical := TM2OutputSize.comp_polytime_witnesses
    hinput (pottsThickeningPublicRecoveryBitProgram P v).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcanonical ⟨naturalToStatementPolytimeWitness⟩
  have hrun : (pottsThickeningPublicRecoveryBitProgram P v).run =
      (fun pair : PlanarPottsInput × List P.K =>
        (pottsThickeningPublicRecoveryProgram P v).run pair) := by
    funext pair
    rcases pair with ⟨input, answers⟩
    exact pottsThickeningPublicRecoveryBitProgram_run
      P v input answers
  simpa only [Function.comp_def, hrun, id_eq] using hpublic

/-- Official bracketed answer lists are linearly bounded by the
canonical framed-coordinate bits that feed the recovery program. -/
theorem pottsThickening_answerList_length_le_framedSize
    (answers : List P.K) :
    (encodeList (encodeValue P) answers).length ≤
      4 * (listBitEncoding P.bitEncoding).size answers := by
  induction answers with
  | nil =>
      simp [encodeList_length, listBitEncoding_size,
        listEncodingTokenCount]
  | cons answer answers ih =>
      rw [encodeList_length_cons]
      have hanswer :=
        encodeValue_length_le_four_coordinateRatBitEncoding_size
          P answer
      rw [coordinateRatBitEncoding_eq_bitEncoding] at hanswer
      rw [listBitEncoding_size] at ih ⊢
      simp only [listEncodingTokenCount]
      omega

/-- Public exact-value answer words for the complete query row are
bounded by a natural-coefficient polynomial in the official source
map word length. The fixed presentation, q, and v determine its
coefficients; no oracle output-size premise is assumed. -/
theorem pottsThickeningPublicAnswers_officialLengthBound
    (q : ℕ) (v : P.K) :
    ∃ bound : Polynomial ℕ,
      ∀ input : PlanarPottsInput,
        (encodeList (encodeValue P)
          ((parallelSampleQueryListProgram.run input).map
            (planarPottsQPointValue P.K q v))).length ≤
          bound.eval (encodePlanarPottsInput input).length := by
  obtain ⟨constant, exponent, hbits⟩ :=
    pottsThickeningPublicAnswers_polynomialOutputSize P q v
  let bound : Polynomial ℕ :=
    Polynomial.C (4 * constant) *
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 1) ^ exponent
  refine ⟨bound, ?_⟩
  intro input
  have hword := pottsThickening_answerList_length_le_framedSize
    P ((parallelSampleQueryListProgram.run input).map
      (planarPottsQPointValue P.K q v))
  have hsource : pottsInputBitEncoding.size input =
      3 * (encodePlanarPottsInput input).length := by
    simp [pottsInputBitEncoding, bitizedEncoding_size]
  have hbit := hbits input
  change (listBitEncoding P.bitEncoding).size
      ((parallelSampleQueryListProgram.run input).map
        (planarPottsQPointValue P.K q v)) ≤
      constant * (pottsInputBitEncoding.size input + 1) ^ exponent at hbit
  rw [hsource] at hbit
  calc
    _ ≤ 4 * (listBitEncoding P.bitEncoding).size
        ((parallelSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v)) := hword
    _ ≤ 4 * (constant *
          (3 * (encodePlanarPottsInput input).length + 1) ^ exponent) :=
      Nat.mul_le_mul_left 4 hbit
    _ = bound.eval (encodePlanarPottsInput input).length := by
      simp [bound, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X]
      ring

/-- The official query-list word has the checked quintic source-word
bound, expressed as a natural-coefficient polynomial for the encoded
finite-query interface. -/
theorem pottsThickeningPublicQueries_officialLengthBound :
    ∃ bound : Polynomial ℕ,
      ∀ input : PlanarPottsInput,
        (encodeList encodePlanarPottsInput
          (parallelSampleQueryListProgram.run input)).length ≤
          bound.eval (encodePlanarPottsInput input).length := by
  let bound : Polynomial ℕ :=
    Polynomial.C 2 +
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 1) *
        (Polynomial.C 18 * (Polynomial.X + Polynomial.C 1) ^ 4 +
          Polynomial.C 5)
  refine ⟨bound, ?_⟩
  intro input
  have h := parallelSampleQueryList_publicWord_length_le input
  simpa [bound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X] using h

/-- The fixed-scalar parallel interpolation reduction under the
challenge-style public map, value, and natural-number words. Its
query and recovery machines are actual standard TM2 programs, and
both ordered transcripts have source-paid polynomial bounds. -/
noncomputable def pottsThickeningEncodedFiniteQuery
    (q : ℕ) (v : P.K)
    (hy0 : 1 + v ≠ 0)
    (hy : ¬ IsOfFinOrder (1 + v)) :
    EncodedFiniteQuery encodePlanarPottsInput encodeNat
      encodePlanarPottsInput (encodeValue P)
      (planarQColouringCount q)
      (planarPottsQPointValue P.K q v) where
  toFiniteQuery :=
    (pottsThickeningStructuredFiniteQuery P q v hy0 hy).toFiniteQuery
  queriesPolynomialTime := by
    have hfun : parallelSampleQueryListProgram.run =
        (fun input : PlanarPottsInput =>
          List.ofFn (fun index : Fin
            (planarPottsWordSampleCount input) =>
              parallelThickenAllPlanarPottsInput input index.val)) := by
      funext input
      exact parallelSampleQueryListProgram_run input
    simpa only [pottsThickeningStructuredFiniteQuery, hfun] using
      parallelSampleQueries_public_polytime
  recoveryPolynomialTime := by
    simpa only [pottsThickeningStructuredFiniteQuery] using
      pottsThickeningPublicRecovery_polytime P v
  queryLengthBound := by
    simpa only [pottsThickeningStructuredFiniteQuery] using
      pottsThickeningPublicQueries_officialLengthBound
  responseLengthBound := by
    simpa only [pottsThickeningStructuredFiniteQuery] using
      pottsThickeningPublicAnswers_officialLengthBound P q v

end Undec.Core.Holant.Bridge
