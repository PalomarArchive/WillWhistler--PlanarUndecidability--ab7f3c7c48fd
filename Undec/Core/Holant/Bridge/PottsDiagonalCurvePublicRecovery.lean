module

public import Undec.Core.Holant.Bridge.PottsDiagonalCurveFiniteQuery
public import Undec.Core.Holant.Bridge.PottsEncodedComposition
public import Undec.Core.Holant.Bridge.ChallengeRationalListMachine
public import Undec.Core.Holant.Bridge.ChallengeNaturalMachine
public import Undec.Core.Holant.Bridge.WrappedPairUnpacker
public import Undec.Core.Holant.Bridge.WrappedPairFirst
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram
public import Undec.Core.Holant.Complexity.Structured.RationalNaturalCast
public import Undec.Core.Holant.Reduction.EncodedFiniteQuery
public import Mathlib.Tactic

/-!
# Public recovery from the rational diagonal curve

The full signed coefficient row is returned as exact rationals. On the
generated query these rationals are integers. The public recovery machine
parses the nested list, reads each canonical numerator, and runs the
source-paid diagonal-curve decoder.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

/-- Rational embedding of the full signed diagonal-curve coefficient row. -/
noncomputable def planarRationalDiagonalCurveCoefficients
    (input : PlanarPottsInput) : List ℚ :=
  (planarDiagonalCurveCoefficients input).map
    (fun coefficient : ℤ => (coefficient : ℚ))

/-- Read signed numerators from a physically framed rational row. -/
noncomputable def rationalDiagonalCurveIntegerRowProgram :
    Program (List ℚ) (List ℤ)
      (listBitEncoding ratBitEncoding)
      (listBitEncoding intBitEncoding) :=
  mapFramedList
    ((projectFirst intBitEncoding natBitEncoding).comp
      rationalPartsProgram)

@[simp] theorem rationalDiagonalCurveIntegerRowProgram_run
    (values : List ℚ) :
    rationalDiagonalCurveIntegerRowProgram.run values =
      values.map Rat.num := by
  rfl

/-- The coefficient decoder, with rational answer entries and a natural
output, is a standard-TM2 program on canonical Boolean encodings. -/
noncomputable def rationalDiagonalCurveColourProgram :
    Program (PlanarPottsInput × List ℚ) ℕ
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding ratBitEncoding))
      natBitEncoding := by
  let Row := listBitEncoding ratBitEncoding
  let Input := prodBitEncoding pottsInputBitEncoding Row
  let source : Program _ PlanarPottsInput Input
      pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding Row
  let answer : Program _ (List ℚ) Input Row :=
    projectSecond pottsInputBitEncoding Row
  let integerRow := rationalDiagonalCurveIntegerRowProgram.comp answer
  exact integerToNatural.comp
    (diagonalColourDecoderProgram.comp
      (source.fanout integerRow))

@[simp] theorem rationalDiagonalCurveColourProgram_run
    (input : PlanarPottsInput) (answers : List ℚ) :
    rationalDiagonalCurveColourProgram.run (input, answers) =
      (diagonalColourDecoderProgram.run
        (input, answers.map Rat.num)).toNat := by
  simp [rationalDiagonalCurveColourProgram]

/-- A single public series query suffices for the rational coefficient
oracle, with a total recovery function on arbitrary oracle replies. -/
noncomputable def planarColourToRationalDiagonalCurveFiniteQuery :
    FiniteQuery planarThreeColouringCount
      planarRationalDiagonalCurveCoefficients where
  queries := planarColourToDiagonalCurveFiniteQuery.queries
  recover input answers :=
    rationalDiagonalCurveColourProgram.run
      (input, answers[0]?.getD [])
  correct input := by
    change rationalDiagonalCurveColourProgram.run
      (input, planarRationalDiagonalCurveCoefficients
        (seriesSubdivideAllPlanarPottsInput input
          (input.val.dartCount + 1))) = _
    rw [rationalDiagonalCurveColourProgram_run]
    change (diagonalColourDecoderProgram.run
      (input,
        ((planarDiagonalCurveCoefficients
          (seriesSubdivideAllPlanarPottsInput input
            (input.val.dartCount + 1))).map
              (fun coefficient : ℤ => (coefficient : ℚ))).map
            Rat.num)).toNat = _
    have hrow (coefficients : List ℤ) :
        (coefficients.map (fun coefficient : ℤ =>
          (coefficient : ℚ))).map Rat.num = coefficients := by
      simp [Function.comp_def]
    rw [hrow]
    change (diagonalColourDecoderProgram.run
      (input, diagonalCurveCoefficients
        (planarPottsDiagonalRankPolynomial
          (seriesSubdivideAllPlanarPottsInput input
            (input.val.dartCount + 1))))).toNat = _
    rw [diagonalColourDecoderProgram_source]
    simp

theorem wrapped_encodeRatRow (values : List ℚ) :
    WrappedBracketWord (encodeList encodeRat values) := by
  apply wrapped_encodeList
  intro value _
  exact (wrapped_encodePair encodeInt encodeNat
    (value.num, value.den)
    (bracketWord_encodeInt _)
    (bracketWord_encodeNat _)).bracketWord

theorem wrapped_encodeRatRows (values : List (List ℚ)) :
    WrappedBracketWord
      (encodeList (encodeList encodeRat) values) := by
  apply wrapped_encodeList
  intro value _
  exact (wrapped_encodeRatRow value).bracketWord

/-- Parse the complete public source and nested answer-list word, then
run the exact diagonal-curve decoder as a standard polynomial-time TM2. -/
theorem planarRationalDiagonalCurveRecovery_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput
        (encodeList (encodeList encodeRat)))
      encodeNat
      (fun pair : PlanarPottsInput × List (List ℚ) =>
        planarColourToRationalDiagonalCurveFiniteQuery.recover
          pair.1 pair.2)) := by
  let sourceBits := pottsInputBitEncoding
  let innerBits := bitizedEncoding
    (encodeList encodeRat) encodeRatList_injective
  let outerBits := bitizedEncoding
    (encodeList (encodeList encodeRat))
      encodeRatListList_injective
  let parseOuter : Program (List (List ℚ)) (List (List ℚ))
      outerBits (listBitEncoding innerBits) :=
    bitizedStatementListToFramedProgram
      (encodeList encodeRat) encodeRatList_injective
      encodeRatListList_injective wrapped_encodeRatRow
  let firstRow : Program (List (List ℚ)) (List ℚ)
      (listBitEncoding innerBits) innerBits :=
    (selectFramedListGetD innerBits []).comp
      ((constant (listBitEncoding innerBits) natBitEncoding 0).fanout
        (Program.identity (listBitEncoding innerBits)))
  let parseInner : Program (List ℚ) (List ℚ)
      innerBits (listBitEncoding
        (bitizedEncoding encodeRat encodeRat_injective)) :=
    bitizedStatementListToFramedProgram
      encodeRat encodeRat_injective
      encodeRatList_injective (fun value =>
        wrapped_encodePair encodeInt encodeNat
          (value.num, value.den)
          (bracketWord_encodeInt _)
          (bracketWord_encodeNat _))
  let answer :=
    bitizedRationalListToCanonicalProgram.comp
      (parseInner.comp (firstRow.comp parseOuter))
  let pairParser := answer.mapSecond sourceBits
  have hpairParser : pairParser.run =
      (fun pair : PlanarPottsInput × List (List ℚ) =>
        (pair.1, pair.2[0]?.getD [])) := by
    funext pair
    rcases pair with ⟨input, answers⟩
    rfl
  have hphysical := WrappedPairUnpacker.bothFields_polytime
    encodePlanarPottsInput
    (encodeList (encodeList encodeRat))
    encodePlanarPottsInput_injective
    encodeRatListList_injective
    wrapped_encodePlanarPottsInput wrapped_encodeRatRows
  have hparsed := TM2OutputSize.comp_polytime_witnesses
    hphysical pairParser.polytime
  have hcanonical := TM2OutputSize.comp_polytime_witnesses
    hparsed rationalDiagonalCurveColourProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcanonical ⟨naturalToStatementPolytimeWitness⟩
  simpa [Function.comp_def, hpairParser,
    planarColourToRationalDiagonalCurveFiniteQuery] using hpublic

private theorem encodeRat_intCast_length (value : ℤ) :
    (encodeRat (value : ℚ)).length =
      (encodeInt value).length + 4 := by
  have hone : (encodeNat 1).length = 1 := rfl
  simp only [encodeRat_length, Rat.num_intCast,
    Rat.den_intCast, hone]
  omega

/-- Rational framing of an integer row is at most five times its
canonical Boolean coefficient-list length. -/
theorem rationalDiagonalCurveRow_length_le
    (coefficients : List ℤ) :
    (encodeList encodeRat
      (coefficients.map (fun coefficient : ℤ =>
        (coefficient : ℚ)))).length ≤
      5 * (listBitEncoding intBitEncoding).size coefficients := by
  induction coefficients with
  | nil =>
      simp [encodeList_length, listBitEncoding_size,
        listEncodingTokenCount]
  | cons coefficient coefficients ih =>
      rw [List.map_cons, encodeList_length_cons,
        encodeRat_intCast_length]
      have hentry :=
        encodeInt_length_le_intBitEncoding_size_add_one
          coefficient
      rw [listBitEncoding_size] at ih ⊢
      simp only [listEncodingTokenCount] at ⊢
      omega

private theorem encodeRatRow_singleton_length (values : List ℚ) :
    (encodeList (encodeList encodeRat) [values]).length =
      3 + (encodeList encodeRat values).length := by
  rw [encodeList_length_cons]
  change 1 + (encodeList encodeRat values).length + 2 = _
  omega

/-- The complete rational coefficient transcript for the public series
query has a quartic source-word bound, including both list frames. -/
theorem planarRationalDiagonalCurve_responseLengthBound :
    ∃ bound : Polynomial ℕ,
      ∀ input : PlanarPottsInput,
        (encodeList (encodeList encodeRat)
          [planarRationalDiagonalCurveCoefficients
            (seriesSubdivideAllPlanarPottsInput input
              (input.val.dartCount + 1))]).length ≤
        bound.eval (encodePlanarPottsInput input).length := by
  refine ⟨Polynomial.C 13 +
    Polynomial.C 500 * (Polynomial.X + 1) ^ 4, ?_⟩
  intro input
  let query := seriesSubdivideAllPlanarPottsInput input
    (input.val.dartCount + 1)
  let row := planarDiagonalCurveCoefficients query
  let n := (encodePlanarPottsInput input).length
  have hrow :
      (encodeList encodeRat
        (row.map (fun coefficient : ℤ =>
          (coefficient : ℚ)))).length ≤
        5 * (listBitEncoding intBitEncoding).size row :=
    rationalDiagonalCurveRow_length_le row
  have hresponse :
      (listBitEncoding intBitEncoding).size row ≤
        100 * (n + 1) ^ 4 + 2 := by
    simpa only [query, row, n,
      planarDiagonalCurveCoefficients,
      encodeDiagonalCurve, encodeBits_length,
      BitEncoding.size] using
        Potts.seriesOutput_diagonalCurve_response_length_le input
  have hword :
      (encodeList (encodeList encodeRat)
        [planarRationalDiagonalCurveCoefficients
          (seriesSubdivideAllPlanarPottsInput input
            (input.val.dartCount + 1))]).length =
        3 + (encodeList encodeRat
          (row.map (fun coefficient : ℤ =>
            (coefficient : ℚ)))).length := by
    simpa only [query, row,
      planarRationalDiagonalCurveCoefficients] using
      encodeRatRow_singleton_length
        (row.map (fun coefficient : ℤ =>
          (coefficient : ℚ)))
  rw [hword]
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  dsimp only [n] at hresponse
  omega

/-- Planar three-colouring reduces to exact rational diagonal-curve
coefficients under the official plane-map, list, and natural words. -/
noncomputable def planarColourToRationalDiagonalCurveEncodedFiniteQuery :
    EncodedFiniteQuery encodePlanarPottsInput encodeNat
      encodePlanarPottsInput (encodeList encodeRat)
      planarThreeColouringCount
      planarRationalDiagonalCurveCoefficients where
  toFiniteQuery := planarColourToRationalDiagonalCurveFiniteQuery
  queriesPolynomialTime := by
    simpa only [planarColourToRationalDiagonalCurveFiniteQuery,
      planarColourToDiagonalCurveFiniteQuery]
      using planarColourToDiagonalCurve_query_polytime
  recoveryPolynomialTime :=
    planarRationalDiagonalCurveRecovery_public_polytime
  queryLengthBound := by
    simpa only [planarColourToRationalDiagonalCurveFiniteQuery,
      planarColourToDiagonalCurveFiniteQuery]
      using planarColourToDiagonalCurve_queryLengthBound
  responseLengthBound := by
    simpa only [planarColourToRationalDiagonalCurveFiniteQuery,
      planarColourToDiagonalCurveFiniteQuery, List.map_singleton]
      using planarRationalDiagonalCurve_responseLengthBound

end Undec.Core.Holant.Bridge
