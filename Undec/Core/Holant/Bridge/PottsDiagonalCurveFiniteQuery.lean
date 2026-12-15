module

public import Undec.Core.Holant.Problem.TutteDiagonalColourDecoderProgram
public import Undec.Core.Holant.Problem.PlanarPottsCurveOracleResponseSize
public import Undec.Core.Holant.Reduction.Basic
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton

/-!
# Planar three-colouring to the diagonal Tutte curve

One public series stretch produces a diagonal rank polynomial whose
canonical integer coefficients determine the source's three-colouring
count. The source and target are official plane maps; the target answer
is its full signed coefficient row.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Reduction.Exact
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Canonical integer coefficient row of a public plane map's
diagonal rank polynomial. -/
noncomputable def planarDiagonalCurveCoefficients
    (input : PlanarPottsInput) : List ℤ :=
  diagonalCurveCoefficients
    (planarPottsDiagonalRankPolynomial input)

/-- The public bitized coefficient row of a diagonal curve. -/
def encodeDiagonalCurveCoefficients (coefficients : List ℤ) :
    List Alphabet :=
  encodeBits ((listBitEncoding intBitEncoding).encode coefficients)

/-- The coefficient-row word uniquely determines its signed entries. -/
theorem encodeDiagonalCurveCoefficients_injective :
    Function.Injective encodeDiagonalCurveCoefficients := by
  intro first second heq
  exact (listBitEncoding intBitEncoding).encode_injective
    (encodeBits_injective heq)

/-- One series-stretched plane-map query exactly recovers the source
three-colouring count from the full diagonal-curve coefficient row. -/
noncomputable def planarColourToDiagonalCurveFiniteQuery :
    FiniteQuery planarThreeColouringCount
      planarDiagonalCurveCoefficients where
  queries input :=
    [seriesSubdivideAllPlanarPottsInput input
      (input.val.dartCount + 1)]
  recover input answers :=
    (diagonalColourDecoderProgram.run
      (input, answers[0]?.getD [])).toNat
  correct input := by
    change (diagonalColourDecoderProgram.run
      (input, diagonalCurveCoefficients
        (planarPottsDiagonalRankPolynomial
          (seriesSubdivideAllPlanarPottsInput input
            (input.val.dartCount + 1))))).toNat =
      planarThreeColouringCount input
    rw [diagonalColourDecoderProgram_source]
    simp

/-- The singleton series query has a standard polynomial-time TM2
writer under the official public map and list words. -/
theorem planarColourToDiagonalCurve_query_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (encodeList encodePlanarPottsInput)
      (fun input : PlanarPottsInput =>
        [seriesSubdivideAllPlanarPottsInput input
          (input.val.dartCount + 1)])) := by
  have hraw := Potts.seriesAllWord_public_polytime
  have hphysical : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput id
      (fun input : PlanarPottsInput =>
        encodePlanarPottsInput
          (seriesSubdivideAllPlanarPottsInput input
            (input.val.dartCount + 1)))) := by
    exact hraw
  have hbitRaw := TM2OutputSize.comp_polytime_witnesses
    hphysical ⟨AlphabetMachine.encodeWordPolytimeWitness⟩
  have hbit : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput alphabetWordBitEncoding.encode
      (fun input : PlanarPottsInput =>
        encodePlanarPottsInput
          (seriesSubdivideAllPlanarPottsInput input
            (input.val.dartCount + 1)))) := by
    let witness := Classical.choice hbitRaw
    exact ⟨{
      tm := witness.tm
      inputAlphabet := witness.inputAlphabet
      outputAlphabet := witness.outputAlphabet
      time := witness.time
      outputsFun source := by
        simpa [Function.comp_def, alphabetWordBitEncoding]
          using witness.outputsFun source
    }⟩
  have hframed := TM2OutputSize.comp_polytime_witnesses
    hbit (singletonFramedList alphabetWordBitEncoding).polytime
  have hlist := TM2OutputSize.comp_polytime_witnesses
    hframed
    (framedListToStatementPolynomialTime
      alphabetWordBitEncoding id (fun _ => rfl))
  let witness := Classical.choice hlist
  exact ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun source := by
      simpa [Function.comp_def, encodeList] using
        witness.outputsFun source
  }⟩

/-- A quartic polynomial bounds the public singleton query word. -/
theorem planarColourToDiagonalCurve_queryLengthBound :
    ∃ bound : Polynomial ℕ,
      ∀ input : PlanarPottsInput,
        (encodeList encodePlanarPottsInput
          [seriesSubdivideAllPlanarPottsInput input
            (input.val.dartCount + 1)]).length ≤
        bound.eval (encodePlanarPottsInput input).length := by
  refine ⟨Polynomial.C 11 +
    Polynomial.C 8 * (Polynomial.X + 1) ^ 4, ?_⟩
  intro input
  have h := Potts.seriesAll_publicWord_length_le input
  rw [encodeList_length_cons, encodeList_length]
  simp only [List.map_nil, List.sum_nil]
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  simp only [Polynomial.eval_one] at *
  omega

/-- A quartic polynomial bounds the full signed coefficient answer
word for the series query. -/
theorem planarColourToDiagonalCurve_responseLengthBound :
    ∃ bound : Polynomial ℕ,
      ∀ input : PlanarPottsInput,
        (encodeList encodeDiagonalCurveCoefficients
          [planarDiagonalCurveCoefficients
            (seriesSubdivideAllPlanarPottsInput input
              (input.val.dartCount + 1))]).length ≤
        bound.eval (encodePlanarPottsInput input).length := by
  refine ⟨Polynomial.C 9 +
    Polynomial.C 100 * (Polynomial.X + 1) ^ 4, ?_⟩
  intro input
  have h := Potts.seriesOutput_diagonalCurve_response_length_le input
  change (encodeDiagonalCurveCoefficients
      (planarDiagonalCurveCoefficients
        (seriesSubdivideAllPlanarPottsInput input
          (input.val.dartCount + 1)))).length ≤ _ at h
  rw [encodeList_length_cons, encodeList_length]
  simp only [List.map_nil, List.sum_nil]
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  simp only [Polynomial.eval_one] at *
  omega

end Undec.Core.Holant.Bridge
