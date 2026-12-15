module

public import Undec.Core.Holant.Bridge.PottsE5DiagonalChromaticProgram
public import Undec.Core.Holant.Bridge.PottsE5IntrinsicPublicRecovery
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram

/-!
# Public diagonal recovery from an E5 coefficient row

The source is one official plane-map word paired with a bracketed
rational row. The pair and its rational list are parsed by standard
TM2 machines before the costed diagonal interpolation program runs.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

private theorem wrapped_e5_rat (value : ℚ) :
    WrappedBracketWord (encodeRat value) := by
  exact wrapped_encodePair encodeInt encodeNat
    (value.num, value.den)
    (bracketWord_encodeInt _)
    (bracketWord_encodeNat _)

private theorem wrapped_e5_rat_list (values : List ℚ) :
    WrappedBracketWord (encodeList encodeRat values) := by
  apply wrapped_encodeList
  intro value _
  exact (wrapped_e5_rat value).bracketWord

private theorem wrapped_e5_nat_list (values : List ℕ) :
    WrappedBracketWord (encodeList encodeNat values) := by
  apply wrapped_encodeList
  intro value _
  exact bracketWord_encodeNat value

/-- The diagonal coefficient program has a standard polynomial-time
machine under the complete public source/row pair and rational-list
words. Its exact value theorem keeps the radial identity separate. -/
theorem radialE5DiagonalCoefficient_public_polytime (q : ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput (encodeList encodeRat))
      (encodeList encodeRat)
      (fun pair : PlanarPottsInput × List ℚ =>
        (radialE5DiagonalCoefficientProgram q).run pair)) := by
  let sourceBits := pottsInputBitEncoding
  let publicRow :=
    bitizedEncoding (encodeList encodeRat) encodeRatList_injective
  let framedRow := listBitEncoding ratBitEncoding
  let parseRow :=
    (bitizedRationalListToCanonicalProgram.comp
      (bitizedStatementListToFramedProgram
        encodeRat encodeRat_injective
        encodeRatList_injective wrapped_e5_rat))
  let parser : Program (PlanarPottsInput × List ℚ)
      (PlanarPottsInput × List ℚ)
      (prodBitEncoding sourceBits publicRow)
      (prodBitEncoding sourceBits framedRow) :=
    parseRow.mapSecond sourceBits
  have hparser : parser.run =
      (id : PlanarPottsInput × List ℚ →
        PlanarPottsInput × List ℚ) := by
    funext pair
    rcases pair with ⟨source, row⟩
    rfl
  have hphysical := WrappedPairUnpacker.bothFields_polytime
    encodePlanarPottsInput (encodeList encodeRat)
    encodePlanarPottsInput_injective encodeRatList_injective
    wrapped_encodePlanarPottsInput wrapped_e5_rat_list
  have hframed := TM2OutputSize.comp_polytime_witnesses
    hphysical parser.polytime
  have harithmetic := TM2OutputSize.comp_polytime_witnesses
    hframed (radialE5DiagonalCoefficientProgram q).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    harithmetic canonicalRationalListToStatementPolytime
  simpa only [Function.comp_def, hparser, id_eq] using hpublic

/-- The complete E5 chromatic-answer recovery has a standard
polynomial-time machine on the official source/answer pair word. -/
theorem radialE5DiagonalChromatic_public_polytime
    (q : ℕ) (presentation : Presentation q) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput (encodeList encodeNat))
      (encodeList encodeRat)
      (fun pair : PlanarPottsInput × List ℕ =>
        (radialE5DiagonalChromaticProgram q presentation).run pair)) := by
  let sourceBits := pottsInputBitEncoding
  let publicAnswers := bitizedNaturalListEncoding
  let framedAnswers := listBitEncoding natBitEncoding
  let parser : Program (PlanarPottsInput × List ℕ)
      (PlanarPottsInput × List ℕ)
      (prodBitEncoding sourceBits publicAnswers)
      (prodBitEncoding sourceBits framedAnswers) :=
    Potts.bitizedNaturalListToFramed.mapSecond sourceBits
  have hparser : parser.run =
      (id : PlanarPottsInput × List ℕ →
        PlanarPottsInput × List ℕ) := by
    funext pair
    rcases pair with ⟨source, answers⟩
    rfl
  have hphysical := WrappedPairUnpacker.bothFields_polytime
    encodePlanarPottsInput (encodeList encodeNat)
    encodePlanarPottsInput_injective encodeNatList_injective
    wrapped_encodePlanarPottsInput wrapped_e5_nat_list
  have hframed := TM2OutputSize.comp_polytime_witnesses
    hphysical parser.polytime
  have hcanonical := TM2OutputSize.comp_polytime_witnesses
    hframed
    (radialE5DiagonalChromaticProgram q presentation).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcanonical canonicalRationalListToStatementPolytime
  simpa only [Function.comp_def, hparser, id_eq] using hpublic

end Undec.Core.Holant.Bridge
