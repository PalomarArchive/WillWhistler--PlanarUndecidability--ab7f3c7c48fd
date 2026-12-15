module

public import Undec.Core.Holant.Bridge.PottsE5IntrinsicFiniteQuery
public import Undec.Core.Holant.Bridge.PottsEncodedComposition
public import Undec.Core.Holant.Bridge.WrappedPairUnpacker
public import Undec.Core.Holant.Bridge.ChallengeRationalListMachine
public import Undec.Core.Holant.Bridge.ChallengeNaturalListSerializer
public import Undec.Core.Holant.Problem.PlanarPottsSourceTableProgram

/-!
# Public recovery of the E5 intrinsic coefficient row

The public input is one wrapped plane-map word paired with one wrapped
list of exact natural chromatic answers. A depth-aware pair scanner
and the natural-list parser feed the existing canonical Boolean
coefficient program. The result is serialized as a rational list.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

private theorem wrapped_e5_nat_list (values : List ℕ) :
    WrappedBracketWord (encodeList encodeNat values) := by
  apply wrapped_encodeList
  intro value _
  exact bracketWord_encodeNat value

/-- The exact intrinsic-coefficient recovery function has a standard
polynomial-time TM2 on its complete public source/answer pair word. -/
theorem radialE5FlatCoefficientRow_public_polytime
    (q : ℕ) (_hq : 4 ≤ q) (presentation : Presentation q) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput (encodeList encodeNat))
      (encodeList encodeRat)
      (fun pair : PlanarPottsInput × List ℕ =>
        (radialE5FlatCoefficientRowProgram q presentation).run pair)) := by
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
    (radialE5FlatCoefficientRowProgram q presentation).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcanonical canonicalRationalListToStatementPolytime
  simpa only [Function.comp_def, hparser, id_eq] using hpublic

end Undec.Core.Holant.Bridge
