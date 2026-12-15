module

public import Undec.Core.Holant.Bridge.PottsE5CanonicalEncodedReduction
public import Undec.Core.Holant.Bridge.EncodedStructuredComposition
public import Undec.Core.Holant.Bridge.PottsEncodedComposition
public import Undec.Core.Holant.Bridge.ChallengeNaturalListSerializer
public import Undec.Core.Holant.Problem.PlanarPottsSourceTableProgram

/-!
# Composing a diagonal-curve source with natural chromatic answers

The generic encoded composer parses final oracle values through a
wrapped bracket grammar. Public `encodeNat` values are bit words, so
this module uses the proved natural-list parser for that one interface.
The structured recovery and query composition remain unchanged.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Reduction.Exact
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

private theorem noComma_encodeBits
    (input : List Bool) (symbol : Alphabet)
    (hsymbol : symbol ∈ encodeBits input) :
    symbol ≠ .comma := by
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
  cases bit <;> decide

/-- Public recovery for a Boolean source, canonical rational diagonal
middle value, and natural `q`-colouring answers. The final natural-list
parser is the only specialization of the generic composition proof. -/
theorem diagonalToColour_comp_recoveryPolynomialTime
    {source : List Bool → ℕ} (q : ℕ)
    (initial : EncodedFiniteQuery encodeBits encodeNat
      encodePlanarPottsInput (encodeList encodeRat)
      source planarRationalDiagonalCurveCoefficients)
    (second : EncodedFiniteQuery encodePlanarPottsInput
      (encodeList encodeRat) encodePlanarPottsInput encodeNat
      planarRationalDiagonalCurveCoefficients
      (planarQColouringCount q)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeBits (encodeList encodeNat)) encodeNat
      (fun xy =>
        (second.toFiniteQuery.comp initial.toFiniteQuery).recover
          xy.1 xy.2)) := by
  let sourceBits := bitizedEncoding encodeBits encodeBits_injective
  let lastValueBits := bitizedNaturalEncoding
  let lastListBits := bitizedNaturalListEncoding
  let sourceValueBits := bitizedNaturalEncoding
  let parser : Program (List ℕ) (List ℕ)
      lastListBits (listBitEncoding lastValueBits) :=
    (mapFramedList naturalToBitizedProgram).comp
      Potts.bitizedNaturalListToFramed
  let pairParser := parser.mapSecond sourceBits
  have hparser (pair : List Bool × List ℕ) :
      pairParser.run pair = pair := by
    rcases pair with ⟨input, answers⟩
    have hnatural :
        Potts.bitizedNaturalListToFramed.run answers = answers := by
      simp [Potts.bitizedNaturalListToFramed,
        Program.ofPolytime]
    change (input,
      (mapFramedList naturalToBitizedProgram).run
        (Potts.bitizedNaturalListToFramed.run answers)) =
      (input, answers)
    rw [hnatural]
    simp [naturalToBitizedProgram]
  have hparserFun : pairParser.run =
      (id : List Bool × List ℕ → List Bool × List ℕ) :=
    funext hparser
  have hinput : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeBits (encodeList encodeNat))
        (prodBitEncoding sourceBits
          (listBitEncoding lastValueBits)).encode
        (id : List Bool × List ℕ → List Bool × List ℕ)) := by
    have hphysical := PublicPairUnpacker.pairPolytimeWitness
      encodeBits (encodeList encodeNat)
      encodeBits_injective encodeNatList_injective
      noComma_encodeBits
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨hphysical⟩ pairParser.polytime
    rw [hparserFun] at h
    simpa [sourceBits, lastListBits,
      Function.comp_def, id] using h
  let composed := EncodedFiniteQuery.comp_structuredRecoveryProgram
    initial second
    encodeBits_injective
    encodePlanarPottsInput_injective
    encodePlanarPottsInput_injective
    encodeNat_injective
    encodeRatList_injective
    encodeNat_injective
    encodeRatListList_injective
    encodeNatList_injective
    wrapped_encodePlanarPottsInput
    wrapped_encodePlanarPottsInput
  have hcomposedRun (pair : List Bool × List ℕ) :
      composed.run pair =
        (second.toFiniteQuery.comp initial.toFiniteQuery).recover
          pair.1 pair.2 := rfl
  have hcomposedFun : composed.run =
      (fun xy =>
        (second.toFiniteQuery.comp initial.toFiniteQuery).recover
          xy.1 xy.2) := funext hcomposedRun
  have hbitized : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeBits (encodeList encodeNat))
        sourceValueBits.encode
        (fun xy =>
          (second.toFiniteQuery.comp initial.toFiniteQuery).recover
            xy.1 xy.2)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hinput composed.polytime
    rw [hcomposedFun] at h
    simpa [Function.comp_def, id] using h
  simpa [sourceValueBits, Function.comp_def, id] using
    (TM2OutputSize.comp_polytime_witnesses hbitized
      ⟨AlphabetDecodeMachine.unbitizeAnyWitness encodeNat⟩)

/-- Compose the two encoded reductions using the natural-answer
recovery parser and the generic query compiler. -/
noncomputable def diagonalToColour_comp
    {source : List Bool → ℕ} (q : ℕ)
    (initial : EncodedFiniteQuery encodeBits encodeNat
      encodePlanarPottsInput (encodeList encodeRat)
      source planarRationalDiagonalCurveCoefficients)
    (second : EncodedFiniteQuery encodePlanarPottsInput
      (encodeList encodeRat) encodePlanarPottsInput encodeNat
      planarRationalDiagonalCurveCoefficients
      (planarQColouringCount q)) :
    EncodedFiniteQuery encodeBits encodeNat
      encodePlanarPottsInput encodeNat
      source (planarQColouringCount q) :=
  EncodedFiniteQuery.compWithRecoveryMachine
    initial second
    encodePlanarPottsInput_injective
    encodePlanarPottsInput_injective
    wrapped_encodePlanarPottsInput
    wrapped_encodePlanarPottsInput
    (diagonalToColour_comp_recoveryPolynomialTime q initial second)

end Undec.Core.Holant.Bridge
