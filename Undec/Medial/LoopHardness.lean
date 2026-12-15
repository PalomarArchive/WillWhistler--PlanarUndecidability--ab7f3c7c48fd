module

public import Undec.Medial.Physical
public import Undec.Core.Holant.Bridge.PottsMedialPublicRecovery
public import Undec.Core.Holant.Bridge.PottsRetargetPresentation
public import Undec.Core.Holant.Bridge.EncodedReduction

/-! The costed reduction to the two-smoothing loop tensor. -/

@[expose] public section

namespace Undec.Medial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Reduction.Exact
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant

variable {d : ℕ} {P : Presentation d} {L : RowLabels P 1}

/-- The loop tensor at both smoothing weights one gives the diagonal Potts value. -/
theorem loopQuery_value (T : RowTables L 1 1) (input : PlanarPottsInput) :
    (d : P.K) ^ input.val.vertexCount * holant P.palette (weightedQuery T input).val =
      planarPottsQPointValue P.K (d ^ 2) (d : P.K) input := by
  have h := (weightedQuery_value T input).trans
    (weightedSubsetValue_eq_pottsPoint P.K d 1 1 1 one_ne_zero input)
  simpa using h

private noncomputable def loopRecoveryBitProgram (P : Presentation d) :
    Program (PlanarPottsInput × List P.K) P.K
      (prodBitEncoding pottsInputBitEncoding (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let adapters := presentationValueEncodingAdapters P
  let toCoordinates := (mapFramedList adapters.toCoordinatesProgram).mapSecond pottsInputBitEncoding
  exact adapters.toStatementProgram.comp ((partitionLoopScalarRecoveryProgram P d).comp toCoordinates)

@[simp] private theorem loopRecoveryBitProgram_run (P : Presentation d)
    (input : PlanarPottsInput) (answers : List P.K) :
    (loopRecoveryBitProgram P).run (input, answers) =
      (d : P.K) ^ input.val.vertexCount * answers[0]?.getD 0 := by
  simp [loopRecoveryBitProgram, ValueEncodingAdapters.toCoordinatesProgram,
    ValueEncodingAdapters.toStatementProgram]

/-- Multiplication by a fixed field element in the statement's exact-value encoding. -/
noncomputable def constantScaleProgram (P : Presentation d) (scalar : P.K) :
    Program P.K P.K (valueBitEncoding P) (valueBitEncoding P) := by
  let adapters := presentationValueEncodingAdapters P
  let scale := P.multiplicationProgram.comp
    ((constant P.bitEncoding P.bitEncoding scalar).fanout (Program.identity P.bitEncoding))
  exact adapters.toStatementProgram.comp (scale.comp adapters.toCoordinatesProgram)

@[simp] theorem constantScaleProgram_run (P : Presentation d) (scalar answer : P.K) :
    (constantScaleProgram P scalar).run answer = scalar * answer := by
  simp [constantScaleProgram, ValueEncodingAdapters.toCoordinatesProgram,
    ValueEncodingAdapters.toStatementProgram]

/-- Recover the diagonal Potts value by multiplying the first answer by one loop factor per
source vertex and a fixed scalar. The source word pays for the markers used to compute the power. -/
theorem scaledLoopRecovery_polytime (P : Presentation d) (scalar : P.K) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput (encodeList (encodeValue P))) (encodeValue P)
      (fun xy : PlanarPottsInput × List P.K =>
        scalar * ((d : P.K) ^ xy.1.val.vertexCount * xy.2[0]?.getD 0))) := by
  let parseAnswers := bitizedStatementListToFramedProgram
    (encodeValue P) (encodeValue_injective P) (encodeValueList_injective P) (wrapped_encodeValue P)
  let parsePair := parseAnswers.mapSecond pottsInputBitEncoding
  have parse_eq : parsePair.run = (id : PlanarPottsInput × List P.K → _) := by
    funext pair
    cases pair
    rfl
  have wrapped (answers : List P.K) :
      WrappedBracketWord (encodeList (encodeValue P) answers) :=
    wrapped_encodeList _ answers (fun answer _ => (wrapped_encodeValue P answer).bracketWord)
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput (encodeList (encodeValue P)))
      (prodBitEncoding pottsInputBitEncoding (listBitEncoding (valueBitEncoding P))).encode
      (id : PlanarPottsInput × List P.K → _)) := by
    have unpack := WrappedPairUnpacker.bothFields_polytime
      encodePlanarPottsInput (encodeList (encodeValue P))
      encodePlanarPottsInput_injective (encodeValueList_injective P)
      wrapped_encodePlanarPottsInput wrapped
    have h := TM2OutputSize.comp_polytime_witnesses unpack parsePair.polytime
    rw [parse_eq] at h
    exact h
  let recovery := (constantScaleProgram P scalar).comp (loopRecoveryBitProgram P)
  have h := TM2OutputSize.comp_polytime_witnesses hinput recovery.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses h
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness (encodeValue P)⟩
  have run_eq : recovery.run =
      (fun xy : PlanarPottsInput × List P.K =>
        scalar * ((d : P.K) ^ xy.1.val.vertexCount * xy.2[0]?.getD 0)) := by
    funext ⟨input, answers⟩
    simp [recovery]
  simpa only [Function.comp_def, id_eq, run_eq] using hpublic

/-- Recover a medial answer using one loop factor for each source vertex. -/
theorem loopRecovery_polytime (P : Presentation d) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput (encodeList (encodeValue P))) (encodeValue P)
      (fun xy : PlanarPottsInput × List P.K =>
        (d : P.K) ^ xy.1.val.vertexCount * xy.2[0]?.getD 0)) := by
  simpa only [one_mul] using scaledLoopRecovery_polytime P 1

/-- The diagonal Potts point reduces to one official query carrying loop sites. -/
noncomputable def loopEncodedFiniteQuery (T : RowTables L 1 1) :
    EncodedFiniteQuery encodePlanarPottsInput (encodeValue P)
      (encodePlaneInput P) (encodeValue P)
      (planarPottsQPointValue P.K (d ^ 2) (d : P.K)) (planarHolantTarget P) where
  toFiniteQuery := {
    queries := fun input => [weightedQuery T input]
    recover := fun input answers => (d : P.K) ^ input.val.vertexCount * answers[0]?.getD 0
    correct := by
      intro input
      exact loopQuery_value T input }
  queriesPolynomialTime := weightedQuery_singleton_polytime T
  recoveryPolynomialTime := loopRecovery_polytime P
  queryLengthBound := weightedQuery_singleton_lengthBound T
  responseLengthBound := by
    obtain ⟨bound, hbound⟩ := weightedQuery_singleton_lengthBound T
    refine ⟨Polynomial.C P.responseFactor * bound, fun input => ?_⟩
    change (encodeList (encodeValue P)
      ([weightedQuery T input].map (fun query => holant P.palette query.val))).length ≤ _
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact (P.responseList_length_le [weightedQuery T input]).trans
      (Nat.mul_le_mul_left _ (hbound input))

/-- Compose planar colourings and thickening at the square-domain point with the actual
loop query, retaining the public machine witnesses and both size bounds. -/
theorem loopHardnessWitness (T : RowTables L 1 1) (hd : 2 ≤ d) (problem : CountingProblem) :
    Nonempty (EncodedFiniteQuery encodeBits encodeNat
      (encodePlaneInput P) (encodeValue P) problem.count (planarHolantTarget P)) := by
  obtain ⟨initial⟩ := planarPartitionLoopPottsPointSharpPComplete_retarget P d hd problem
  exact ⟨EncodedFiniteQuery.comp initial (loopEncodedFiniteQuery T)
    encodeBits_injective
    encodePlanarPottsInput_injective
    (encodePlaneInput_injective P)
    encodeNat_injective
    (encodeValue_injective P)
    (encodeValue_injective P)
    (encodeValueList_injective P)
    (encodeValueList_injective P)
    wrapped_encodePlanarPottsInput
    (wrapped_encodePlaneInput P)
    (wrapped_encodeValue P)
    (by
      intro input symbol hsymbol
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
      cases bit <;> decide)⟩

theorem isSharpPHard_of_loopTables (T : RowTables L 1 1) (hd : 2 ≤ d) : IsSharpPHard P := by
  intro problem
  obtain ⟨reduction⟩ := loopHardnessWitness T hd problem
  exact ⟨(EncodedFiniteQuery.toPlanarFiniteQuery reduction).toTruthTableReduction⟩

/-- The actual four-leg loop tensor and binary equality form a sharp-counting hard palette. -/
theorem fixedLoop_isSharpPHard (P : Presentation d) (hd : 2 ≤ d) :
    IsSharpPHard (weightedMedialPresentation P 1 1 1) :=
  isSharpPHard_of_loopTables (weightedMedialTables P 1 1 1 Nat.zero_lt_one) hd

end Undec.Medial
