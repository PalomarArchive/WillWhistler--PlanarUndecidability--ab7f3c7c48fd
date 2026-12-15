module

public import Undec.Core.Holant.Bridge.PottsMedialScalarRecovery
public import Undec.Core.Holant.Bridge.PottsGeometricRecoveryMachine

/-!
# Public medial Potts scalar recovery

The canonical exact-field recovery program accepts a framed list of
rational-coordinate values. This module parses the public statement
pair and answer list, converts values to that canonical encoding, runs
the source-paid scalar program, and emits the statement value word.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- The medial recovery computation on the bitized public answer list. -/
noncomputable def pottsMedialRecoveryBitProgram
    {d : ℕ} (P : Presentation d) (u : ℕ) :
    Program (PlanarPottsInput × List P.K) P.K
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let sourceBits := pottsInputBitEncoding
  let answerBits := listBitEncoding (valueBitEncoding P)
  let source := projectFirst sourceBits answerBits
  let answers := projectSecond sourceBits answerBits
  let adapters := presentationValueEncodingAdapters P
  let coordinateAnswers :=
    (mapFramedList adapters.toCoordinatesProgram).comp answers
  let canonical := (pottsMedialScalarRecoveryProgram P u).comp
    (source.fanout coordinateAnswers)
  exact adapters.toStatementProgram.comp canonical

@[simp] theorem pottsMedialRecoveryBitProgram_run
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (input : PlanarPottsInput) (answers : List P.K) :
    (pottsMedialRecoveryBitProgram P u).run (input, answers) =
      (((d : P.K) ^ u) ^ input.val.vertexCount *
        answers[0]?.getD 0) /
        (((d : P.K) ^ u) ^ input.val.edgeCount) := by
  simp [pottsMedialRecoveryBitProgram,
    ValueEncodingAdapters.toCoordinatesProgram,
    ValueEncodingAdapters.toStatementProgram]

/-- A genuine statement-alphabet TM2 witness for the one-answer
medial scalar recovery, including parsing of nested list frames. -/
theorem pottsMedialRecovery_publicPolytime
    {d : ℕ} (P : Presentation d) (u : ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput
        (encodeList (encodeValue P)))
      (encodeValue P)
      (fun pair : PlanarPottsInput × List P.K =>
        (((d : P.K) ^ u) ^ pair.1.val.vertexCount *
          pair.2[0]?.getD 0) /
          (((d : P.K) ^ u) ^ pair.1.val.edgeCount))) := by
  let publicListBits :=
    bitizedEncoding (encodeList (encodeValue P))
      (encodeValueList_injective P)
  let parseAnswers : Program (List P.K) (List P.K)
      publicListBits (listBitEncoding (valueBitEncoding P)) :=
    bitizedStatementListToFramedProgram
      (encodeValue P) (encodeValue_injective P)
      (encodeValueList_injective P) (wrapped_encodeValue P)
  let parsePair := parseAnswers.mapSecond pottsInputBitEncoding
  have hparse : parsePair.run =
      (id : PlanarPottsInput × List P.K →
        PlanarPottsInput × List P.K) := by
    funext pair
    rcases pair with ⟨input, answers⟩
    rfl
  have hwrapped (answers : List P.K) :
      WrappedBracketWord
        (encodeList (encodeValue P) answers) := by
    apply wrapped_encodeList
    intro answer _
    exact (wrapped_encodeValue P answer).bracketWord
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput
        (encodeList (encodeValue P)))
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding (valueBitEncoding P))).encode
      (id : PlanarPottsInput × List P.K →
        PlanarPottsInput × List P.K)) := by
    have hphysical := WrappedPairUnpacker.bothFields_polytime
      encodePlanarPottsInput (encodeList (encodeValue P))
      encodePlanarPottsInput_injective (encodeValueList_injective P)
      wrapped_encodePlanarPottsInput hwrapped
    have h := TM2OutputSize.comp_polytime_witnesses
      hphysical parsePair.polytime
    rw [hparse] at h
    exact h
  let recovery := pottsMedialRecoveryBitProgram P u
  have hcanonical := TM2OutputSize.comp_polytime_witnesses
    hinput recovery.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcanonical
      ⟨AlphabetDecodeMachine.unbitizeAnyWitness (encodeValue P)⟩
  have hrun : recovery.run =
      (fun pair : PlanarPottsInput × List P.K =>
        (((d : P.K) ^ u) ^ pair.1.val.vertexCount *
          pair.2[0]?.getD 0) /
          (((d : P.K) ^ u) ^ pair.1.val.edgeCount)) := by
    funext pair
    rcases pair with ⟨input, answers⟩
    exact pottsMedialRecoveryBitProgram_run P u input answers
  simpa only [Function.comp_def, id_eq, hrun] using hpublic

end Undec.Core.Holant.Bridge
