module

public import Undec.Core.Holant.Reduction.PottsGeometricMomentQuery
public import Undec.Core.Holant.Bridge.PottsTemperatureQueryMachine
public import Undec.Core.Holant.Bridge.PottsEncodedComposition
public import Undec.Core.Holant.Bridge.WrappedPairFirst
public import Undec.Core.Holant.Bridge.ChallengeValueMachine
public import Undec.Core.Holant.Bridge.ChallengeNaturalMachine
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram

/-!
# Public recovery from Potts-source power moments

The physical node-list producer and natural-valued coefficient
postprocessor are costed parameters. The complete public pair/list
scanner, fixed-field Lagrange inversion, and output serializer are
compiled here for any fixed exact presentation. No planar gadget is
inferred from the node list or the query values.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- A source-word-paid node-list producer under one fixed field
presentation. Its desired semantic equation is a separate hypothesis. -/
abbrev PottsMomentNodeProgram :=
  Program PlanarPottsInput (List P.K)
    pottsInputBitEncoding (listBitEncoding P.bitEncoding)

/-- Recover the coefficient vector and apply the supplied exact natural
postprocessor. Public values are first converted to field coordinates. -/
noncomputable def pottsMomentRecoveryBitProgram
    (nodeProgram : PottsMomentNodeProgram P)
    (postProgram :
      Program (PlanarPottsInput × List P.K) ℕ
        (prodBitEncoding pottsInputBitEncoding
          (listBitEncoding P.bitEncoding))
        natBitEncoding) :
    Program (PlanarPottsInput × List P.K) ℕ
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding (valueBitEncoding P)))
      natBitEncoding := by
  let sourceBits := pottsInputBitEncoding
  let answerBits := listBitEncoding (valueBitEncoding P)
  let source := projectFirst sourceBits answerBits
  let answers := projectSecond sourceBits answerBits
  let nodes := nodeProgram.comp source
  let coordinateAnswers :=
    ((mapFramedList
      (presentationValueEncodingAdapters P).toCoordinatesProgram).comp
        answers)
  let counts := P.lagrangeRecoveryVectorProgram.comp
    (nodes.fanout coordinateAnswers)
  exact postProgram.comp (source.fanout counts)

@[simp] theorem pottsMomentRecoveryBitProgram_run
    (nodeProgram : PottsMomentNodeProgram P)
    (postProgram :
      Program (PlanarPottsInput × List P.K) ℕ
        (prodBitEncoding pottsInputBitEncoding
          (listBitEncoding P.bitEncoding))
        natBitEncoding)
    (input : PlanarPottsInput) (answers : List P.K) :
    (pottsMomentRecoveryBitProgram P nodeProgram postProgram).run
        (input, answers) =
      postProgram.run
        (input, P.lagrangeRecoveryVectorProgram.run
          (nodeProgram.run input, answers)) := by
  simp [pottsMomentRecoveryBitProgram,
    ValueEncodingAdapters.toCoordinatesProgram]

private theorem wrapped_encodePottsValueList
    (answers : List P.K) :
    WrappedBracketWord
      (encodeList (encodeValue P) answers) := by
  apply wrapped_encodeList
  intro answer _
  exact (wrapped_encodeValue P answer).bracketWord

/-- The complete public Potts-map/answer-list pair has a standard
polynomial-time recovery TM2, including nested commas in both fields. -/
theorem pottsMomentRecovery_publicPolytime
    (nodeProgram : PottsMomentNodeProgram P)
    (postProgram :
      Program (PlanarPottsInput × List P.K) ℕ
        (prodBitEncoding pottsInputBitEncoding
          (listBitEncoding P.bitEncoding))
        natBitEncoding) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput
        (encodeList (encodeValue P)))
      encodeNat
      (fun pair : PlanarPottsInput × List P.K =>
        postProgram.run
          (pair.1, P.lagrangeRecoveryVectorProgram.run
            (nodeProgram.run pair.1, pair.2)))) := by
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
      wrapped_encodePlanarPottsInput (wrapped_encodePottsValueList P)
    have h := TM2OutputSize.comp_polytime_witnesses
      hphysical parsePair.polytime
    rw [hparse] at h
    exact h
  let recovery := pottsMomentRecoveryBitProgram P
    nodeProgram postProgram
  have hcanonical := TM2OutputSize.comp_polytime_witnesses
    hinput recovery.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcanonical ⟨naturalToStatementPolytimeWitness⟩
  have hrun : recovery.run =
      fun pair : PlanarPottsInput × List P.K =>
        postProgram.run
          (pair.1, P.lagrangeRecoveryVectorProgram.run
            (nodeProgram.run pair.1, pair.2)) := by
    funext pair
    rcases pair with ⟨input, answers⟩
    exact pottsMomentRecoveryBitProgram_run P nodeProgram postProgram
      input answers
  have hrewrite :
      (id ∘ recovery.run ∘ id) =
      (fun pair : PlanarPottsInput × List P.K =>
        postProgram.run
          (pair.1, P.lagrangeRecoveryVectorProgram.run
            (nodeProgram.run pair.1, pair.2))) := by
    funext pair
    simp only [Function.comp_def, id_eq, hrun]
  rw [hrewrite] at hpublic
  exact hpublic

end Undec.Core.Holant.Bridge
