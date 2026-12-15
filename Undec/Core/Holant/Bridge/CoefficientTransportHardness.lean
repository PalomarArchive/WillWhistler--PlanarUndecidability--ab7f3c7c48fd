module

public import Undec.Core.Holant.Statement.CoefficientFieldEmbedding
public import Undec.Core.Holant.Statement.ResponseSize
public import Undec.Core.Holant.Bridge.ChallengeValueMachine
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram
public import Undec.Core.Holant.Bridge.PublicPairUnpacker.Run
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.ProductMap

/-!
# Generic sharp-hardness transport between coefficient presentations

Two presentations need only have the same encoded planar instances and a
certified polynomial-time converter from new oracle answers to old ones.
The converter runs on the complete answer list before public recovery.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d e : ℕ}

/-- Compile a fixed rational-linear map under the challenge's exact
three-bit value encoding. -/
noncomputable def bitizedRationalLinearProgram
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K) :
    Program P.K Q.K
      (valueBitEncoding P) (valueBitEncoding Q) :=
  (((presentationValueEncodingAdapters Q).toStatementProgram).comp
    ((rationalLinearProgram P Q f).comp
      ((presentationValueEncodingAdapters P).toCoordinatesProgram))).transport
        f (by intro value; rfl)

@[simp] theorem bitizedRationalLinearProgram_run
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K)
    (value : P.K) :
    (bitizedRationalLinearProgram P Q f).run value = f value :=
  rfl

noncomputable def coefficientTransportRecoveryProgram
    (P : Presentation d) (Q : Presentation e)
    (converter : Program Q.K P.K
      (valueBitEncoding Q) (valueBitEncoding P))
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source) :
    Program (List Bool × List Q.K) ℕ
      (prodBitEncoding statementBitsBitEncoding
        (listBitEncoding (valueBitEncoding Q)))
      (bitizedEncoding encodeNat encodeNat_injective) := by
  let convertAnswers := mapFramedList converter
  let convertPair := convertAnswers.mapSecond statementBitsBitEncoding
  let recover := publicRecoveryProgram
    encodeBits (encodeValue P) encodeNat
    encodeBits_injective (encodeValue_injective P)
    (encodeValueList_injective P) encodeNat_injective
    reduction.recover reduction.recoveryPolynomialTime
  exact (recover.comp convertPair).transport
    (fun pair =>
      reduction.recover
        (pair.1, pair.2.map converter.run))
    (by rintro ⟨word, answers⟩; rfl)

@[simp] theorem coefficientTransportRecoveryProgram_run
    (P : Presentation d) (Q : Presentation e)
    (converter : Program Q.K P.K
      (valueBitEncoding Q) (valueBitEncoding P))
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source)
    (pair : List Bool × List Q.K) :
    (coefficientTransportRecoveryProgram
      P Q converter reduction).run pair =
      reduction.recover
        (pair.1, pair.2.map converter.run) :=
  rfl

/-- Polynomial-time conversion of a complete public oracle response
list, including public pair parsing and the original recovery machine. -/
theorem coefficientTransportRecoveryPolynomialTime
    (P : Presentation d) (Q : Presentation e)
    (converter : Program Q.K P.K
      (valueBitEncoding Q) (valueBitEncoding P))
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeRecoveryInput Q) encodeNat
      (fun pair : List Bool × List Q.K =>
        reduction.recover
          (pair.1, pair.2.map converter.run))) := by
  let sourceBits := statementBitsBitEncoding
  let listBits := answerListBitEncoding Q
  let valueBits := valueBitEncoding Q
  let parser : Program (List Q.K) (List Q.K)
      listBits (listBitEncoding valueBits) :=
    bitizedStatementListToFramedProgram
      (encodeValue Q) (encodeValue_injective Q)
      (encodeValueList_injective Q)
      (wrapped_encodeValue Q)
  let pairParser := parser.mapSecond sourceBits
  have hparser : pairParser.run =
      (id : List Bool × List Q.K → List Bool × List Q.K) := by
    funext pair
    rcases pair with ⟨word, answers⟩
    rfl
  have hnoComma (word : List Bool) (symbol : Alphabet)
      (hsymbol : symbol ∈ encodeBits word) :
      symbol ≠ .comma := by
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
    cases bit <;> decide
  have hinput : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodeRecoveryInput Q)
        (prodBitEncoding sourceBits
          (listBitEncoding valueBits)).encode
        (id : List Bool × List Q.K →
          List Bool × List Q.K)) := by
    have hphysical := PublicPairUnpacker.pairPolytimeWitness
      encodeBits (encodeList (encodeValue Q))
      encodeBits_injective (encodeValueList_injective Q)
      hnoComma
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨hphysical⟩ pairParser.polytime
    rw [hparser] at h
    change Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeBits (encodeList (encodeValue Q)))
        (prodBitEncoding sourceBits
          (listBitEncoding valueBits)).encode
        (id : List Bool × List Q.K →
          List Bool × List Q.K))
    simpa [sourceBits, listBits, valueBits,
      Function.comp_def, id] using h
  let composed := coefficientTransportRecoveryProgram
    P Q converter reduction
  have hcomputed : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodeRecoveryInput Q)
        (bitizedEncoding encodeNat encodeNat_injective).encode
        (fun pair : List Bool × List Q.K =>
          reduction.recover
            (pair.1, pair.2.map converter.run))) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hinput composed.polytime
    have hrun : composed.run =
        (fun pair : List Bool × List Q.K =>
          reduction.recover
            (pair.1, pair.2.map converter.run)) := by
      funext pair
      exact coefficientTransportRecoveryProgram_run
        P Q converter reduction pair
    rw [hrun] at h
    simpa only [Function.comp_def, id_eq] using h
  simpa [Function.comp_def, id] using
    (TM2OutputSize.comp_polytime_witnesses hcomputed
      ⟨AlphabetDecodeMachine.unbitizeAnyWitness encodeNat⟩)

private theorem encodeTransportQueries
    (P : Presentation d) (Q : Presentation e)
    (inputEquiv : PlaneInput P ≃ PlaneInput Q)
    (hencode : ∀ input,
      encodePlaneInput Q (inputEquiv input) =
        encodePlaneInput P input)
    (queries : List (PlaneInput P)) :
    encodeList (encodePlaneInput Q)
        (queries.map inputEquiv) =
      encodeList (encodePlaneInput P) queries := by
  simp [encodeList, List.flatMap_map, hencode]

/-- Transport an exact challenge reduction when planar input words are
unchanged and a certified converter recovers old target answers from new
target answers. -/
noncomputable def TruthTableReduction.coefficientTransport
    (P : Presentation d) (Q : Presentation e)
    (inputEquiv : PlaneInput P ≃ PlaneInput Q)
    (hencode : ∀ input,
      encodePlaneInput Q (inputEquiv input) =
        encodePlaneInput P input)
    (converter : Program Q.K P.K
      (valueBitEncoding Q) (valueBitEncoding P))
    (hvalue : ∀ input : PlaneInput P,
      converter.run (holant Q.palette (inputEquiv input).val) =
        holant P.palette input.val)
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source) :
    TruthTableReduction Q source where
  queries input := (reduction.queries input).map inputEquiv
  recover pair :=
    reduction.recover
      (pair.1, pair.2.map converter.run)
  queriesPolynomialTime := by
    obtain ⟨machine⟩ := reduction.queriesPolynomialTime
    refine ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := ?_
    }⟩
    intro input
    simpa only [encodeTransportQueries P Q
      inputEquiv hencode] using machine.outputsFun input
  recoveryPolynomialTime :=
    coefficientTransportRecoveryPolynomialTime
      P Q converter reduction
  queryLengthBound := by
    obtain ⟨bound, hbound⟩ := reduction.queryLengthBound
    exact ⟨bound, fun input => by
      simpa only [encodeTransportQueries P Q
        inputEquiv hencode] using hbound input⟩
  responseLengthBound := by
    apply Q.responseLengthBound_of_queryLengthBound
      (fun input : List Bool =>
        (reduction.queries input).map inputEquiv)
    obtain ⟨bound, hbound⟩ := reduction.queryLengthBound
    exact ⟨bound, fun input => by
      simpa only [encodeTransportQueries P Q
        inputEquiv hencode] using hbound input⟩
  correct := by
    intro input
    have hanswers :
        (((reduction.queries input).map inputEquiv).map
          (fun query => holant Q.palette query.val)).map
            converter.run =
        (reduction.queries input).map
          (fun query => holant P.palette query.val) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro query _
      exact hvalue query
    rw [hanswers]
    exact reduction.correct input

end Undec.Core.Holant.Bridge
