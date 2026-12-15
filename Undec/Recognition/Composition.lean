module

public import Undec.Network.PresentationHardness
public import Undec.Statement.Complexity
public import Undec.Core.Holant.Bridge.ChallengeFramedEvaluator
public import Undec.Core.Holant.Bridge.EncodedQueryComposition
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram
public import Undec.Core.Holant.Reduction.StructuredFiniteQueryFP
public import Undec.Medial.LoopHardness

/-! Composing an exact evaluator with a costed truth-table reduction. -/

@[expose] public section

namespace Undec.Recognition

open Undec.Core.Holant
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Reduction.Exact

private noncomputable def countBitEncoding : BitEncoding ℕ :=
  bitizedEncoding Statement.encodeNat Statement.encodeNat_injective

/-- Preserve a reduction's query list, recovery map and correctness while recoding both machines
to the structured Boolean interface. -/
private noncomputable def structuredReduction {Target Value : Type}
    {encodeTarget : Target → List Alphabet} {encodeAnswer : Value → List Alphabet}
    (targetInjective : Function.Injective encodeTarget)
    (answerInjective : Function.Injective encodeAnswer)
    (answerListInjective : Function.Injective (encodeList encodeAnswer))
    (wrapped : ∀ query, WrappedBracketWord (encodeTarget query))
    {source : List Bool → ℕ} {target : Target → Value}
    (R : EncodedFiniteQuery encodeBits encodeNat encodeTarget encodeAnswer source target) :
    StructuredFiniteQuery statementBitsBitEncoding (bitizedEncoding encodeTarget targetInjective)
      countBitEncoding (bitizedEncoding encodeAnswer answerInjective) source target where
  toFiniteQuery := R.toFiniteQuery
  queryProgram := bracketedQueryToFramedProgram
    encodeBits encodeTarget Statement.encodeBits_injective targetInjective
    wrapped R.queries R.queriesPolynomialTime R.queryLengthBound
  recoveryProgram := publicRecoveryProgram
    encodeBits encodeAnswer encodeNat Statement.encodeBits_injective answerInjective
    answerListInjective encodeNat_injective (fun xy => R.recover xy.1 xy.2)
    R.recoveryPolynomialTime
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

private theorem polytime_of_structuredReduction {Target Value : Type}
    {queryBits : BitEncoding Target} {answerBits : BitEncoding Value}
    {source : List Bool → ℕ} {target : Target → Value}
    (R : StructuredFiniteQuery statementBitsBitEncoding queryBits countBitEncoding answerBits
      source target) (evaluator : InFP queryBits answerBits target) :
    Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeNat source) := by
  have targetFP : Core.Planar.Complexity.FP
      (Core.Planar.Complexity.BitEncoding.ofLocal queryBits)
      (Core.Planar.Complexity.BitEncoding.ofLocal answerBits) target := evaluator
  have hbitized : InFP statementBitsBitEncoding countBitEncoding source :=
    R.fp_of_targetFP targetFP
  have hinput := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetMachine.bitizeOutputWitness encodeBits Statement.encodeBits_injective⟩
    hbitized
  simpa only [Function.comp_id, Function.id_comp] using
    TM2OutputSize.comp_polytime_witnesses hinput
      ⟨AlphabetDecodeMachine.unbitizeAnyWitness encodeNat⟩

/-- The fixed-palette evaluator has a Boolean-bit machine in the public code encoding.
The original evaluator supplies the bound for recoding its exact answers. -/
theorem evaluator_bitized {d : ℕ} (P : Presentation d) (algorithm : HasPolynomialTimeAlgorithm P) :
    InFP (bitizedEncoding (encodePlaneInput P) (encodePlaneInput_injective P))
      (bitizedEncoding (encodeValue P) (encodeValue_injective P))
      (fun query => holant P.palette query.val) := by
  have fromBits := AlphabetDecodeMachine.unbitizeInputWitness
    (encodePlaneInput P) (encodePlaneInput_injective P)
  have toBits := AlphabetMachine.bitizeOutputWitness (encodeValue P) (encodeValue_injective P)
  simpa only [InFP, PolytimeComputable, Function.comp_id, Function.id_comp] using
    TM2OutputSize.comp_polytime_witnesses
      (TM2OutputSize.comp_polytime_witnesses ⟨fromBits⟩ algorithm) ⟨toBits⟩

/-- A polynomial-time evaluator for the working presentation computes the source counting
function, including for presentations with the implicit equality label. -/
theorem polytime_of_truthTable {d : ℕ} {P : Presentation d}
    {source : List Bool → ℕ} (R : TruthTableReduction P source)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeNat source) := by
  have wrapped (query : PlaneInput P) : WrappedBracketWord (encodePlaneInput P query) := by
    simpa only [encodePlaneInput, encodeRawCode_toHolant] using
      wrapped_encodeRawCode query.val.toHolant
  let reduction : EncodedFiniteQuery encodeBits encodeNat (encodePlaneInput P) (encodeValue P)
      source (fun query => holant P.palette query.val) := {
    toFiniteQuery := ⟨R.queries, fun input answers => R.recover (input, answers), R.correct⟩
    queriesPolynomialTime := R.queriesPolynomialTime
    recoveryPolynomialTime := R.recoveryPolynomialTime
    queryLengthBound := R.queryLengthBound
    responseLengthBound := R.responseLengthBound }
  exact polytime_of_structuredReduction
    (structuredReduction (encodePlaneInput_injective P) (encodeValue_injective P)
      (Statement.encodeValueList_injective P.toHolant) wrapped reduction)
    (evaluator_bitized P algorithm)

/-- Costed truth-table hardness and tractability in one working presentation imply `FP = #P`. -/
theorem fpEqualsSharpP_of_workingEvaluator {d : ℕ} {P : Presentation d}
    (hard : TruthTableHard P) (algorithm : HasPolynomialTimeAlgorithm P) :
    FPEqualsSharpP := by
  intro problem
  obtain ⟨R⟩ := hard problem
  exact polytime_of_truthTable R algorithm

/-- Public tractability supplies the evaluator in the working presentation with the hardness
witness. -/
theorem fpEqualsSharpP_of_polynomialTime {d : ℕ} {P : Presentation d}
    (hard : TruthTableHard P)
    (tractable : P.denotation.PolynomialTime) : FPEqualsSharpP :=
  fpEqualsSharpP_of_workingEvaluator hard (tractable.2 P rfl)

/-- The medial hardness witness and its recovery machine can be run with an exact loop evaluator. -/
theorem fpEqualsSharpP_of_loopEvaluator {d : ℕ} {P : Statement.Presentation d}
    {L : Medial.RowLabels P 1} (T : Medial.RowTables L 1 1) (hd : 2 ≤ d)
    (algorithm : Statement.HasPolynomialTimeAlgorithm P) : FPEqualsSharpP := by
  intro problem
  obtain ⟨R⟩ := Medial.loopHardnessWitness T hd problem.toHolant
  exact polytime_of_structuredReduction
    (structuredReduction (Statement.encodePlaneInput_injective P) (Statement.encodeValue_injective P)
      (Statement.encodeValueList_injective P) (wrapped_encodePlaneInput P) R)
    (statementEvaluator_bitized P algorithm)

end Undec.Recognition
