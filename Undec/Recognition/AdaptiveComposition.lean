module

public import Undec.Recognition.Composition
public import Undec.Recognition.AdaptiveOptions
public import Undec.Recognition.AdaptiveSchedule
public import Undec.Recognition.WrappedListEncoding
public import Undec.Core.Holant.Complexity.Structured.CappedThreadFold

/-! Running a polynomially bounded adaptive oracle reduction with an exact evaluator. -/

@[expose] public section

namespace Undec.Recognition

open Core.Holant
open Core.Holant.Bridge
open Core.Holant.Complexity
open Core.Holant.Complexity.Structured
open Core.Holant.Complexity.TM2ThreadedListFold
open Core.Holant.Complexity.TM2OutputSize

variable {d : ℕ} {P : Presentation d} {source : List Bool → ℕ}

private abbrev evaluator (P : Presentation d) (query : PlaneInput P) : P.K :=
  holant P.palette query.val

private abbrev AdaptiveState (P : Presentation d) := List Bool × List (List P.K)

private theorem wrapped_query (query : PlaneInput P) : WrappedBracketWord (encodePlaneInput P query) := by
  simpa only [encodePlaneInput, encodeRawCode_toHolant] using wrapped_encodeRawCode query.val.toHolant

private theorem queryList_injective (P : Presentation d) :
    Function.Injective (encodeList (encodePlaneInput P)) :=
  encodeList_injective_of_wrapped _ (encodePlaneInput_injective P) wrapped_query

private theorem valueList_injective (P : Presentation d) :
    Function.Injective (encodeList (encodeValue P)) :=
  Statement.encodeValueList_injective P.toHolant

private theorem transcript_injective (P : Presentation d) :
    Function.Injective (encodeList (encodeList (encodeValue P))) :=
  encodeList_injective_of_wrapped _ (valueList_injective P) fun batch =>
    wrapped_encodeList _ batch (fun value _ => bracketWord_encodeValue P.toHolant value)

private noncomputable def batchBits (P : Presentation d) : BitEncoding (List P.K) :=
  bitizedEncoding (encodeList (encodeValue P)) (valueList_injective P)

private noncomputable def stateBits (P : Presentation d) : BitEncoding (AdaptiveState P) :=
  prodBitEncoding statementBitsBitEncoding (listBitEncoding (batchBits P))

private noncomputable def queryBatchBits (P : Presentation d) : BitEncoding (List (PlaneInput P)) :=
  bitizedEncoding (encodeList (encodePlaneInput P)) (queryList_injective P)

private noncomputable def batchEvaluator (P : Presentation d) (algorithm : HasPolynomialTimeAlgorithm P) :
    Program (List (PlaneInput P)) (List P.K) (queryBatchBits P) (batchBits P) :=
  (framedListToBitizedStatementProgram (encodeValue P) (encodeValue_injective P) (valueList_injective P)).comp
    ((mapFramedList (Program.ofPolytime _ _ (evaluator P) (evaluator_bitized P algorithm))).comp
      (bitizedStatementListToFramedProgram (encodePlaneInput P) (encodePlaneInput_injective P)
        (queryList_injective P) wrapped_query))

private noncomputable def roundProgram (R : AdaptiveOracleReduction P (evaluator P) source)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Program (AdaptiveState P) (AdaptiveState P) (stateBits P) (stateBits P) := by
  let word := encodeList (encodePlaneInput P)
  let next := publicRecoveryProgram encodeBits (encodeList (encodeValue P)) (encodeOption word)
    Statement.encodeBits_injective (valueList_injective P) (transcript_injective P)
    (encodeOption_injective (queryList_injective P)) R.next R.nextPolynomialTime
  let batches := (optionStatementListProgram word (queryList_injective P)).comp next
  let answers := (mapFramedList (batchEvaluator P algorithm)).comp batches
  let first := projectFirst statementBitsBitEncoding (listBitEncoding (batchBits P))
  let earlier := projectSecond statementBitsBitEncoding (listBitEncoding (batchBits P))
  exact first.fanout ((appendFramedList (batchBits P)).comp (earlier.fanout answers))

private theorem roundProgram_run (R : AdaptiveOracleReduction P (evaluator P) source)
    (algorithm : HasPolynomialTimeAlgorithm P) (s : AdaptiveState P) :
    (roundProgram R algorithm).run s =
      (s.1, s.2 ++ (R.next s).toList.map (fun batch => batch.map (evaluator P))) := by
  rfl

private noncomputable def roundStep (R : AdaptiveOracleReduction P (evaluator P) source)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Program (AdaptiveState P × Unit) (AdaptiveState P)
      (prodBitEncoding (stateBits P) unitBitEncoding) (stateBits P) :=
  (roundProgram R algorithm).comp (projectFirst (stateBits P) unitBitEncoding)

private theorem roundStep_prefix (R : AdaptiveOracleReduction P (evaluator P) source)
    (algorithm : HasPolynomialTimeAlgorithm P) (input : List Bool) (rounds : List Unit) :
    stateAfter (roundStep R algorithm).run (input, []) rounds =
      (input, adaptiveAnswerTrace R.next (evaluator P) input rounds.length) := by
  induction rounds using List.reverseRecOn with
  | nil => rfl
  | append_singleton previous entry ih =>
    rw [stateAfter_append_singleton, ih, List.length_append, List.length_singleton]
    rw [show (roundStep R algorithm).run
        ((input, adaptiveAnswerTrace R.next (evaluator P) input previous.length), entry) =
      (roundProgram R algorithm).run (input, adaptiveAnswerTrace R.next (evaluator P) input previous.length) from rfl,
      roundProgram_run, adaptiveAnswerTrace]
    cases R.next (input, adaptiveAnswerTrace R.next (evaluator P) input previous.length) <;> simp

private theorem stateBits_size_le (s : AdaptiveState P) : (stateBits P).size s ≤
    6 * s.1.length + 1 + 6 * (encodeList (encodeList (encodeValue P)) s.2).length := by
  have bits (input : List Bool) : statementBitsBitEncoding.size input = 3 * input.length := by
    simp [statementBitsBitEncoding, Statement.encodeBits]
  rw [stateBits, prodBitEncoding_size, bits]
  rw [show 2 * (3 * s.1.length) = 6 * s.1.length by omega]
  exact Nat.add_le_add_left (bitizedList_size_le_six_encodeList_length _ (valueList_injective P) s.2) _

/-- A polynomial-time evaluator discharges all oracle calls of a bounded adaptive reduction. -/
theorem polytime_of_adaptive
    (R : AdaptiveOracleReduction P (fun query => holant P.palette query.val) source)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeNat source) := by
  obtain ⟨bound, responses⟩ := R.responseLengthBound
  let cap : Polynomial ℕ := Polynomial.C 6 * (Polynomial.X + bound) + 1
  let capProgram := (fixedNaturalPolynomialEval cap).comp (physicalEncodingSizeUnary bitstringEncoding)
  let schedule := roundSchedule R.roundPolynomial
  let initial := rawBitsToStatementProgram.fanout (constant bitstringEncoding (listBitEncoding (batchBits P)) [])
  let prepare := (capProgram.fanout initial).fanout schedule
  let step := roundStep R algorithm
  let fold := cappedThreadFold (stateBits P) unitBitEncoding step ([], [])
  let countBits := bitizedEncoding encodeNat encodeNat_injective
  let recovery := publicRecoveryProgram encodeBits (encodeList (encodeValue P)) encodeNat
    Statement.encodeBits_injective (valueList_injective P) (transcript_injective P)
    encodeNat_injective R.recover R.recoveryPolynomialTime
  let strip := projectSecond unaryNatBitEncoding (stateBits P)
  let run := recovery.comp (strip.comp (fold.comp prepare))
  have correct (input : List Bool) : run.run input = source input := by
    have prepared : prepare.run input =
        ((cap.eval input.length, (input, [])), List.replicate (R.roundPolynomial.eval input.length) ()) := by
      simp [prepare, capProgram, initial, schedule]
    have prefixBound (before after : List Unit)
        (split : List.replicate (R.roundPolynomial.eval input.length) () = before ++ after) :
        (stateBits P).size (stateAfter step.run (input, []) before) ≤ cap.eval input.length := by
      have length : before.length ≤ R.roundPolynomial.eval input.length := by
        have count := congrArg List.length split
        simp only [List.length_replicate, List.length_append] at count
        omega
      rw [roundStep_prefix]
      have size := stateBits_size_le (P := P) (input, adaptiveAnswerTrace R.next (evaluator P) input before.length)
      simp only [cap, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      have response : (encodeList (encodeList (encodeValue P))
          (adaptiveAnswerTrace R.next (evaluator P) input before.length)).length ≤ bound.eval input.length :=
        responses input before.length length
      dsimp only at size
      omega
    have folded := cappedThreadFold_run_of_prefixBound (stateBits P) unitBitEncoding step ([], [])
      (input, []) (cap.eval input.length) (List.replicate (R.roundPolynomial.eval input.length) ()) prefixBound
    change R.recover (fold.run (prepare.run input)).2 = source input
    rw [prepared]
    change R.recover ((cappedThreadFold (stateBits P) unitBitEncoding step ([], [])).run
      ((cap.eval input.length, (input, [])), List.replicate (R.roundPolynomial.eval input.length) ())).2 = source input
    rw [folded, foldWords_eq_stateAfter, roundStep_prefix, List.length_replicate]
    exact R.correct input
  let solved := (run.transport source correct).comp statementBitsToRawProgram
  have bitized : Nonempty (Turing.TM2ComputableInPolyTime encodeBits countBits.encode source) := by
    simpa only [solved, countBits, Program.comp_run, Program.transport_run, statementBitsToRawProgram_run,
      Function.comp_def, id_eq] using comp_polytime_witnesses
      ⟨AlphabetMachine.bitizeOutputWitness encodeBits Statement.encodeBits_injective⟩ solved.polytime
  simpa only [Function.comp_id, Function.id_comp] using comp_polytime_witnesses bitized
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness encodeNat⟩

/-- Tractability and general Turing hardness in the same presentation give `FP = #P`. -/
theorem fpEqualsSharpP_of_turingHard (hard : IsTuringHard P) (algorithm : HasPolynomialTimeAlgorithm P) :
    FPEqualsSharpP := by
  intro problem
  obtain truthTable | adaptive := hard problem
  · obtain ⟨R⟩ := truthTable
    exact polytime_of_truthTable R algorithm
  · obtain ⟨R⟩ := adaptive
    exact polytime_of_adaptive R algorithm

end Undec.Recognition
