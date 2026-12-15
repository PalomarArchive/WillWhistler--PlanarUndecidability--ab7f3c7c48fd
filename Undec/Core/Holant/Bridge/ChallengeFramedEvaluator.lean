module

public import Undec.Core.Holant.Bridge.ChallengeFramedEncoding
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Bridge.ChallengeListReserializer.Run
public import Undec.Core.Holant.Bridge.ChallengeListDeserializer.Run
public import Undec.Core.Holant.Bridge.ChallengeReduction
public import Undec.Core.Holant.Statement.ResponseSize
public import Undec.Core.Holant.Complexity.Structured.FramedListMap

/-!
# List evaluation under the Boolean framed representation

The generic framed-list machine turns a Boolean-coded single-query evaluator
into a machine for an ordered list of queries. The fixed-field height theorem
supplies its required output-size certificate. The proved word transcoders
convert an actual statement `Γ'` evaluator to this Boolean representation.
The two list-level machines translate the complete query and answer
transcripts to and from the statement's bracketed encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity

/-- A statement evaluator can write the fixed-width Boolean encoding of its
exact answer. The input remains in the statement alphabet; input recoding is
a separate machine obligation. -/
theorem statementEvaluator_bitizedOutput {d : ℕ}
    (P : Presentation d)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePlaneInput P)
        (valueBitEncoding P).encode
        (fun query : PlaneInput P =>
          holant P.palette query.val)) := by
  let bound : Polynomial ℕ :=
    Polynomial.C P.answerLengthConstant +
      Polynomial.C P.answerLengthSlope * Polynomial.X
  have hbound (query : PlaneInput P) :
      (encodeValue P (holant P.palette query.val)).length ≤
        bound.eval (encodePlaneInput P query).length := by
    change (encodeValue P (holant P.palette query.val)).length ≤
      (Polynomial.C P.answerLengthConstant +
        Polynomial.C P.answerLengthSlope * Polynomial.X).eval
          (encodePlaneInput P query).length
    simpa only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] using
        P.answerLength_le_affine query
  simpa only [Function.comp_def, id_eq,
    valueBitEncoding] using
    (Undec.Core.Holant.Complexity.tm2Polytime_comp_of_output_length
      algorithm
      ⟨AlphabetMachine.bitizeOutputWitness
        (encodeValue P) (encodeValue_injective P)⟩
      bound hbound)

/-- Both alphabet conversions are explicit standard machines, so the
statement's `Γ'` evaluator also runs under the fixed-width Boolean input and
output encodings. -/
theorem statementEvaluator_bitized {d : ℕ}
    (P : Presentation d)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (planeInputBitEncoding P).encode
        (valueBitEncoding P).encode
        (fun query : PlaneInput P =>
          holant P.palette query.val)) := by
  have hinput (query : PlaneInput P) :
      (encodePlaneInput P query).length ≤
        Polynomial.X.eval
          ((planeInputBitEncoding P).encode query).length := by
    simp [planeInputBitEncoding, bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  simpa only [Function.comp_def, id_eq,
    planeInputBitEncoding] using
    (Undec.Core.Holant.Complexity.tm2Polytime_comp_of_output_length
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        (encodePlaneInput P) (encodePlaneInput_injective P)⟩
      (statementEvaluator_bitizedOutput P algorithm)
      Polynomial.X hinput)

set_option maxHeartbeats 800000 in
/-- A challenge evaluator and the integrated Boolean `InFP` endpoint are
equivalent for each fixed presentation. Both directions use proved finite
word transcoders and the fixed-field answer-size bound. -/
theorem hasPolynomialTimeAlgorithm_iff_inFP {d : ℕ}
    (P : Presentation d) :
    HasPolynomialTimeAlgorithm P ↔
      InFP (planeInputBitEncoding P) (valueBitEncoding P)
        (fun query : PlaneInput P => holant P.palette query.val) := by
  constructor
  · exact statementEvaluator_bitized P
  · intro bitizedAlgorithm
    have hinput (query : PlaneInput P) :
        ((planeInputBitEncoding P).encode query).length ≤
          (Polynomial.C 3 * Polynomial.X).eval
            (encodePlaneInput P query).length := by
      simp [planeInputBitEncoding, bitizedEncoding_encode,
        encodeAlphabetWord_length]
    have first :
        Nonempty
          (Turing.TM2ComputableInPolyTime
            (encodePlaneInput P)
            (valueBitEncoding P).encode
            (fun query : PlaneInput P =>
              holant P.palette query.val)) := by
      simpa [Function.comp_def, id] using
        (tm2Polytime_comp_of_output_length
          ⟨AlphabetMachine.bitizeOutputWitness
            (encodePlaneInput P) (encodePlaneInput_injective P)⟩
          bitizedAlgorithm
          (Polynomial.C 3 * Polynomial.X) hinput)
    let bound : Polynomial ℕ :=
      Polynomial.C (3 * P.answerLengthConstant) +
        Polynomial.C (3 * P.answerLengthSlope) * Polynomial.X
    have houtput (query : PlaneInput P) :
        ((valueBitEncoding P).encode
          (holant P.palette query.val)).length ≤
            bound.eval (encodePlaneInput P query).length := by
      have h := P.answerLength_le_affine query
      change (encodeAlphabetWord
        (encodeValue P (holant P.palette query.val))).length ≤
          bound.eval (encodePlaneInput P query).length
      rw [encodeAlphabetWord_length]
      simp only [bound, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      simp only [mul_assoc]
      omega
    change Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePlaneInput P) (encodeValue P)
        (fun query : PlaneInput P => holant P.palette query.val))
    simpa [Function.comp_def, id] using
      (tm2Polytime_comp_of_output_length
        first
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          (encodeValue P) (encodeValue_injective P)⟩
        bound houtput)

/-- Fixed-presentation answer growth, measured in the three-bit encoding of
each statement-alphabet symbol. -/
theorem bitizedEvaluatorOutputSize {d : ℕ}
    (P : Presentation d) :
    PolynomialOutputSize
      (planeInputBitEncoding P)
      (valueBitEncoding P)
      (fun query : PlaneInput P =>
        holant P.palette query.val) := by
  let C := P.answerLengthConstant
  let B := P.answerLengthSlope
  refine ⟨3 * (C + B), 1, ?_⟩
  intro query
  let n := (encodePlaneInput P query).length
  let a := (encodeValue P
    (holant P.palette query.val)).length
  have ha : a ≤ C + B * n :=
    P.answerLength_le_affine query
  simp only [BitEncoding.size, planeInputBitEncoding,
    valueBitEncoding, bitizedEncoding_encode,
    encodeAlphabetWord_length, pow_one]
  change 3 * a ≤ 3 * (C + B) * (3 * n + 1)
  have hstep : 3 * a ≤ 3 * C + 3 * B * n := by
    nlinarith
  have hnonneg : 0 ≤ 3 * C * (3 * n) + 2 * 3 * B * n + 3 * B :=
    Nat.zero_le _
  nlinarith

/-- Package a Boolean-coded single-query evaluator with the already proved
fixed-field output-size bound. -/
noncomputable def bitizedEvaluatorProgram {d : ℕ}
    (P : Presentation d)
    (evaluator : Nonempty
      (Turing.TM2ComputableInPolyTime
        (planeInputBitEncoding P).encode
        (valueBitEncoding P).encode
        (fun query : PlaneInput P =>
          holant P.palette query.val))) :
    Structured.Program
      (PlaneInput P) P.K
      (planeInputBitEncoding P)
      (valueBitEncoding P) where
  run := fun query => holant P.palette query.val
  outputSize := bitizedEvaluatorOutputSize P
  polytime := evaluator

/-- The copied, audited framed-list host evaluates every query in order.
This endpoint is for Boolean-framed lists; the challenge's bracketed `Γ'`
encoding has a separate, proved list-level reserializer. -/
theorem bitizedQueryListPolynomialTime {d : ℕ}
    (P : Presentation d)
    (evaluator : Nonempty
      (Turing.TM2ComputableInPolyTime
        (planeInputBitEncoding P).encode
        (valueBitEncoding P).encode
        (fun query : PlaneInput P =>
          holant P.palette query.val))) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (listBitEncoding (planeInputBitEncoding P)).encode
        (listBitEncoding (valueBitEncoding P)).encode
        (fun queries : List (PlaneInput P) =>
          queries.map (fun query => holant P.palette query.val))) := by
  exact (Undec.Core.Holant.Complexity.Structured.mapFramedList
    (bitizedEvaluatorProgram P evaluator)).polytime

/-- An actual statement evaluator lifts to an ordered-list solver in the
Boolean framed representation. -/
theorem statementQueryListPolynomialTime {d : ℕ}
    (P : Presentation d)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (listBitEncoding (planeInputBitEncoding P)).encode
        (listBitEncoding (valueBitEncoding P)).encode
        (fun queries : List (PlaneInput P) =>
          queries.map (fun query => holant P.palette query.val))) :=
  bitizedQueryListPolynomialTime P
    (statementEvaluator_bitized P algorithm)

/-- First reserialize a statement-encoded query list, then evaluate its
entries with the framed-list host. The output remains Boolean-framed. -/
theorem statementQueryList_toFramedAnswersPolynomialTime {d : ℕ}
    (P : Presentation d)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodeList (encodePlaneInput P))
        (listBitEncoding (valueBitEncoding P)).encode
        (fun queries : List (PlaneInput P) =>
          queries.map (fun query => holant P.palette query.val))) := by
  have hbound (queries : List (PlaneInput P)) :
      ((listBitEncoding (planeInputBitEncoding P)).encode queries).length ≤
        (Polynomial.C 6 * Polynomial.X).eval
          (encodeList (encodePlaneInput P) queries).length := by
    simpa [BitEncoding.size] using
      framedQuerySize_le_six_queryList_length P queries
  simpa only [Function.comp_def, id_eq] using
    (Undec.Core.Holant.Complexity.tm2Polytime_comp_of_output_length
      ⟨ListReserializer.queryListWitness P⟩
      (statementQueryListPolynomialTime P algorithm)
      (Polynomial.C 6 * Polynomial.X) hbound)

/-- The two transcript adapters and the framed-list evaluator lift one
statement evaluator to an ordered-list solver in the original `Γ'` format. -/
theorem statementQueryList_bracketedPolynomialTime {d : ℕ}
    (P : Presentation d)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodeList (encodePlaneInput P))
        (encodeList (encodeValue P))
        (fun queries : List (PlaneInput P) =>
          queries.map (fun query => holant P.palette query.val))) := by
  have hbound (queries : List (PlaneInput P)) :
      ((listBitEncoding (valueBitEncoding P)).encode
        (queries.map (fun query => holant P.palette query.val))).length ≤
        (Polynomial.C (6 * P.responseFactor) * Polynomial.X).eval
          (encodeList (encodePlaneInput P) queries).length := by
    let answers :=
      queries.map (fun query => holant P.palette query.val)
    calc
      ((listBitEncoding (valueBitEncoding P)).encode answers).length =
          (listBitEncoding (valueBitEncoding P)).size answers := rfl
      _ ≤ 6 * (encodeList (encodeValue P) answers).length :=
        framedAnswerSize_le_six_answerList_length P answers
      _ ≤ 6 * (P.responseFactor *
          (encodeList (encodePlaneInput P) queries).length) :=
        Nat.mul_le_mul_left 6 (P.responseList_length_le queries)
      _ = (Polynomial.C (6 * P.responseFactor) * Polynomial.X).eval
          (encodeList (encodePlaneInput P) queries).length := by
        simp [Nat.mul_assoc]
    all_goals exact le_rfl
  simpa [Function.comp_def, id] using
    (Undec.Core.Holant.Complexity.tm2Polytime_comp_of_output_length
      (statementQueryList_toFramedAnswersPolynomialTime P algorithm)
      (ListDeserializer.valueListWitness P)
      (Polynomial.C (6 * P.responseFactor) * Polynomial.X) hbound)

/-- A challenge reduction's original query generator therefore composes
with the framed-list evaluator using its stated transcript bound. -/
theorem TruthTableReduction.framedAnswersPolynomialTime
    {d : ℕ} {P : Presentation d}
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        encodeBits
        (listBitEncoding (valueBitEncoding P)).encode
        (fun input : List Bool =>
          (reduction.queries input).map
            (fun query => holant P.palette query.val))) := by
  obtain ⟨bound, hbound⟩ := reduction.queryLengthBound
  simpa only [Function.comp_def] using
    (Undec.Core.Holant.Complexity.tm2Polytime_comp_of_output_length
      reduction.queriesPolynomialTime
      (statementQueryList_toFramedAnswersPolynomialTime P algorithm)
      bound hbound)

/-- A reduction's existing statement-encoded query machine composes with
the fully bracketed list solver. -/
theorem TruthTableReduction.answersPolynomialTime
    {d : ℕ} {P : Presentation d}
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        encodeBits
        (encodeList (encodeValue P))
        (fun input : List Bool =>
          (reduction.queries input).map
            (fun query => holant P.palette query.val))) :=
  (TruthTableReduction.toPlanarFiniteQuery reduction).answersPolynomialTime
    (statementQueryList_bracketedPolynomialTime P algorithm)

/-- A reduction's query-length certificate also bounds the Boolean-framed
query transcript, so Boolean-coded query generation composes with the list
evaluator above. -/
theorem TruthTableReduction.bitizedAnswersPolynomialTime
    {d : ℕ} {P : Presentation d}
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source)
    (queriesPolynomialTime : Nonempty
      (Turing.TM2ComputableInPolyTime
        bitstringEncoding.encode
        (listBitEncoding (planeInputBitEncoding P)).encode
        reduction.queries))
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        bitstringEncoding.encode
        (listBitEncoding (valueBitEncoding P)).encode
        (fun input : List Bool =>
          (reduction.queries input).map
            (fun query => holant P.palette query.val))) := by
  obtain ⟨bound, hbound⟩ := reduction.queryLengthBound
  have hframed (input : List Bool) :
      ((listBitEncoding (planeInputBitEncoding P)).encode
        (reduction.queries input)).length ≤
      (Polynomial.C 6 * bound).eval
        (bitstringEncoding.encode input).length := by
    calc
      ((listBitEncoding (planeInputBitEncoding P)).encode
          (reduction.queries input)).length =
          (listBitEncoding (planeInputBitEncoding P)).size
            (reduction.queries input) := rfl
      _ ≤ 6 *
            (encodeList (encodePlaneInput P)
              (reduction.queries input)).length :=
          framedQuerySize_le_six_queryList_length P _
      _ ≤ 6 * bound.eval (encodeBits input).length :=
          Nat.mul_le_mul_left 6 (hbound input)
      _ ≤ (Polynomial.C 6 * bound).eval
            (bitstringEncoding.encode input).length := by
          simp [encodeBits_length]
    all_goals exact le_rfl
  simpa only [Function.comp_def] using
    (Undec.Core.Holant.Complexity.tm2Polytime_comp_of_output_length
      queriesPolynomialTime
      (statementQueryListPolynomialTime P algorithm)
      (Polynomial.C 6 * bound) hframed)

end Undec.Core.Holant.Bridge
