module

public import Undec.Core.Holant.Problem.CountingCircuitFieldsDeserializer
public import Undec.Core.Holant.Problem.CountingRawCircuitExactCNFWordProgram

/-!
# Public circuit-word to exact-three-CNF machine

The canonical source word is parsed physically. Its two public unary
widths pay for both the binary input offset and the unary variable
count. The parsed rows feed the physical Tseitin and exactification
writers. The resulting machine has polynomial time in the complete
official source word, including both unary widths.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.CircuitExactCNFMachine

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "U" => ThreeCNF.bitizedUnaryCountEncoding
local notation "N" => natBitEncoding
local notation "Rows" => listBitEncoding (listBitEncoding N)
local notation "ParsedBits" =>
  prodBitEncoding U (prodBitEncoding U (prodBitEncoding N Rows))

private noncomputable def getInputUnary :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ)))) ℕ
      ParsedBits U :=
  projectFirst U (prodBitEncoding U (prodBitEncoding N Rows))

private noncomputable def getTail :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (ℕ × (ℕ × List (List ℕ)))
      ParsedBits (prodBitEncoding U (prodBitEncoding N Rows)) :=
  projectSecond U (prodBitEncoding U (prodBitEncoding N Rows))

private noncomputable def getGateUnary :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ)))) ℕ
      ParsedBits U :=
  (projectFirst U (prodBitEncoding N Rows)).comp getTail

private noncomputable def getOutputRows :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (ℕ × List (List ℕ))
      ParsedBits (prodBitEncoding N Rows) :=
  (projectSecond U (prodBitEncoding N Rows)).comp getTail

private noncomputable def getOutput :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ)))) ℕ
      ParsedBits N :=
  (projectFirst N Rows).comp getOutputRows

private noncomputable def getRows :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (List (List ℕ)) ParsedBits Rows :=
  (projectSecond N Rows).comp getOutputRows

private noncomputable def variableCount :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ)))) ℕ
      ParsedBits U :=
  PublicUnaryCount.addPublicUnary.comp
    (getInputUnary.fanout getGateUnary)

private noncomputable def circuitTable :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      ((ℕ × ℕ) × List (List ℕ))
      ParsedBits
      (prodBitEncoding (prodBitEncoding N N) Rows) :=
  ((PublicUnaryCount.toBinary.comp getInputUnary).fanout
    getOutput).fanout getRows

/-- Physically route parsed public circuit fields to the structured
exact-three-CNF writer. -/
@[no_expose]
noncomputable def writerInput :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (ℕ × ((ℕ × ℕ) × List (List ℕ)))
      ParsedBits
      (prodBitEncoding U
        (prodBitEncoding (prodBitEncoding N N) Rows)) :=
  variableCount.fanout circuitTable

@[simp] theorem writerInput_run
    (inputCount gateCount outputGate : ℕ)
    (gateRows : List (List ℕ)) :
    writerInput.run
      (inputCount, (gateCount, (outputGate, gateRows))) =
      (inputCount + gateCount,
        ((inputCount, outputGate), gateRows)) := by
  simp [writerInput, variableCount, circuitTable,
    getInputUnary, getGateUnary, getTail,
    getOutput, getOutputRows, getRows]

/-- Checked bitized writer from the complete official numeric circuit
word to the exact-three-CNF public word. -/
noncomputable def word :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (List Alphabet)
      CircuitFieldsDeserializer.CircuitFieldsBitized
      alphabetWordBitEncoding :=
  RawCircuitExactCNFWordProgram.word.comp
    (writerInput.comp CircuitFieldsDeserializer.parse)

/-- Exact output on any well-typed sequential Boolean circuit. -/
theorem word_typed_circuit
    {inputCount gates : ℕ}
    (circuit : SequentialBooleanCircuit inputCount gates) :
    word.run (inputCount,
      (gates, (circuit.output.val, circuit.rawGateRows))) =
      circuit.toThreeCNF.exactify.encode := by
  change RawCircuitExactCNFWordProgram.word.run
    (writerInput.run
      (CircuitFieldsDeserializer.parse.run
        (inputCount,
          (gates, (circuit.output.val, circuit.rawGateRows))))) = _
  rw [CircuitFieldsDeserializer.parse_run,
    writerInput_run,
    RawCircuitExactCNFWordProgram.word_eq_toExactThreeCNF_encode]

/-- The assembled machine reads the literal public circuit word and
prints literal Γ′ symbols in polynomial time. -/
theorem word_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      CircuitFieldsDeserializer.circuitFieldsWord
      (id : List Alphabet → List Alphabet)
      word.run) := by
  have hinput (fields :
      ℕ × (ℕ × (ℕ × List (List ℕ)))) :
      (CircuitFieldsDeserializer.CircuitFieldsBitized.encode
        fields).length ≤
      (Polynomial.C 3 * Polynomial.X).eval
        (CircuitFieldsDeserializer.circuitFieldsWord
          fields).length := by
    simp [CircuitFieldsDeserializer.CircuitFieldsBitized,
      Polynomial.eval_mul]
  have hbitized : Nonempty (Turing.TM2ComputableInPolyTime
      CircuitFieldsDeserializer.circuitFieldsWord
      CircuitFieldsDeserializer.CircuitFieldsBitized.encode
      (id : ℕ × (ℕ × (ℕ × List (List ℕ))) →
        ℕ × (ℕ × (ℕ × List (List ℕ))))) :=
    ⟨AlphabetMachine.bitizeOutputWitness
      CircuitFieldsDeserializer.circuitFieldsWord
      CircuitFieldsDeserializer.circuitFieldsWord_injective⟩
  obtain ⟨constant, exponent, hbound⟩ := word.outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have houtput (fields :
      ℕ × (ℕ × (ℕ × List (List ℕ)))) :
      (alphabetWordBitEncoding.encode
        (word.run fields)).length ≤
      bound.eval
        (CircuitFieldsDeserializer.CircuitFieldsBitized.encode
          fields).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound fields
  have hdecoded := tm2Polytime_comp_of_output_length
    word.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound houtput
  have hwhole := tm2Polytime_comp_of_output_length
    hbitized hdecoded
    (Polynomial.C 3 * Polynomial.X) hinput
  simpa [Function.comp_def] using hwhole

/-- The actual official circuit-to-exact-three-CNF transduction,
including its public input and output encodings, is polynomial-time. -/
theorem typed_circuit_to_exact_polytime
    (inputCount gates : ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (SequentialBooleanCircuit.encode :
        SequentialBooleanCircuit inputCount gates →
          List Alphabet)
      ThreeCNF.ExactThreeCNF.encode
      (fun circuit : SequentialBooleanCircuit inputCount gates =>
        circuit.toThreeCNF.exactify)) := by
  let raw := Classical.choice word_public_polytime
  exact ⟨{
    tm := raw.tm
    inputAlphabet := raw.inputAlphabet
    outputAlphabet := raw.outputAlphabet
    time := raw.time
    outputsFun := by
      intro circuit
      have h := raw.outputsFun
        (inputCount,
          (gates,
            (circuit.output.val, circuit.rawGateRows)))
      simpa [CircuitFieldsDeserializer.circuitFieldsWord_typed,
        word_typed_circuit] using h
  }⟩

end Undec.Core.Holant.Problem.CircuitExactCNFMachine
