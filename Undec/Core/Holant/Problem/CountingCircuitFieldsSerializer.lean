module

public import Undec.Core.Holant.Problem.CountingCircuitFieldsDeserializer
public import Undec.Core.Holant.Bridge.ChallengeRowSerializer
public import Undec.Core.Holant.Problem.CountingExactThreeRawCNFFormulaSerializer
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# Physical serializer for the official circuit word

The input and gate counts are supplied in their public unary encodings.
The output gate index and gate rows use canonical binary natural frames.
The finite pair and list punctuation machines then produce the exact
official circuit word in the fixed statement-alphabet bit encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.CircuitFieldsSerializer

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => ThreeCNF.bitizedUnaryCountEncoding
local notation "B" => alphabetWordBitEncoding
local notation "Rows" => listBitEncoding (listBitEncoding N)
local notation "Fields" =>
  (prodBitEncoding U (prodBitEncoding U (prodBitEncoding N Rows)))

/-- The existing pair-punctuation machine applied to two already
bitized complete statement words. -/
noncomputable def pairWords :
    Program (List Alphabet × List Alphabet) (List Alphabet)
      (prodBitEncoding B B) B where
  run := encodePair id id
  outputSize := by
    refine ⟨9, 1, ?_⟩
    intro pair
    have h := encodePair_length id id pair
    simp only [alphabetWordBitEncoding_size,
      prodBitEncoding_size, pow_one, id_eq] at h ⊢
    omega
  polytime := by
    let witness := RecoveryPairMachine.pairWitness
    exact ⟨{
      tm := witness.tm
      inputAlphabet := witness.inputAlphabet
      outputAlphabet := witness.outputAlphabet
      time := witness.time
      outputsFun := by
        intro pair
        simpa [alphabetWordBitEncoding,
          prodBitEncoding] using witness.outputsFun pair
    }⟩

@[simp] theorem pairWords_run
    (first second : List Alphabet) :
    pairWords.run (first, second) =
      encodePair id id (first, second) := rfl

/-- Reinterpret the checked canonical-natural converter as a complete
statement word producer. -/
noncomputable def naturalWord :
    Program ℕ (List Alphabet) N B where
  run := encodeNat
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := encodeNat)
      (raw := naturalToBitizedProgram.outputSize)
    · intro number; rfl
    · intro number; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := encodeNat)
      (raw := naturalToBitizedProgram.polytime)
    · intro number; rfl
    · intro number; rfl

/-- The public unary word is already physically present in its bitized
form; changing the semantic output type does not print extra symbols. -/
noncomputable def unaryWord :
    Program ℕ (List Alphabet) U B where
  run := ThreeCNF.encodeUnaryCount
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := ThreeCNF.encodeUnaryCount)
      (raw := (Program.identity U).outputSize)
    · intro number; rfl
    · intro number; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := ThreeCNF.encodeUnaryCount)
      (raw := (Program.identity U).polytime)
    · intro number; rfl
    · intro number; rfl

/-- A canonical binary-natural row becomes its exact public list word. -/
noncomputable def naturalListWord :
    Program (List ℕ) (List Alphabet)
      (listBitEncoding N) B where
  run := encodeList encodeNat
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := encodeList encodeNat)
      (raw := naturalListSerializerProgram.outputSize)
    · intro row; rfl
    · intro row; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := encodeList encodeNat)
      (raw := naturalListSerializerProgram.polytime)
    · intro row; rfl
    · intro row; rfl

/-- Nested framed gate rows become the exact nested public list word. -/
noncomputable def gateRowsWord :
    Program (List (List ℕ)) (List Alphabet)
      Rows B :=
  (statementWordListSerializerProgram.comp
    (mapFramedList naturalListWord)).transport
      (encodeList (encodeList encodeNat))
      (by intro rows
          simp [statementWordListSerializerProgram,
            naturalListWord, encodeList, List.flatMap_map])

@[simp] theorem gateRowsWord_run
    (rows : List (List ℕ)) :
    gateRowsWord.run rows =
      encodeList (encodeList encodeNat) rows := rfl

/-- Attach the numeric output gate to the complete gate-row word. -/
noncomputable def outputRowsWord :
    Program (ℕ × List (List ℕ)) (List Alphabet)
      (prodBitEncoding N Rows) B :=
  pairWords.comp (naturalWord.parallel gateRowsWord)

/-- Attach the source-paid unary gate count. -/
noncomputable def gateFieldsWord :
    Program (ℕ × (ℕ × List (List ℕ))) (List Alphabet)
      (prodBitEncoding U (prodBitEncoding N Rows)) B :=
  pairWords.comp
    (unaryWord.parallel outputRowsWord)

/-- Complete source-paid official circuit-field serializer. -/
noncomputable def word :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (List Alphabet) Fields B :=
  pairWords.comp
    (unaryWord.parallel gateFieldsWord)

@[simp] theorem word_run
    (inputCount gateCount outputGate : ℕ)
    (gateRows : List (List ℕ)) :
    word.run (inputCount,
      (gateCount, (outputGate, gateRows))) =
      CircuitFieldsDeserializer.circuitFieldsWord
        (inputCount,
          (gateCount, (outputGate, gateRows))) := rfl

/-- The physical serializer prints the exact official word of every
typed sequential Boolean circuit when its two unary widths are paid. -/
theorem word_typed_circuit
    {inputs gates : ℕ}
    (circuit : SequentialBooleanCircuit inputs gates) :
    word.run (inputs,
      (gates, (circuit.output.val,
        circuit.rawGateRows))) = circuit.encode := by
  rw [word_run,
    CircuitFieldsDeserializer.circuitFieldsWord_typed]

/-- The bitized output can also be delivered as literal statement
alphabet symbols in polynomial time. -/
theorem word_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (Fields).encode
      (id : List Alphabet → List Alphabet)
      word.run) := by
  obtain ⟨constant, exponent, hbound⟩ := word.outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have houtput (fields :
      ℕ × (ℕ × (ℕ × List (List ℕ)))) :
      ((B).encode (word.run fields)).length ≤
      bound.eval ((Fields).encode fields).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound fields
  have hwitness := tm2Polytime_comp_of_output_length
    word.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound houtput
  simpa [Function.comp_def] using hwitness

end Undec.Core.Holant.Problem.CircuitFieldsSerializer
