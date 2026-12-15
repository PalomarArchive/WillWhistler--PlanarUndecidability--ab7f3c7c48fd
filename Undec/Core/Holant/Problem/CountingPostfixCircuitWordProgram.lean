module

public import Undec.Core.Holant.Problem.CountingCircuitFieldsSerializer
public import Undec.Core.Holant.Problem.CountingWholeTableauPostfixAssembler
public import Undec.Core.Holant.Problem.CountingBooleanPostfixSize
public import Undec.Core.Holant.Problem.CountingUnaryCountTranscoder
public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedConversion
public import Undec.Core.Holant.Complexity.Structured.UnaryArithmetic
public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# Official circuit word from supplied postfix streams

The stream packet supplies the initial, transition and final Boolean
formula tokens. The physical assembler concatenates them, and the
threaded postfix machine emits actual numeric gate rows. One false
seed gate is inserted exactly as in the semantic circuit compiler.
The token frames pay for the public unary gate count; the public unary
input count is an explicit input resource.

Producing the stream packet from an arbitrary verifier input is a
separate obligation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PostfixCircuitWordProgram

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => ThreeCNF.bitizedUnaryCountEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "Rows" => listBitEncoding (listBitEncoding N)
local notation "Stack" => listBitEncoding N
local notation "StateBits" =>
  (prodBitEncoding (prodBitEncoding N Stack) Rows)
local notation "PacketBits" => (prodBitEncoding (prodBitEncoding L R) L)
local notation "InputBits" => (prodBitEncoding U PacketBits)

/-- Complete standard-TM2 program from an input-paid unary circuit
arity and the three supplied postfix stream families to the exact
official circuit word in its bitized alphabet encoding. -/
noncomputable def word :
    Program (ℕ × WholeTableauPostfixAssembler.Packet)
      (List Alphabet) InputBits alphabetWordBitEncoding := by
  let packet := projectSecond U PacketBits
  let inputCount := projectFirst U PacketBits
  let tokens := WholeTableauPostfixAssembler.program.comp packet
  let seed := constant InputBits StateBits
    ((1, []), [[0, 0, 0]])
  let state := BooleanExpression.PostfixStepProgram.run.comp
    (seed.fanout tokens)
  let header := (projectFirst (prodBitEncoding N Stack)
    Rows).comp state
  let stack := (projectSecond N Stack).comp header
  let rows := (projectSecond
    (prodBitEncoding N Stack) Rows).comp state
  let zero := constant InputBits N 0
  let outputGate := (selectFramedListGetD N 0).comp
    (zero.fanout stack)
  let tokenCountUnary := (framedListLengthUnary T).comp tokens
  let gateCountUnary := PublicUnaryCount.FramedToPublic.toPublic.comp
    (addUnary.comp
      ((constant InputBits unaryNatBitEncoding 1).fanout
        tokenCountUnary))
  exact CircuitFieldsSerializer.word.comp
    (inputCount.fanout
      (gateCountUnary.fanout (outputGate.fanout rows)))

@[simp] theorem word_run
    (inputCount : ℕ)
    (packet : WholeTableauPostfixAssembler.Packet) :
    let tokens := WholeTableauPostfixAssembler.program.run packet
    let state := BooleanExpression.PostfixStepProgram.run.run
      (((1, []), [[0, 0, 0]]), tokens)
    word.run (inputCount, packet) =
      CircuitFieldsDeserializer.circuitFieldsWord
        (inputCount,
          (1 + tokens.length,
            (state.1.2[0]?.getD 0, state.2))) := by
  rfl

/-- When the supplied physical streams are exactly those of a typed
Boolean expression, the machine prints its standalone circuit word. -/
theorem word_of_expression
    {inputs : ℕ}
    (expr : BooleanExpression inputs)
    (packet : WholeTableauPostfixAssembler.Packet)
    (hpacket : WholeTableauPostfixAssembler.program.run packet =
      expr.postfixTokens) :
    word.run (inputs, packet) =
      (BooleanExpression.closedCircuit expr).2.encode := by
  rw [word_run, hpacket,
    BooleanExpression.PostfixStepProgram.run_expression]
  simp only [BooleanExpression.postfix_length]
  rw [← CircuitFieldsDeserializer.circuitFieldsWord_typed
    (BooleanExpression.closedCircuit expr).2]
  simp [BooleanExpression.closedCircuit_gateCount,
    BooleanExpression.closedCircuit_output_val,
    BooleanExpression.closedCircuit_rawGateRows]

/-- The complete circuit serializer can deliver literal public
statement-alphabet symbols in polynomial time on its supplied packet. -/
theorem word_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (InputBits).encode
      (id : List Alphabet → List Alphabet)
      word.run) := by
  obtain ⟨constant, exponent, hbound⟩ := word.outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have houtput (input :
      ℕ × WholeTableauPostfixAssembler.Packet) :
      (alphabetWordBitEncoding.encode (word.run input)).length ≤
      bound.eval ((InputBits).encode input).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound input
  have hwitness := tm2Polytime_comp_of_output_length
    word.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound houtput
  simpa [Function.comp_def] using hwitness

end Undec.Core.Holant.Problem.PostfixCircuitWordProgram
