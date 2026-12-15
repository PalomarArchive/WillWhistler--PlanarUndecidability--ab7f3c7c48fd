module

public import Undec.Core.Holant.Problem.CountingRawCircuitCNFProgram
public import Undec.Core.Holant.Problem.CountingExactThreeRawCNFExactifyMachine

/-!
# Physical circuit-to-exact-three-CNF writer on structured input

The checked numeric Tseitin table writer feeds the checked clause
exactification program. The variable count remains an explicit unary
input, paid for by its own physical word. This module supplies both a
bitized writer and a literal Γ′ output TM2 theorem.

Parsing the canonical circuit word and forming the unary count from
its two unary width fields remain separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.RawCircuitExactCNFWordProgram

open scoped Classical
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Statement

local notation "NatPair" => prodBitEncoding natBitEncoding natBitEncoding
local notation "NatList" => listBitEncoding natBitEncoding
local notation "Rows" => listBitEncoding NatList
local notation "CircuitBits" => prodBitEncoding NatPair Rows
local notation "CountedCircuitBits" =>
  prodBitEncoding ThreeCNF.bitizedUnaryCountEncoding CircuitBits

/-- Physical exact-three-CNF public-word writer with a supplied unary
variable count. -/
noncomputable def word :
    Program (ℕ × ((ℕ × ℕ) × List (List ℕ)))
      (List Alphabet) CountedCircuitBits
        Undec.Core.Holant.Bridge.alphabetWordBitEncoding :=
  ThreeCNF.rawExactCNFFieldsProgram.comp
    ((Program.identity ThreeCNF.bitizedUnaryCountEncoding).parallel
      RawCircuitCNFProgram.clauses)

@[simp] theorem word_run
    (variableCount inputCount outputGate : ℕ)
    (gateRows : List (List ℕ)) :
    word.run (variableCount,
      ((inputCount, outputGate), gateRows)) =
      ThreeCNF.rawExactCNFWord variableCount
        (RawCircuitCNFProgram.clauses.run
          ((inputCount, outputGate), gateRows)) := by
  change ThreeCNF.rawExactCNFFieldsProgram.run
    (variableCount, RawCircuitCNFProgram.clauses.run
      ((inputCount, outputGate), gateRows)) = _
  rw [ThreeCNF.rawExactCNFFieldsProgram_run]

/-- On typed circuits, the output is exactly the public word of the
parsimonious exact-three-CNF construction. -/
theorem word_eq_toExactThreeCNF_encode
    {inputCount gates : ℕ}
    (circuit : SequentialBooleanCircuit inputCount gates) :
    word.run (inputCount + gates,
      ((inputCount, circuit.output.val),
        circuit.rawGateRows)) =
      circuit.toThreeCNF.exactify.encode := by
  rw [word_run, RawCircuitCNFProgram.clauses_typed_circuit]
  exact circuit.rawCircuitExactCNFWord_eq_toExactThreeCNF_encode

/-- A standard two-tape polynomial-time machine prints literal Γ′
symbols from the complete structured input, including the supplied
unary variable count. -/
theorem word_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (CountedCircuitBits).encode
      (id : List Alphabet → List Alphabet)
      word.run) := by
  obtain ⟨constant, exponent, hbound⟩ := word.outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have hmiddle (input :
      ℕ × ((ℕ × ℕ) × List (List ℕ))) :
      (Undec.Core.Holant.Bridge.alphabetWordBitEncoding.encode
        (word.run input)).length ≤
      bound.eval ((CountedCircuitBits).encode input).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound input
  have hwitness := tm2Polytime_comp_of_output_length
    word.polytime
    ⟨Undec.Core.Holant.Bridge.AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound hmiddle
  simpa [Function.comp_def] using hwitness

end Undec.Core.Holant.Problem.RawCircuitExactCNFWordProgram
