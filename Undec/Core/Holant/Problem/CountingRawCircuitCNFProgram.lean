module

public import Undec.Core.Holant.Problem.CountingRawCircuitRowsProgram
public import Undec.Core.Holant.Complexity.Structured.FixedProgramList

/-!
# Physical raw CNF table writer for a typed circuit

The indexed gate clauses are followed by one positive unit clause
selecting the output gate. Every component is a structured standard
TM2 program with a polynomial-time witness.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.RawCircuitCNFProgram

open scoped Classical
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity

local notation "NatPair" => prodBitEncoding natBitEncoding natBitEncoding
local notation "NatList" => listBitEncoding natBitEncoding
local notation "Rows" => listBitEncoding NatList
local notation "Input" => prodBitEncoding NatPair Rows
local notation "Literal" => prodBitEncoding natBitEncoding boolBitEncoding
local notation "Clause" => listBitEncoding Literal
local notation "Clauses" => listBitEncoding Clause

private noncomputable def widths :
    Program ((ℕ × ℕ) × List (List ℕ)) (ℕ × ℕ)
      Input NatPair :=
  projectFirst NatPair Rows

private noncomputable def inputs :
    Program ((ℕ × ℕ) × List (List ℕ)) ℕ
      Input natBitEncoding :=
  (projectFirst natBitEncoding natBitEncoding).comp widths

private noncomputable def output :
    Program ((ℕ × ℕ) × List (List ℕ)) ℕ
      Input natBitEncoding :=
  (projectSecond natBitEncoding natBitEncoding).comp widths

private noncomputable def rows :
    Program ((ℕ × ℕ) × List (List ℕ)) (List (List ℕ))
      Input Rows :=
  projectSecond NatPair Rows

private noncomputable def gateClauses :
    Program ((ℕ × ℕ) × List (List ℕ))
      (List (List (ℕ × Bool))) Input Clauses :=
  RawCircuitRowsProgram.clauses.comp (inputs.fanout rows)

private noncomputable def outputLiteral :
    Program ((ℕ × ℕ) × List (List ℕ)) (ℕ × Bool)
      Input Literal :=
  (add.comp (inputs.fanout output)).fanout
    (constant Input boolBitEncoding true)

private noncomputable def outputClauses :
    Program ((ℕ × ℕ) × List (List ℕ))
      (List (List (ℕ × Bool))) Input Clauses :=
  listFixedPrograms Input Clause
    [listFixedPrograms Input Literal [outputLiteral]]

/-- A concrete polynomial-time standard TM2 writer for the numeric
Tseitin clause table of a typed circuit. -/
@[no_expose]
noncomputable def clauses :
    Program ((ℕ × ℕ) × List (List ℕ))
      (List (List (ℕ × Bool))) Input Clauses :=
  (appendFramedList Clause).comp
    (gateClauses.fanout outputClauses)

@[simp] theorem clauses_run
    (inputCount outputGate : ℕ)
    (gateRows : List (List ℕ)) :
    clauses.run ((inputCount, outputGate), gateRows) =
      RawCircuitRowsProgram.clauses.run
        (inputCount, gateRows) ++
        [[(inputCount + outputGate, true)]] := by
  simp [clauses, gateClauses, outputClauses,
    outputLiteral, inputs, output, rows, widths]

/-- Exact numeric Tseitin table equality on a typed circuit. -/
theorem clauses_typed_circuit {inputCount gates : ℕ}
    (circuit : SequentialBooleanCircuit inputCount gates) :
    clauses.run ((inputCount, circuit.output.val),
      circuit.rawGateRows) =
        rawCircuitCNF inputCount circuit.output.val
          circuit.rawGateRows := by
  rw [clauses_run,
    RawCircuitRowsProgram.clauses_typed_circuit]
  rfl

end Undec.Core.Holant.Problem.RawCircuitCNFProgram
