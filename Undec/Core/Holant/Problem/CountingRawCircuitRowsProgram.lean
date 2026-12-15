module

public import Undec.Core.Holant.Problem.CountingRawGateRowProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Physical indexed circuit-row clause writer

The physical row enumerator generates gate indices from frame positions.
The retained input count supplies the variable offset to each local
gate writer. Flattening joins the resulting clause blocks in gate order.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.RawCircuitRowsProgram

open scoped Classical
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity

local notation "NatList" => listBitEncoding natBitEncoding
local notation "Rows" => listBitEncoding NatList
local notation "Literal" => prodBitEncoding natBitEncoding boolBitEncoding
local notation "Clause" => listBitEncoding Literal
local notation "Clauses" => listBitEncoding Clause

/-- Serialize the clauses of one gate with its input count and row index. -/
noncomputable def indexedRow :
    Program (ℕ × (ℕ × List ℕ))
      (List (List (ℕ × Bool)))
      (prodBitEncoding natBitEncoding
        (prodBitEncoding natBitEncoding NatList))
      Clauses :=
  RawGateRowProgram.clauses.comp
    (associateLeftProduct natBitEncoding natBitEncoding NatList)

/-- Print all local clauses for the supplied numeric circuit rows.
The value of this program is total, while its exact agreement with
`rawCircuitCNF` is used only for typed gate rows. -/
noncomputable def clauses :
    Program (ℕ × List (List ℕ))
      (List (List (ℕ × Bool)))
      (prodBitEncoding natBitEncoding Rows)
      Clauses :=
  (flattenFramedList Clause).comp
    ((retainedWordRow indexedRow).comp
      ((enumerateFramedList NatList).mapSecond
        natBitEncoding))

@[simp] theorem clauses_run
    (inputs : ℕ) (rows : List (List ℕ)) :
    clauses.run (inputs, rows) =
      (rows.mapIdx fun index row =>
        RawGateRowProgram.clauses.run
          ((inputs, index), row)).flatten := by
  simp [clauses, indexedRow, List.mapIdx_eq_ofFn, List.map_ofFn,
    associateLeftProduct, Function.comp_def]

/-- On an actual typed circuit, the physical row writer agrees with
the numeric Tseitin compiler before its final output unit clause. -/
theorem clauses_typed_circuit {inputs gates : ℕ}
    (circuit : SequentialBooleanCircuit inputs gates) :
    clauses.run (inputs, circuit.rawGateRows) =
      (circuit.rawGateRows.mapIdx fun index row =>
        rawGateClauses inputs index row).flatten := by
  simp [clauses_run, SequentialBooleanCircuit.rawGateRows,
    List.mapIdx_eq_ofFn,
    RawGateRowProgram.clauses_typed_gate]

end Undec.Core.Holant.Problem.RawCircuitRowsProgram
