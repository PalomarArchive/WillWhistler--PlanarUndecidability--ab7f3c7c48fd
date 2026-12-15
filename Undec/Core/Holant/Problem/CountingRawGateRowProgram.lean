module

public import Undec.Core.Holant.Problem.CountingRawGateClausesProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Physical parser and Tseitin writer for one numeric gate row

The raw circuit format stores each gate as a framed list of naturals.
This program selects its three fields, dispatches on the gate tag, and
prints the local clauses. Its correctness theorem is restricted to the
five well-formed rows produced by the typed circuit encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.RawGateRowProgram

open scoped Classical
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity
open RawGateClausesProgram

local notation "NatPair" => prodBitEncoding natBitEncoding natBitEncoding
local notation "NatList" => listBitEncoding natBitEncoding
local notation "RowInput" => prodBitEncoding NatPair NatList
local notation "NatTriple" => prodBitEncoding NatPair natBitEncoding
local notation "NatQuad" => prodBitEncoding NatTriple natBitEncoding
local notation "Literal" => prodBitEncoding natBitEncoding boolBitEncoding
local notation "Clause" => listBitEncoding Literal
local notation "Clauses" => listBitEncoding Clause

noncomputable def base :
    Program ((ℕ × ℕ) × List ℕ) (ℕ × ℕ)
      RowInput NatPair :=
  projectFirst NatPair NatList

noncomputable def row :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      RowInput NatList :=
  projectSecond NatPair NatList

/-- Read a field of the framed row, defaulting to zero outside it. -/
noncomputable def field (offset : ℕ) :
    Program ((ℕ × ℕ) × List ℕ) ℕ
      RowInput natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    ((constant RowInput natBitEncoding offset).fanout row)

noncomputable def triple :
    Program ((ℕ × ℕ) × List ℕ) ((ℕ × ℕ) × ℕ)
      RowInput NatTriple :=
  base.fanout (field 1)

noncomputable def quad :
    Program ((ℕ × ℕ) × List ℕ)
      (((ℕ × ℕ) × ℕ) × ℕ)
      RowInput NatQuad :=
  triple.fanout (field 2)

noncomputable def tagIs (tag : ℕ) :
    Program ((ℕ × ℕ) × List ℕ) Bool
      RowInput boolBitEncoding :=
  equal.comp
    ((field 0).fanout
      (constant RowInput natBitEncoding tag))

noncomputable def choose
    (condition : Program ((ℕ × ℕ) × List ℕ) Bool
      RowInput boolBitEncoding)
    (whenTrue whenFalse :
      Program ((ℕ × ℕ) × List ℕ)
        (List (List (ℕ × Bool)))
        RowInput Clauses) :
    Program ((ℕ × ℕ) × List ℕ)
      (List (List (ℕ × Bool)))
      RowInput Clauses :=
  (selectByBool Clauses).comp
    (condition.fanout (whenTrue.fanout whenFalse))

/-- The complete local physical writer. It is total on arbitrary
numeric rows. Correctness against `rawGateClauses` is proved for the
five rows produced by typed circuits. -/
noncomputable def clauses :
    Program ((ℕ × ℕ) × List ℕ)
      (List (List (ℕ × Bool)))
      RowInput Clauses :=
  choose (tagIs 0) (falseClauses.comp triple)
    (choose (tagIs 1) (trueClauses.comp triple)
      (choose (tagIs 2) (RawGateClausesProgram.clauses.comp triple)
        (choose (tagIs 3) (negClauses.comp triple)
          (choose (tagIs 4) (conjClauses.comp quad)
            (constant RowInput Clauses [])))))

@[simp] theorem field_run
    (offset inputs index : ℕ) (values : List ℕ) :
    (field offset).run ((inputs, index), values) =
      values[offset]?.getD 0 := by
  simp [field, row]

@[simp] theorem clauses_false
    (inputs index : ℕ) :
    clauses.run ((inputs, index), [0, 0, 0]) =
      rawGateClauses inputs index [0, 0, 0] := by
  simp [clauses, choose, tagIs, triple, base]

@[simp] theorem clauses_true
    (inputs index : ℕ) :
    clauses.run ((inputs, index), [1, 0, 0]) =
      rawGateClauses inputs index [1, 0, 0] := by
  simp [clauses, choose, tagIs, triple, base]

@[simp] theorem clauses_input
    (inputs index external : ℕ) :
    clauses.run ((inputs, index), [2, external, 0]) =
      rawGateClauses inputs index [2, external, 0] := by
  simp [clauses, choose, tagIs, triple, base]

@[simp] theorem clauses_neg
    (inputs index prior : ℕ) :
    clauses.run ((inputs, index), [3, prior, 0]) =
      rawGateClauses inputs index [3, prior, 0] := by
  simp [clauses, choose, tagIs, triple, base]

@[simp] theorem clauses_conj
    (inputs index first second : ℕ) :
    clauses.run ((inputs, index), [4, first, second]) =
      rawGateClauses inputs index [4, first, second] := by
  simp [clauses, choose, tagIs, quad, triple, base]

/-- Every typed circuit gate is printed exactly as its numeric
Tseitin row. No validity claim is made for arbitrary raw rows. -/
theorem clauses_typed_gate {inputs gates : ℕ}
    (circuit : SequentialBooleanCircuit inputs gates)
    (index : Fin gates) :
    clauses.run ((inputs, index.val),
      (circuit.gate index).rawWord) =
      rawGateClauses inputs index.val
        (circuit.gate index).rawWord := by
  cases circuit.gate index with
  | falseGate => simp [SequentialBooleanGate.rawWord]
  | trueGate => simp [SequentialBooleanGate.rawWord]
  | input external => simp [SequentialBooleanGate.rawWord]
  | neg prior => simp [SequentialBooleanGate.rawWord]
  | conj first second => simp [SequentialBooleanGate.rawWord]

end Undec.Core.Holant.Problem.RawGateRowProgram
