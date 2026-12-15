module

public import Undec.Core.Holant.Problem.CountingCircuitRawCNF
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.FixedProgramList

/-!
# Physical Tseitin writers for the five gate forms

The gate number is the sum of the external-input count and gate index.
These structured programs use checked binary addition and fixed-size
framed-list assembly. Each one includes an actual standard TM2
polynomial-time implementation of its local Tseitin clauses.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.RawGateClausesProgram

open scoped Classical
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity

local notation "NatPair" => prodBitEncoding natBitEncoding natBitEncoding
local notation "NatTriple" => prodBitEncoding NatPair natBitEncoding
local notation "NatQuad" => prodBitEncoding NatTriple natBitEncoding
local notation "Literal" => prodBitEncoding natBitEncoding boolBitEncoding
local notation "Clause" => listBitEncoding Literal
local notation "Clauses" => listBitEncoding Clause

/-- The new variable number for the gate at physical row index. -/
noncomputable def gateNumber :
    Program ((ℕ × ℕ) × ℕ) ℕ
      NatTriple natBitEncoding :=
  add.comp (projectFirst NatPair natBitEncoding)

/-- The referenced external input-variable number. -/
noncomputable def externalNumber :
    Program ((ℕ × ℕ) × ℕ) ℕ
      NatTriple natBitEncoding :=
  projectSecond NatPair natBitEncoding

/-- The variable number referenced by a prior gate. -/
noncomputable def priorNumber :
    Program ((ℕ × ℕ) × ℕ) ℕ
      NatTriple natBitEncoding :=
  add.comp
    (((projectFirst natBitEncoding natBitEncoding).comp
      (projectFirst NatPair natBitEncoding)).fanout
      externalNumber)

/-- Add one fixed literal polarity to a variable-number program. -/
noncomputable def withPolarity
    (number : Program ((ℕ × ℕ) × ℕ) ℕ
      NatTriple natBitEncoding)
    (positive : Bool) :
    Program ((ℕ × ℕ) × ℕ) (ℕ × Bool)
      NatTriple Literal :=
  number.fanout (constant NatTriple boolBitEncoding positive)

/-- The `gate → input` implication clause. -/
noncomputable def firstClause :
    Program ((ℕ × ℕ) × ℕ) (List (ℕ × Bool))
      NatTriple Clause :=
  listFixedPrograms NatTriple Literal
    [withPolarity gateNumber false,
     withPolarity externalNumber true]

/-- The `input → gate` implication clause. -/
noncomputable def secondClause :
    Program ((ℕ × ℕ) × ℕ) (List (ℕ × Bool))
      NatTriple Clause :=
  listFixedPrograms NatTriple Literal
    [withPolarity gateNumber true,
     withPolarity externalNumber false]

/-- A complete physically printed local Tseitin clause table for an
input gate. Its `.polytime` field is a concrete TM2 witness. -/
noncomputable def clauses :
    Program ((ℕ × ℕ) × ℕ)
      (List (List (ℕ × Bool)))
      NatTriple Clauses :=
  listFixedPrograms NatTriple Clause
    [firstClause, secondClause]

@[simp] theorem clauses_run
    (inputs index external : ℕ) :
    clauses.run ((inputs, index), external) =
      rawGateClauses inputs index [2, external, 0] := by
  simp [clauses, firstClause, secondClause,
    withPolarity, gateNumber, externalNumber,
    rawGateClauses]

/-- The two clauses for a negation gate, including their opposing
polarities on the gate and its prior input. -/
noncomputable def negClauses :
    Program ((ℕ × ℕ) × ℕ)
      (List (List (ℕ × Bool)))
      NatTriple Clauses :=
  listFixedPrograms NatTriple Clause
    [listFixedPrograms NatTriple Literal
      [withPolarity gateNumber false,
       withPolarity priorNumber false],
     listFixedPrograms NatTriple Literal
      [withPolarity gateNumber true,
       withPolarity priorNumber true]]

@[simp] theorem negClauses_run
    (inputs index prior : ℕ) :
    negClauses.run ((inputs, index), prior) =
      rawGateClauses inputs index [3, prior, 0] := by
  simp [negClauses, withPolarity, gateNumber,
    priorNumber, externalNumber, rawGateClauses]

/-- A false gate contributes its negative unit clause. -/
noncomputable def falseClauses :
    Program ((ℕ × ℕ) × ℕ)
      (List (List (ℕ × Bool)))
      NatTriple Clauses :=
  listFixedPrograms NatTriple Clause
    [listFixedPrograms NatTriple Literal
      [withPolarity gateNumber false]]

@[simp] theorem falseClauses_run
    (inputs index : ℕ) :
    falseClauses.run ((inputs, index), 0) =
      rawGateClauses inputs index [0, 0, 0] := by
  simp [falseClauses, withPolarity, gateNumber, rawGateClauses]

/-- A true gate contributes its positive unit clause. -/
noncomputable def trueClauses :
    Program ((ℕ × ℕ) × ℕ)
      (List (List (ℕ × Bool)))
      NatTriple Clauses :=
  listFixedPrograms NatTriple Clause
    [listFixedPrograms NatTriple Literal
      [withPolarity gateNumber true]]

@[simp] theorem trueClauses_run
    (inputs index : ℕ) :
    trueClauses.run ((inputs, index), 0) =
      rawGateClauses inputs index [1, 0, 0] := by
  simp [trueClauses, withPolarity, gateNumber, rawGateClauses]

private noncomputable def quadFirst :
    Program (((ℕ × ℕ) × ℕ) × ℕ) ((ℕ × ℕ) × ℕ)
      NatQuad NatTriple :=
  projectFirst NatTriple natBitEncoding

private noncomputable def quadGateNumber :
    Program (((ℕ × ℕ) × ℕ) × ℕ) ℕ
      NatQuad natBitEncoding :=
  gateNumber.comp quadFirst

private noncomputable def quadFirstNumber :
    Program (((ℕ × ℕ) × ℕ) × ℕ) ℕ
      NatQuad natBitEncoding :=
  priorNumber.comp quadFirst

private noncomputable def quadSecondNumber :
    Program (((ℕ × ℕ) × ℕ) × ℕ) ℕ
      NatQuad natBitEncoding :=
  add.comp
    (((((projectFirst natBitEncoding natBitEncoding).comp
        (projectFirst NatPair natBitEncoding)).comp
        quadFirst).fanout
      (projectSecond NatTriple natBitEncoding)))

private noncomputable def withPolarityQuad
    (number : Program (((ℕ × ℕ) × ℕ) × ℕ) ℕ
      NatQuad natBitEncoding)
    (positive : Bool) :
    Program (((ℕ × ℕ) × ℕ) × ℕ) (ℕ × Bool)
      NatQuad Literal :=
  number.fanout (constant NatQuad boolBitEncoding positive)

/-- The three local clauses for a conjunction gate. -/
@[no_expose]
noncomputable def conjClauses :
    Program (((ℕ × ℕ) × ℕ) × ℕ)
      (List (List (ℕ × Bool)))
      NatQuad Clauses :=
  listFixedPrograms NatQuad Clause
    [listFixedPrograms NatQuad Literal
      [withPolarityQuad quadGateNumber false,
       withPolarityQuad quadFirstNumber true],
     listFixedPrograms NatQuad Literal
      [withPolarityQuad quadGateNumber false,
       withPolarityQuad quadSecondNumber true],
     listFixedPrograms NatQuad Literal
      [withPolarityQuad quadGateNumber true,
       withPolarityQuad quadFirstNumber false,
       withPolarityQuad quadSecondNumber false]]

@[simp] theorem conjClauses_run
    (inputs index first second : ℕ) :
    conjClauses.run (((inputs, index), first), second) =
      rawGateClauses inputs index [4, first, second] := by
  simp [conjClauses, withPolarityQuad, quadGateNumber,
    quadFirstNumber, quadSecondNumber, quadFirst,
    priorNumber, externalNumber, gateNumber, rawGateClauses]

end Undec.Core.Holant.Problem.RawGateClausesProgram
