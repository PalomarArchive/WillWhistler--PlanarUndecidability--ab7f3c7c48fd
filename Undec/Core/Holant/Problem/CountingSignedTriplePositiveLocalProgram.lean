module

public import Undec.Core.Holant.Problem.CountingSignedTripleRawRowProgram
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.FixedProgramList
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Fixed local one-in-three blocks on numeric fields

Every arithmetic coordinate and each of the thirteen fixed clause
templates is assembled from checked natural arithmetic, product routing,
Boolean selection, and fixed-size list writers. The input numerals are
binary; unary source widths and table frames will pay for their creation
in the enclosing program.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.SignedTriplePositiveLocalProgram

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open SignedTriplePositiveNumeric

local notation "N" => natBitEncoding
local notation "B" => boolBitEncoding
local notation "P" => prodBitEncoding N N
local notation "L" => prodBitEncoding N B
local notation "T" => prodBitEncoding L (prodBitEncoding L L)
local notation "C" => prodBitEncoding N (prodBitEncoding N N)
local notation "CS" => listBitEncoding C
local notation "NegInput" => P
local notation "ClauseInput" => prodBitEncoding P (prodBitEncoding N T)

private noncomputable def scale (factor : ℕ) :
    Program ℕ ℕ N N :=
  multiplication.comp
    ((Program.identity N).fanout (constant N N factor))

@[simp] private theorem scale_run (factor value : ℕ) :
    (scale factor).run value = value * factor := by
  simp [scale]

private noncomputable def addConstant
    {Input : Type} (encoding : BitEncoding Input)
    (value : Program Input ℕ encoding N) (constantValue : ℕ) :
    Program Input ℕ encoding N :=
  add.comp (value.fanout
    (constant encoding N constantValue))

@[simp] private theorem addConstant_run
    {Input : Type} (encoding : BitEncoding Input)
    (value : Program Input ℕ encoding N)
    (constantValue : ℕ) (input : Input) :
    (addConstant encoding value constantValue).run input =
      value.run input + constantValue := by
  simp [addConstant]

/-- Three source-paid numeric values become one nested raw clause. -/
private noncomputable def makeClause
    {Input : Type} (encoding : BitEncoding Input)
    (first second third : Program Input ℕ encoding N) :
    Program Input RawClause encoding C :=
  first.fanout (second.fanout third)

@[simp] private theorem makeClause_run
    {Input : Type} (encoding : BitEncoding Input)
    (first second third : Program Input ℕ encoding N)
    (input : Input) :
    (makeClause encoding first second third).run input =
      (first.run input, second.run input, third.run input) := rfl

private noncomputable def negSource :
    Program (ℕ × ℕ) ℕ NegInput N :=
  projectSecond N N

private noncomputable def negBase :
    Program (ℕ × ℕ) ℕ NegInput N :=
  add.comp
    ((projectFirst N N).fanout
      ((scale 4).comp negSource))

private noncomputable def negSlot (slot : ℕ) :
    Program (ℕ × ℕ) ℕ NegInput N :=
  addConstant NegInput negBase slot

/-- The three physical clauses for one source variable's complement. -/
@[no_expose] noncomputable def negationClauses :
    Program (ℕ × ℕ) (List RawClause) NegInput CS :=
  listFixedPrograms NegInput C
    [makeClause NegInput negSource (negSlot 2) (negSlot 1),
     makeClause NegInput negSource (negSlot 3) (negSlot 1),
     makeClause NegInput (negSlot 0) (negSlot 2) (negSlot 3)]

@[simp] theorem negationClauses_run (varCount index : ℕ) :
    negationClauses.run (varCount, index) =
      SignedTriplePositiveNumeric.negationClauses
        varCount index := by
  simp [negationClauses, negSource, negBase, negSlot,
    SignedTriplePositiveNumeric.negationClauses,
    SignedTriplePositiveNumeric.negationSlot, Nat.mul_comm]

private noncomputable def base :
    Program ((ℕ × ℕ) × (ℕ × RawTriple))
      (ℕ × ℕ) ClauseInput P :=
  projectFirst P (prodBitEncoding N T)

private noncomputable def sourceCount :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  (projectFirst N N).comp base

private noncomputable def clauseCountProgram :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  (projectSecond N N).comp base

private noncomputable def indexed :
    Program ((ℕ × ℕ) × (ℕ × RawTriple))
      (ℕ × RawTriple) ClauseInput (prodBitEncoding N T) :=
  projectSecond P (prodBitEncoding N T)

private noncomputable def clauseIndex :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  (projectFirst N T).comp indexed

private noncomputable def triple :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) RawTriple
      ClauseInput T :=
  (projectSecond N T).comp indexed

private noncomputable def firstLiteral :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) RawLiteral
      ClauseInput L :=
  (projectFirst L (prodBitEncoding L L)).comp triple

private noncomputable def secondLiteral :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) RawLiteral
      ClauseInput L :=
  (projectFirst L L).comp
    ((projectSecond L (prodBitEncoding L L)).comp triple)

private noncomputable def thirdLiteral :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) RawLiteral
      ClauseInput L :=
  (projectSecond L L).comp
    ((projectSecond L (prodBitEncoding L L)).comp triple)

/-- Read a signed literal's positive variable or its unique complement. -/
private noncomputable def literalSlotProgram :
    Program (ℕ × RawLiteral) ℕ (prodBitEncoding N L) N := by
  let I := prodBitEncoding N L
  let literal := projectSecond N L
  let number := (projectFirst N B).comp literal
  let sign := (projectSecond N B).comp literal
  let source := projectFirst N L
  let complement :=
    addConstant I
      (add.comp (source.fanout ((scale 4).comp number))) 1
  exact (selectByBool N).comp
    (sign.fanout (number.fanout complement))

@[simp] private theorem literalSlotProgram_run
    (varCount : ℕ) (literal : RawLiteral) :
    literalSlotProgram.run (varCount, literal) =
      SignedTriplePositiveNumeric.literalSlot varCount literal := by
  cases h : literal.2 <;>
    simp [literalSlotProgram, SignedTriplePositiveNumeric.literalSlot,
      SignedTriplePositiveNumeric.negationSlot, h, Nat.mul_comm]

private noncomputable def lit
    (value : Program ((ℕ × ℕ) × (ℕ × RawTriple))
      RawLiteral ClauseInput L) :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  literalSlotProgram.comp (sourceCount.fanout value)

private noncomputable def clauseBase :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  add.comp
    ((add.comp
      (sourceCount.fanout ((scale 4).comp sourceCount))).fanout
      ((scale 12).comp clauseIndex))

private noncomputable def clauseSlotProgram
    (stage slot : ℕ) :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  addConstant ClauseInput clauseBase (4 * stage + slot)

private noncomputable def trueSlotProgram :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  add.comp
    ((add.comp
      (sourceCount.fanout ((scale 4).comp sourceCount))).fanout
      ((scale 12).comp clauseCountProgram))

private noncomputable def localClause
    (first second third :
      Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
        ClauseInput N) :
    Program ((ℕ × ℕ) × (ℕ × RawTriple))
      RawClause ClauseInput C :=
  makeClause ClauseInput first second third

/-- The ten physical positive clauses of an ordered signed source
triple, including the output pin. -/
@[no_expose] noncomputable def clauseClauses :
    Program ((ℕ × ℕ) × (ℕ × RawTriple))
      (List RawClause) ClauseInput CS := by
  let x := lit firstLiteral
  let y := lit secondLiteral
  let z := lit thirdLiteral
  let e₀ := clauseSlotProgram 0 0
  let n₀ := clauseSlotProgram 0 1
  let i₀ := clauseSlotProgram 0 2
  let j₀ := clauseSlotProgram 0 3
  let e₁ := clauseSlotProgram 1 0
  let n₁ := clauseSlotProgram 1 1
  let i₁ := clauseSlotProgram 1 2
  let j₁ := clauseSlotProgram 1 3
  let e₂ := clauseSlotProgram 2 0
  let n₂ := clauseSlotProgram 2 1
  let i₂ := clauseSlotProgram 2 2
  let j₂ := clauseSlotProgram 2 3
  exact listFixedPrograms ClauseInput C
    [localClause x i₀ n₀, localClause y j₀ n₀,
     localClause e₀ i₀ j₀, localClause n₀ i₁ n₁,
     localClause n₀ j₁ n₁, localClause e₁ i₁ j₁,
     localClause n₁ i₂ n₂, localClause z j₂ n₂,
     localClause e₂ i₂ j₂,
     localClause trueSlotProgram n₂ n₂]

@[simp] theorem clauseClauses_run
    (varCount clauseCount index : ℕ)
    (source : RawTriple) :
    clauseClauses.run ((varCount, clauseCount),
      (index, source)) =
      SignedTriplePositiveNumeric.clauseClauses
        varCount clauseCount index source := by
  simp [clauseClauses, localClause, lit,
    firstLiteral, secondLiteral, thirdLiteral,
    clauseSlotProgram, clauseBase, trueSlotProgram,
    sourceCount, clauseCountProgram, clauseIndex, triple,
    indexed, base,
    SignedTriplePositiveNumeric.clauseClauses,
    SignedTriplePositiveNumeric.clauseSlot,
    SignedTriplePositiveNumeric.positiveVarCount,
    SignedTriplePositiveNumeric.literalSlot]
  omega

end Undec.Core.Holant.Problem.SignedTriplePositiveLocalProgram
