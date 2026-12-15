module

public import Undec.Core.Holant.Problem.CountingSignedTriplePositiveLocalProgram
public import Undec.Core.Holant.Problem.CountingUnaryCountTranscoder
public import Undec.Core.Holant.Complexity.Structured.UnaryMultiplication
public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedConversion
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton

/-!
# Source-paid table writer for signed-triple positive clauses

The public unary source width and the physical clause frames pay for all
new variables and rows. The two repeated-occurrence pins are printed
literally. An indexed retained-row host supplies each clause's actual
position; no binary field controls the outer loop.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.SignedTriplePositiveRowsProgram

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open SignedTriplePositiveNumeric

local notation "N" => natBitEncoding
local notation "U" => ThreeCNF.bitizedUnaryCountEncoding
local notation "F" => unaryNatBitEncoding
local notation "L" => prodBitEncoding N boolBitEncoding
local notation "T" => prodBitEncoding L (prodBitEncoding L L)
local notation "C" => prodBitEncoding N (prodBitEncoding N N)
local notation "CS" => listBitEncoding C
local notation "TS" => listBitEncoding T
local notation "I" => prodBitEncoding U TS
private abbrev P := prodBitEncoding N N

private noncomputable def sourceCount :
    Program (ℕ × List RawTriple) ℕ I U :=
  projectFirst U TS

private noncomputable def sourceCountFramed :
    Program (ℕ × List RawTriple) ℕ I F :=
  PublicUnaryCount.toFramed.comp sourceCount

private noncomputable def sourceCountBinary :
    Program (ℕ × List RawTriple) ℕ I N :=
  PublicUnaryCount.toBinary.comp sourceCount

private noncomputable def triples :
    Program (ℕ × List RawTriple) (List RawTriple) I TS :=
  projectSecond U TS

private noncomputable def clauseCountFramed :
    Program (ℕ × List RawTriple) ℕ I F :=
  (framedListLengthUnary T).comp triples

private noncomputable def clauseCountBinary :
    Program (ℕ × List RawTriple) ℕ I N :=
  unaryToBinary.comp clauseCountFramed

private noncomputable def binaryCounts :
    Program (ℕ × List RawTriple) (ℕ × ℕ) I P :=
  sourceCountBinary.fanout clauseCountBinary

private noncomputable def scaledFramed
    (value : Program (ℕ × List RawTriple) ℕ I F)
    (factor : ℕ) :
    Program (ℕ × List RawTriple) ℕ I F :=
  mulUnary.comp
    (value.fanout (constant I F factor))

/-- The full target variable count, still physically unary. -/
@[no_expose] noncomputable def positiveCountFramed :
    Program (ℕ × List RawTriple) ℕ I F :=
  addUnary.comp
    ((addUnary.comp
      ((addUnary.comp
        (sourceCountFramed.fanout
          (scaledFramed sourceCountFramed 4))).fanout
        (scaledFramed clauseCountFramed 12))).fanout
      (constant I F 2))

@[simp] theorem positiveCountFramed_run
    (varCount : ℕ) (clauses : List RawTriple) :
    positiveCountFramed.run (varCount, clauses) =
      positiveVarCount varCount clauses.length := by
  simp [positiveCountFramed, scaledFramed,
    sourceCountFramed, sourceCount, clauseCountFramed,
    triples, positiveVarCount]

noncomputable def positiveCountPublic :
    Program (ℕ × List RawTriple) ℕ I U :=
  PublicUnaryCount.FramedToPublic.toPublic.comp
    positiveCountFramed

@[simp] theorem positiveCountPublic_run
    (varCount : ℕ) (clauses : List RawTriple) :
    positiveCountPublic.run (varCount, clauses) =
      positiveVarCount varCount clauses.length := by
  simp [positiveCountPublic]

private noncomputable def binaryScale
    (factor : ℕ)
    (value : Program (ℕ × List RawTriple) ℕ I N) :
    Program (ℕ × List RawTriple) ℕ I N :=
  multiplication.comp
    (value.fanout (constant I N factor))

private noncomputable def trueSlot :
    Program (ℕ × List RawTriple) ℕ I N :=
  add.comp
    ((add.comp
      (sourceCountBinary.fanout
        (binaryScale 4 sourceCountBinary))).fanout
      (binaryScale 12 clauseCountBinary))

private noncomputable def falseSlot :
    Program (ℕ × List RawTriple) ℕ I N :=
  successor.comp trueSlot

private noncomputable def pinClause :
    Program (ℕ × List RawTriple) RawClause I C :=
  trueSlot.fanout (falseSlot.fanout falseSlot)

private noncomputable def pinClauses :
    Program (ℕ × List RawTriple) (List RawClause) I CS :=
  (singletonFramedList C).comp pinClause

private noncomputable def negationRows :
    Program (ℕ × List RawTriple) (List (List RawClause))
      I (listBitEncoding CS) :=
  (retainedWordRow
    SignedTriplePositiveLocalProgram.negationClauses).comp
      (sourceCountBinary.fanout
        (unaryRange.comp sourceCountFramed))

private noncomputable def negationClauses :
    Program (ℕ × List RawTriple) (List RawClause) I CS :=
  (flattenFramedList C).comp negationRows

private noncomputable def clauseRows :
    Program (ℕ × List RawTriple) (List (List RawClause))
      I (listBitEncoding CS) :=
  (retainedWordRow
    SignedTriplePositiveLocalProgram.clauseClauses).comp
      (binaryCounts.fanout
        ((enumerateFramedList T).comp triples))

private noncomputable def clauseClauses :
    Program (ℕ × List RawTriple) (List RawClause) I CS :=
  (flattenFramedList C).comp clauseRows

/-- Physical full table writer over a public unary source count and
framed ordered signed triples. -/
@[no_expose] noncomputable def positiveClauses :
    Program (ℕ × List RawTriple) (List RawClause) I CS :=
  (appendFramedList C).comp
    (((appendFramedList C).comp
      (pinClauses.fanout negationClauses)).fanout
      clauseClauses)

@[simp] theorem positiveClauses_run
    (varCount : ℕ) (clauses : List RawTriple) :
    positiveClauses.run (varCount, clauses) =
      SignedTriplePositiveNumeric.positiveClauses
        varCount clauses := by
  simp [positiveClauses, pinClauses, pinClause,
    trueSlot, falseSlot, negationClauses,
    negationRows, clauseClauses, clauseRows,
    binaryCounts, sourceCountBinary,
    sourceCountFramed, clauseCountBinary,
    clauseCountFramed, sourceCount, triples,
    binaryScale,
    SignedTriplePositiveNumeric.positiveClauses,
    SignedTriplePositiveNumeric.positiveVarCount]
  simp [List.flatMap_def, List.mapIdx_eq_ofFn,
    List.map_ofFn, Function.comp_def,
    SignedTriplePositiveLocalProgram.clauseClauses_run]

end Undec.Core.Holant.Problem.SignedTriplePositiveRowsProgram
