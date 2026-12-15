module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverSpliceRaw
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Physical twelve-row crossover table

Given canonical binary `n,x,y`, a fixed framed twelve-clause template
is mapped by a standard TM2. Template indices `0,1` become old
variables `x,y`; template indices `2–16` become `n,...,n+14`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.OneInThreeCrossoverRowsProgram

open Undec.Core.Holant.Complexity.Structured
open OneInThreeSpliceRaw

local notation "N" => natBitEncoding
local notation "Pair" => prodBitEncoding N N
local notation "Triple" => prodBitEncoding N Pair
local notation "Context" => prodBitEncoding N Pair
local notation "IndexInput" => prodBitEncoding Context N
local notation "ClauseInput" => prodBitEncoding Context Triple
local notation "Rows" => listBitEncoding Triple

private noncomputable def contextField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) (ℕ × (ℕ × ℕ))
      IndexInput Context :=
  projectFirst Context N

private noncomputable def indexField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  projectSecond Context N

private noncomputable def nField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  (projectFirst N Pair).comp contextField

private noncomputable def xyField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) (ℕ × ℕ)
      IndexInput Pair :=
  (projectSecond N Pair).comp contextField

private noncomputable def xField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  (projectFirst N N).comp xyField

private noncomputable def yField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  (projectSecond N N).comp xyField

private noncomputable def isIndex (fixed : ℕ) :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) Bool
      IndexInput boolBitEncoding :=
  equal.comp
    (indexField.fanout (constant IndexInput N fixed))

private noncomputable def shifted :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  add.comp
    (nField.fanout
      (subtract.comp
        (indexField.fanout (constant IndexInput N 2))))

/-- Physical variable map from the fixed template to the enlarged
formula, including the two old boundary variables. -/
@[no_expose]
noncomputable def variableMap :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  (selectByBool N).comp
    ((isIndex 0).fanout
      (xField.fanout
        ((selectByBool N).comp
          ((isIndex 1).fanout (yField.fanout shifted)))))

@[simp] theorem variableMap_run (n x y index : ℕ) :
    variableMap.run ((n, (x, y)), index) =
      crossoverVariable n x y index := by
  simp [variableMap, crossoverVariable, shifted, isIndex,
    xField, yField, nField, indexField, contextField, xyField]

private noncomputable def clauseContext :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      (ℕ × (ℕ × ℕ)) ClauseInput Context :=
  projectFirst Context Triple

private noncomputable def clauseField :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      (ℕ × ℕ × ℕ) ClauseInput Triple :=
  projectSecond Context Triple

private noncomputable def firstIndex :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      ℕ ClauseInput N :=
  (projectFirst N Pair).comp clauseField

private noncomputable def remainingIndices :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      (ℕ × ℕ) ClauseInput Pair :=
  (projectSecond N Pair).comp clauseField

private noncomputable def secondIndex :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      ℕ ClauseInput N :=
  (projectFirst N N).comp remainingIndices

private noncomputable def thirdIndex :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      ℕ ClauseInput N :=
  (projectSecond N N).comp remainingIndices

/-- Map all three occurrences of one fixed clause. -/
@[no_expose]
noncomputable def clause :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      (ℕ × ℕ × ℕ) ClauseInput Triple :=
  (variableMap.comp (clauseContext.fanout firstIndex)).fanout
    ((variableMap.comp (clauseContext.fanout secondIndex)).fanout
      (variableMap.comp (clauseContext.fanout thirdIndex)))

@[simp] theorem clause_run (n x y : ℕ)
    (entry : ℕ × ℕ × ℕ) :
    clause.run ((n, (x, y)), entry) =
      crossoverClause n x y entry := by
  rcases entry with ⟨a, b, c⟩
  simp [clause, crossoverClause, clauseContext, clauseField,
    firstIndex, secondIndex, thirdIndex, remainingIndices]

/-- A fixed template physically printed and then mapped under the
retained numeric context. -/
noncomputable def rows :
    Program (ℕ × (ℕ × ℕ)) (List (ℕ × ℕ × ℕ))
      Context Rows :=
  (retainedWordRow clause).comp
    ((Program.identity Context).fanout
      (constant Context Rows fixedCrossoverClauses))

@[simp] theorem rows_run (n x y : ℕ) :
    rows.run (n, (x, y)) = crossoverClauses n x y := by
  simp [rows, crossoverClauses]

end Undec.Core.Holant.Problem.OneInThreeCrossoverRowsProgram
