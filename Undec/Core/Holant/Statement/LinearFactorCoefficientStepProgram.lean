module

public import Undec.Core.Holant.Statement.LinearFactorCoefficientRow
public import Undec.Core.Holant.Statement.FieldArithmeticProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.Natural

/-!
# One costed linear-factor coefficient update

The new constant coefficient is computed once. For each old framed
coefficient, the indexed retained-row machine computes the next
coefficient by reading its successor with a zero default. The output
list is exactly the algebraic coefficient recurrence.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- A standard polynomial-time TM2 computes one coefficient-row update
for an input-dependent linear factor. -/
noncomputable def Presentation.linearFactorCoefficientStepProgram :
    Program (P.K × List P.K) (List P.K)
      (prodBitEncoding P.bitEncoding
        (listBitEncoding P.bitEncoding))
      (listBitEncoding P.bitEncoding) := by
  let V := P.bitEncoding
  let R := listBitEncoding V
  let E := prodBitEncoding V R
  let I := prodBitEncoding natBitEncoding V
  let H := prodBitEncoding E I
  let node : Program (P.K × List P.K) P.K E V :=
    projectFirst V R
  let row : Program (P.K × List P.K) (List P.K) E R :=
    projectSecond V R
  let first := (selectFramedListGetD V 0).comp
    ((constant E natBitEncoding 0).fanout row)
  let headValue := P.negationProgram.comp
    (P.multiplicationProgram.comp (node.fanout first))
  let head := (singletonFramedList V).comp headValue
  let retained : Program ((P.K × List P.K) × (ℕ × P.K))
      (P.K × List P.K) H E := projectFirst E I
  let indexed : Program ((P.K × List P.K) × (ℕ × P.K))
      (ℕ × P.K) H I := projectSecond E I
  let index := (projectFirst natBitEncoding V).comp indexed
  let current := (projectSecond natBitEncoding V).comp indexed
  let retainedNode := node.comp retained
  let retainedRow := row.comp retained
  let next := (selectFramedListGetD V 0).comp
    ((successor.comp index).fanout retainedRow)
  let nextTerm := P.multiplicationProgram.comp
    (retainedNode.fanout next)
  let client := P.subtractionProgram.comp
    (current.fanout nextTerm)
  let tail := (retainedWordRow client).comp
    ((Program.identity E).fanout
      ((enumerateFramedList V).comp row))
  exact (appendFramedList V).comp (head.fanout tail)

/-- The compiled update has the exact list recurrence, including empty
and malformed input rows. -/
theorem Presentation.linearFactorCoefficientStepProgram_run
    (node : P.K) (row : List P.K) :
    P.linearFactorCoefficientStepProgram.run (node, row) =
      linearFactorCoefficientStep node row := by
  simp [Presentation.linearFactorCoefficientStepProgram,
    linearFactorCoefficientStep]
  simp only [List.mapIdx_eq_ofFn, List.map_ofFn,
    Function.comp_def]

end Undec.Core.Holant.Statement
