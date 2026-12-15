module

public import Undec.Core.Holant.Problem.CountingExactThreeRawCNF
public import Undec.Core.Holant.Complexity.Structured.FramedListPadThree

/-!
# Standard-bit realization of exact-three raw clause padding

The raw semantic operation is implemented on canonical Boolean framed
lists by the generic opaque row machine. Mapping that machine over a
framed clause table is also polynomial time. The public Γ′ formula-word
conversion and its empty-clause contradiction branch are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

namespace ThreeCNF

/-- Canonical bit encoding of a raw numeric literal. -/
def rawLiteralBitEncoding : BitEncoding (ℕ × Bool) :=
  prodBitEncoding natBitEncoding boolBitEncoding

@[simp] theorem padRawClause_eq_padThreeValues
    (clause : List (ℕ × Bool)) :
    padRawClause clause = padThreeValues clause := by
  rcases clause with _ | ⟨a, rest⟩
  · rfl
  rcases rest with _ | ⟨b, rest⟩
  · rfl
  rcases rest with _ | ⟨c, rest⟩
  · rfl
  rfl

private theorem padRawClause_funext :
    padRawClause = (padThreeValues : List (ℕ × Bool) → List (ℕ × Bool)) :=
  funext padRawClause_eq_padThreeValues

/-- The exact raw clause operation has a standard two-tape machine and
a bundled polynomial encoded-output bound. -/
noncomputable def padRawClauseProgram :
    Program (List (ℕ × Bool)) (List (ℕ × Bool))
      (listBitEncoding rawLiteralBitEncoding)
      (listBitEncoding rawLiteralBitEncoding) :=
  (padThreeFramedList rawLiteralBitEncoding).transport
    padRawClause (by intro clause; exact
      (padRawClause_eq_padThreeValues clause).symm)

@[simp] theorem padRawClauseProgram_run
    (clause : List (ℕ × Bool)) :
    padRawClauseProgram.run clause = padRawClause clause := rfl

/-- The raw clause padder is realized by a standard two-tape
polynomial-time machine on canonical framed bits. -/
theorem padRawClause_polytime :
    PolytimeComputable
      (listBitEncoding rawLiteralBitEncoding)
      (listBitEncoding rawLiteralBitEncoding)
      padRawClause :=
  padRawClauseProgram.polytime

/-- Source-paid physical-bit bound for the raw row operation. -/
theorem padRawClause_bitSize_le
    (clause : List (ℕ × Bool)) :
    (listBitEncoding rawLiteralBitEncoding).size
        (padRawClause clause) ≤
      3 * (listBitEncoding rawLiteralBitEncoding).size clause := by
  have h := padThreeValues_size_le rawLiteralBitEncoding clause
  simpa only [padRawClause_eq_padThreeValues] using h

/-- Map the checked raw-row machine over a canonical framed table. -/
noncomputable def padRawClauseTableProgram :
    Program (List (List (ℕ × Bool)))
      (List (List (ℕ × Bool)))
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding))
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding)) :=
  (mapPadThreeFramedLists rawLiteralBitEncoding).transport
    (fun clauses => clauses.map padRawClause)
    (by
      intro clauses
      simp only [mapPadThreeFramedLists_run,
        padRawClause_funext])

@[simp] theorem padRawClauseTableProgram_run
    (clauses : List (List (ℕ × Bool))) :
    padRawClauseTableProgram.run clauses =
      clauses.map padRawClause := rfl

/-- The raw clause-table map has a standard two-tape polynomial-time
implementation under its canonical framed-bit encoding. -/
theorem padRawClauseTable_polytime :
    PolytimeComputable
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding))
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding))
      (fun clauses : List (List (ℕ × Bool)) =>
        clauses.map padRawClause) :=
  padRawClauseTableProgram.polytime

/-- Padding every row uses at most triple the input table's framed bits. -/
theorem padRawClauseTable_bitSize_le
    (clauses : List (List (ℕ × Bool))) :
    (listBitEncoding (listBitEncoding rawLiteralBitEncoding)).size
        (clauses.map padRawClause) ≤
      3 *
        (listBitEncoding (listBitEncoding rawLiteralBitEncoding)).size
          clauses := by
  have h := mapPadThreeValues_size_le rawLiteralBitEncoding clauses
  simpa only [padRawClause_funext] using h

end ThreeCNF
end Undec.Core.Holant.Problem
