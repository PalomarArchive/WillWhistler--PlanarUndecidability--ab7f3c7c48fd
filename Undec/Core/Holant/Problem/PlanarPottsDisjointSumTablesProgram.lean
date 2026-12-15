module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumNumericTables
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedListLength

/-!
# Source-paid numeric tables for disjoint plane maps

The physical program reads two pairs of framed successor rows,
computes the left dart count from its rotation row, shifts both right
rows by that count, and appends the two corresponding rows. This is
the first stage of an official first-attachment word writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Both" => prodBitEncoding Rows Rows

private noncomputable def leftRows :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Both Rows :=
  projectFirst Rows Rows

private noncomputable def rightRows :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Both Rows :=
  projectSecond Rows Rows

private noncomputable def leftRotation :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  (projectFirst NL NL).comp leftRows

private noncomputable def leftPairing :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  (projectSecond NL NL).comp leftRows

private noncomputable def rightRotation :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  (projectFirst NL NL).comp rightRows

private noncomputable def rightPairing :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  (projectSecond NL NL).comp rightRows

private noncomputable def leftCount :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      ℕ Both N :=
  (lengthFramedList N).comp leftRotation

private noncomputable def shiftedRightRotation :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  addOffset.comp (leftCount.fanout rightRotation)

private noncomputable def shiftedRightPairing :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  addOffset.comp (leftCount.fanout rightPairing)

/-- The complete numeric disjoint-sum tables are printed by one
standard polynomial-time bit program. -/
@[no_expose]
noncomputable def disjointSumTablesProgram :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Both Rows :=
  ((appendFramedList N).comp
    (leftRotation.fanout shiftedRightRotation)).fanout
    ((appendFramedList N).comp
      (leftPairing.fanout shiftedRightPairing))

@[simp] theorem disjointSumTablesProgram_run
    (left right : List ℕ × List ℕ) :
    disjointSumTablesProgram.run (left, right) =
      disjointSumNumericTables left right := by
  rcases left with ⟨leftRotation, leftPairing⟩
  rcases right with ⟨rightRotation, rightPairing⟩
  unfold disjointSumTablesProgram
  rfl

end Undec.Core.Holant.Problem.Potts
