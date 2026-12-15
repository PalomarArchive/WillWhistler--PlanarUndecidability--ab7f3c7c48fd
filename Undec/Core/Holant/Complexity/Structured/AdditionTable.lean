module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.BinaryAdditionTable
public import Undec.Core.Holant.Complexity.TM2.NaturalAdditionTable

/-!
# Structured retained-offset table addition

Proof-carrying registration of raw binary-word and canonical-natural nested
row addition.  This is the reusable structured kernel behind `portFlag`
shifting in raw diagram disjoint union.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Proof-carrying raw retained-offset addition over a table of rows. -/
def addOffsetTableWords :
    Program
      (List Bool × List (List (List Bool)))
      (List (List (List Bool)))
      TM2BinaryAdditionTable.inputEncoding
      TM2BinaryAdditionTable.outputEncoding where
  run :=
    TM2BinaryAdditionTable.addOffsetTableWords
  outputSize :=
    TM2BinaryAdditionTable.addOffsetTableWords_polynomialOutputSize
  polytime :=
    TM2BinaryAdditionTable.addOffsetTableWords_polytime

@[simp]
theorem addOffsetTableWords_run
    (offset : List Bool)
    (rows : List (List (List Bool))) :
    addOffsetTableWords.run (offset, rows) =
      rows.map fun row =>
        TM2BinaryAdditionRow.addOffsetWords
          (offset, row) :=
  rfl

/-- Proof-carrying canonical-natural retained-offset table addition. -/
def addOffsetTable :
    Program
      (ℕ × List (List ℕ))
      (List (List ℕ))
      TM2NaturalAdditionTable.inputEncoding
      TM2NaturalAdditionTable.outputEncoding where
  run :=
    TM2NaturalAdditionTable.addOffsetTable
  outputSize :=
    TM2NaturalAdditionTable.addOffsetTable_polynomialOutputSize
  polytime :=
    TM2NaturalAdditionTable.addOffsetTable_polytime

@[simp]
theorem addOffsetTable_run
    (offset : ℕ)
    (rows : List (List ℕ)) :
    addOffsetTable.run (offset, rows) =
      rows.map (List.map fun entry =>
        offset + entry) :=
  rfl

end Undec.Core.Holant.Complexity.Structured
