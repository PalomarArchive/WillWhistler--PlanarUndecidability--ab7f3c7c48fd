module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.BinaryAdditionRow
public import Undec.Core.Holant.Complexity.TM2.NaturalAdditionRow

/-!
# Structured retained-offset row addition

Proof-carrying registration of raw binary-word and canonical-natural row
addition through the generic retained-parameter host.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Proof-carrying raw retained-offset row addition. -/
def addOffsetWords :
    Program
      (List Bool × List (List Bool))
      (List (List Bool))
      (TM2RetainedWordRow.inputEncoding
        bitstringEncoding bitstringEncoding)
      (TM2RetainedWordRow.outputEncoding
        bitstringEncoding) where
  run :=
    TM2BinaryAdditionRow.addOffsetWords
  outputSize :=
    TM2BinaryAdditionRow.addOffsetWords_polynomialOutputSize
  polytime :=
    TM2BinaryAdditionRow.addOffsetWords_polytime

@[simp]
theorem addOffsetWords_run
    (offset : List Bool)
    (entries : List (List Bool)) :
    addOffsetWords.run (offset, entries) =
      entries.map fun entry =>
        TM2BinaryAddition.sumWords
          false (offset, entry) :=
  rfl

/-- Proof-carrying canonical-natural retained-offset row addition. -/
def addOffset :
    Program
      (ℕ × List ℕ)
      (List ℕ)
      TM2NaturalAdditionRow.inputEncoding
      TM2NaturalAdditionRow.outputEncoding where
  run :=
    TM2NaturalAdditionRow.addOffset
  outputSize :=
    TM2NaturalAdditionRow.addOffset_polynomialOutputSize
  polytime :=
    TM2NaturalAdditionRow.addOffset_polytime

@[simp]
theorem addOffset_run
    (offset : ℕ)
    (entries : List ℕ) :
    addOffset.run (offset, entries) =
      entries.map fun entry =>
        offset + entry :=
  rfl

end Undec.Core.Holant.Complexity.Structured
