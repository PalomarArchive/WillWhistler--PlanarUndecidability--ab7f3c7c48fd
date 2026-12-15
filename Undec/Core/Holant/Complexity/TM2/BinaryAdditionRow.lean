module

public import Undec.Core.Holant.Complexity.TM2.BinaryAddition
public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow

/-!
# Retained-offset addition over raw binary-word rows

This is the first concrete client of the generic retained-value row host.
One arbitrary little-endian word is retained and added, with zero incoming
carry, to every arbitrary little-endian row entry.  Each result word is
canonical even when the input words are not.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAdditionRow

noncomputable section

/-- Raw two-word operation supplied to the generic row host. -/
abbrev addWords :
    List Bool × List Bool → List Bool :=
  TM2BinaryAddition.sumWords false

/-- Concrete independently audited entry witness. -/
abbrev entryWitness :
    TM2RetainedWordRow.EntryWitness
      bitstringEncoding bitstringEncoding
      bitstringEncoding addWords :=
  TM2BinaryAddition.sumWordsPolytimeWitness false

/-- Add one retained raw offset word to every raw row entry. -/
abbrev addOffsetWords :
    List Bool × List (List Bool) →
      List (List Bool) :=
  TM2RetainedWordRow.mapWords addWords

/-- Raw retained-offset row addition has polynomial output growth. -/
theorem addOffsetWords_polynomialOutputSize :
    PolynomialOutputSize
      (TM2RetainedWordRow.inputEncoding
        bitstringEncoding bitstringEncoding)
      (TM2RetainedWordRow.outputEncoding
        bitstringEncoding)
      addOffsetWords :=
  TM2RetainedWordRow.mapWords_polynomialOutputSize
    bitstringEncoding bitstringEncoding
    bitstringEncoding addWords
    (TM2BinaryAddition.sumWords_polynomialOutputSize
      false)

/-- Explicit standard composed machine for raw retained-offset row
addition. -/
noncomputable def addOffsetWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (TM2RetainedWordRow.inputEncoding
        bitstringEncoding bitstringEncoding).encode
      (TM2RetainedWordRow.outputEncoding
        bitstringEncoding).encode
      addOffsetWords :=
  TM2RetainedWordRow.mapWordsPolytimeWitness
    entryWitness
    (TM2BinaryAddition.sumWords_polynomialOutputSize
      false)

/-- Raw retained-offset row addition is polynomial-time in genuine encoded
bit length. -/
theorem addOffsetWords_polytime :
    PolytimeComputable
      (TM2RetainedWordRow.inputEncoding
        bitstringEncoding bitstringEncoding)
      (TM2RetainedWordRow.outputEncoding
        bitstringEncoding)
      addOffsetWords :=
  ⟨addOffsetWordsPolytimeWitness⟩

end

end Undec.Core.Holant.Complexity.TM2BinaryAdditionRow
