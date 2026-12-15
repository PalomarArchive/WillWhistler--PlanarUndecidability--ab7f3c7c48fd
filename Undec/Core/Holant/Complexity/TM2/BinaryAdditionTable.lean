module

public import Undec.Core.Holant.Complexity.TM2.BinaryAdditionRow

/-!
# Retained-offset addition over raw binary-word tables

This module applies the generic retained-value host one level above
`TM2BinaryAdditionRow`.  One arbitrary little-endian offset word is retained
while a physically framed table of physically framed rows is traversed.
Every word in every row is shifted by the retained offset.

The construction is not a second table-specific machine.  A complete row is
an opaque entry for `TM2RetainedWordRow`, and the independently audited
row-addition machine is its client.  This is the nested kernel needed for the
`portFlag` field of raw diagram disjoint union.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAdditionTable

noncomputable section

/-- Encoding of one raw binary-word row. -/
abbrev rowEncoding :
    BitEncoding (List (List Bool)) :=
  listBitEncoding bitstringEncoding

/-- Public input encoding: one retained offset followed by a framed table
of framed binary-word rows. -/
abbrev inputEncoding :
    BitEncoding
      (List Bool × List (List (List Bool))) :=
  TM2RetainedWordRow.inputEncoding
    bitstringEncoding rowEncoding

/-- Public output encoding for a framed table of framed binary-word rows. -/
abbrev outputEncoding :
    BitEncoding (List (List (List Bool))) :=
  TM2RetainedWordRow.outputEncoding rowEncoding

/-- One-row operation supplied to the generic retained-value host. -/
abbrev addRowWords :
    List Bool × List (List Bool) →
      List (List Bool) :=
  TM2BinaryAdditionRow.addOffsetWords

/-- The independently audited row-addition witness, viewed through the
generic host's arbitrary-entry client interface. -/
abbrev entryWitness :
    TM2RetainedWordRow.EntryWitness
      bitstringEncoding rowEncoding rowEncoding
      addRowWords :=
  TM2BinaryAdditionRow.addOffsetWordsPolytimeWitness

/-- Add one retained raw offset word to every word in every table row. -/
abbrev addOffsetTableWords :
    List Bool × List (List (List Bool)) →
      List (List (List Bool)) :=
  TM2RetainedWordRow.mapWords addRowWords

/-- Nested raw retained-offset addition has polynomial output growth. -/
theorem addOffsetTableWords_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding outputEncoding
      addOffsetTableWords :=
  TM2RetainedWordRow.mapWords_polynomialOutputSize
    bitstringEncoding rowEncoding rowEncoding
    addRowWords
    TM2BinaryAdditionRow.addOffsetWords_polynomialOutputSize

/-- Explicit standard composed machine for nested raw retained-offset
addition. -/
noncomputable def addOffsetTableWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      inputEncoding.encode
      outputEncoding.encode
      addOffsetTableWords :=
  TM2RetainedWordRow.mapWordsPolytimeWitness
    entryWitness
    TM2BinaryAdditionRow.addOffsetWords_polynomialOutputSize

/-- Nested raw retained-offset addition is polynomial-time in genuine
encoded bit length. -/
theorem addOffsetTableWords_polytime :
    PolytimeComputable
      inputEncoding outputEncoding
      addOffsetTableWords :=
  ⟨addOffsetTableWordsPolytimeWitness⟩

end

end Undec.Core.Holant.Complexity.TM2BinaryAdditionTable
