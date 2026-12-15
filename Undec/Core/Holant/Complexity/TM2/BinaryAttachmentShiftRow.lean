module

public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShift
public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow

/-!
# Parity-selected attachment shifting over raw binary-word rows

This module instantiates the generic retained-value row host with the
one-entry attachment-shift client.  The retained value is the encoded pair
of vertex and boundary offsets.  Each physical row entry selects the
appropriate offset from its least-significant tag bit and is then shifted
by the composed binary-addition client.

The row host treats the retained pair opaquely through
`TM2BinaryAttachmentShift.offsetEncoding`; it does not duplicate the
nested-product parser or inspect the shift machine's internal stacks.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentShiftRow

noncomputable section

/-- Public raw input encoding: two retained offset words followed by a
physically framed row of attachment words. -/
abbrev inputEncoding :
    BitEncoding
      (TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :=
  TM2RetainedWordRow.inputEncoding
    TM2BinaryAttachmentShift.offsetEncoding
    bitstringEncoding

/-- Public raw output encoding for the shifted attachment row. -/
abbrev outputEncoding :
    BitEncoding (List (List Bool)) :=
  TM2RetainedWordRow.outputEncoding
    bitstringEncoding

/-- One-entry operation supplied to the generic row host. -/
abbrev shiftEntry :
    TM2BinaryAttachmentShift.OffsetWords ×
      List Bool → List Bool :=
  TM2BinaryAttachmentShift.shiftWords

/-- The independently audited one-entry composed machine, viewed through
the generic host's client interface. -/
abbrev entryWitness :
    TM2RetainedWordRow.EntryWitness
      TM2BinaryAttachmentShift.offsetEncoding
      bitstringEncoding
      bitstringEncoding
      shiftEntry :=
  TM2BinaryAttachmentShift.shiftWordsPolytimeWitness

/-- Shift every raw attachment word under one retained pair of offsets. -/
abbrev shiftRowWords :
    TM2BinaryAttachmentShift.OffsetWords ×
      List (List Bool) →
        List (List Bool) :=
  TM2RetainedWordRow.mapWords shiftEntry

/-- Raw attachment-row shifting has polynomial output growth. -/
theorem shiftRowWords_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding outputEncoding shiftRowWords :=
  TM2RetainedWordRow.mapWords_polynomialOutputSize
    TM2BinaryAttachmentShift.offsetEncoding
    bitstringEncoding
    bitstringEncoding
    shiftEntry
    TM2BinaryAttachmentShift.shiftWords_polynomialOutputSize

/-- Explicit standard composed machine for raw attachment-row shifting. -/
noncomputable def shiftRowWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      inputEncoding.encode
      outputEncoding.encode
      shiftRowWords :=
  TM2RetainedWordRow.mapWordsPolytimeWitness
    entryWitness
    TM2BinaryAttachmentShift.shiftWords_polynomialOutputSize

/-- Raw parity-selected attachment-row shifting is polynomial-time in
genuine encoded bit length. -/
theorem shiftRowWords_polytime :
    PolytimeComputable
      inputEncoding outputEncoding shiftRowWords :=
  ⟨shiftRowWordsPolytimeWitness⟩

end

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentShiftRow
