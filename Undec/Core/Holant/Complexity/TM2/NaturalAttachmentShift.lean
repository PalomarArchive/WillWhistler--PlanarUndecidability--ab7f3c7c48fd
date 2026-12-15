module

public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShift.Endpoint
public import Undec.Core.Holant.Diagram.RawDisjoint

/-!
# Canonical-natural parity-selected attachment shifting

The raw composed machine is transported literally to two canonical natural
offsets and one canonical natural attachment entry.  Its semantic function
is exactly `RawShapeCode.shiftAttachment`, including the even vertex-tag
and odd boundary-tag convention used by raw disjoint union.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalAttachmentShift

/-- Canonical nested-product input encoding. -/
abbrev inputEncoding :
    BitEncoding ((ℕ × ℕ) × ℕ) :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    natBitEncoding

/-- Public canonical shift operation. -/
def shiftAttachment
    (values : (ℕ × ℕ) × ℕ) : ℕ :=
  Undec.Core.Holant.Diagram.RawShapeCode.shiftAttachment
    values.1.1 values.1.2 values.2

/-- View canonical naturals as the arbitrary raw words consumed by the
composed machine. -/
def encodeNaturalInput
    (values : (ℕ × ℕ) × ℕ) :
    TM2BinaryAttachmentShift.InputWords :=
  ((natBitEncoding.encode values.1.1,
      natBitEncoding.encode values.1.2),
    natBitEncoding.encode values.2)

/-- The raw nested-product input is literally the canonical natural input
word. -/
theorem encodeNaturalInput_input_encode
    (values : (ℕ × ℕ) × ℕ) :
    TM2BinaryAttachmentShift.inputEncoding.encode
        (encodeNaturalInput values) =
      inputEncoding.encode values := by
  rcases values with ⟨⟨vertex, boundary⟩, entry⟩
  simp [encodeNaturalInput,
    TM2BinaryAttachmentShift.inputEncoding,
    TM2BinaryAttachmentShift.offsetEncoding,
    inputEncoding, prodBitEncoding_encode,
    bitstringEncoding_encode]

/-- On canonical inputs, raw parity selection chooses exactly the offset
specified by the natural attachment tag. -/
theorem selectedOffset_encodeNat
    (vertex boundary entry : ℕ) :
    TM2BinaryAttachmentShift.selectedOffset
        ((natBitEncoding.encode vertex,
            natBitEncoding.encode boundary),
          natBitEncoding.encode entry) =
      natBitEncoding.encode
        (if entry % 2 = 0 then vertex else boundary) := by
  unfold TM2BinaryAttachmentShift.selectedOffset
  rw [natBitEncoding_head_eq_mod_two]
  have hmod :
      entry % 2 < 2 :=
    Nat.mod_lt entry (by decide)
  by_cases heven : entry % 2 = 0
  · simp [heven]
  · have hodd : entry % 2 = 1 := by
      omega
    simp [hodd]

/-- The arbitrary-word machine computes the literal raw disjoint-union
attachment shift on canonical naturals. -/
theorem shiftWords_encodeNat
    (vertex boundary entry : ℕ) :
    TM2BinaryAttachmentShift.shiftWords
        ((natBitEncoding.encode vertex,
            natBitEncoding.encode boundary),
          natBitEncoding.encode entry) =
      natBitEncoding.encode
        (Undec.Core.Holant.Diagram.RawShapeCode.shiftAttachment
          vertex boundary entry) := by
  rw [TM2BinaryAttachmentShift.shiftWords_eq_encode,
    selectedOffset_encodeNat]
  simp only [littleEndianValue_encodeNat]
  unfold Undec.Core.Holant.Diagram.RawShapeCode.shiftAttachment
  split <;> simp

/-- The raw output word is literally the canonical natural output word. -/
theorem shiftWords_output_encode
    (values : (ℕ × ℕ) × ℕ) :
    bitstringEncoding.encode
        (TM2BinaryAttachmentShift.shiftWords
          (encodeNaturalInput values)) =
      natBitEncoding.encode
        (shiftAttachment values) := by
  rcases values with ⟨⟨vertex, boundary⟩, entry⟩
  simpa [encodeNaturalInput, shiftAttachment,
    bitstringEncoding_encode] using
      shiftWords_encodeNat vertex boundary entry

/-- Canonical attachment shifting has polynomial output growth. -/
theorem shiftAttachment_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding natBitEncoding shiftAttachment :=
  PolynomialOutputSize.transport_encoding
    encodeNaturalInput shiftAttachment
    encodeNaturalInput_input_encode
    shiftWords_output_encode
    TM2BinaryAttachmentShift.shiftWords_polynomialOutputSize

/-- Literal raw disjoint-union attachment shifting is polynomial-time in
genuine encoded bit length. -/
theorem shiftAttachment_polytime :
    PolytimeComputable
      inputEncoding natBitEncoding shiftAttachment :=
  PolytimeComputable.transport_encoding
    encodeNaturalInput shiftAttachment
    encodeNaturalInput_input_encode
    shiftWords_output_encode
    TM2BinaryAttachmentShift.shiftWords_polytime

end Undec.Core.Holant.Complexity.TM2NaturalAttachmentShift
