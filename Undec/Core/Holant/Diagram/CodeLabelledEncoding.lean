module

public import Undec.Core.Holant.Diagram.CodeEncoding
public import Undec.Core.Holant.Encoding.DependentPair

/-!
# Bit encoding of labelled numeric half-edge codes

The shape is encoded first. Its decoded arity table selects the type and
decoder for each vertex's signature code. This is a reusable representation
for fixed-palette labels and for later generated gadget signatures.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

abbrev Fields (SignatureCode : ℕ → Type) :=
  Σ shape : ShapeCode,
    (vertex : Fin shape.vertexCount) →
      SignatureCode (shape.arity vertex)

def toFields {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode) : Fields SignatureCode :=
  ⟨code.shape, code.signatureCode⟩

def fromFields {SignatureCode : ℕ → Type}
    (fields : Fields SignatureCode) : LabelledCode SignatureCode :=
  ⟨fields.1, fields.2⟩

private theorem fromFields_toFields {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode) :
    fromFields (toFields code) = code := by
  cases code
  rfl

/-- Encode the numeric shape and its arity-indexed signature labels. -/
def bitEncoding {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    BitEncoding (LabelledCode SignatureCode) where
  encode code :=
    (sigmaBitEncoding ShapeCode.bitEncoding
      (fun shape => finitePiBitEncoding
        (fun vertex => signatureEncoding (shape.arity vertex)))).encode
      (toFields code)
  decode bits :=
    fromFields <$>
      (sigmaBitEncoding ShapeCode.bitEncoding
        (fun shape => finitePiBitEncoding
          (fun vertex => signatureEncoding (shape.arity vertex)))).decode bits
  decode_encode code := by
    rw [(sigmaBitEncoding ShapeCode.bitEncoding
      (fun shape => finitePiBitEncoding
        (fun vertex => signatureEncoding (shape.arity vertex)))).decode_encode]
    simp [fromFields_toFields]

@[simp]
theorem bitEncoding_size {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    (bitEncoding signatureEncoding).size code =
      2 * ShapeCode.bitEncoding.size code.shape + 1 +
        (finitePiBitEncoding
          (fun vertex : Fin code.shape.vertexCount =>
            signatureEncoding (code.shape.arity vertex))).size
              code.signatureCode := by
  change (sigmaBitEncoding ShapeCode.bitEncoding
      (fun shape => finitePiBitEncoding
        (fun vertex => signatureEncoding (shape.arity vertex)))).size
      (toFields code) = _
  exact sigmaBitEncoding_size _ _ (toFields code)

end Undec.Core.Holant.Diagram.LabelledCode
