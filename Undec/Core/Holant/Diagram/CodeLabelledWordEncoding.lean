module

public import Undec.Core.Holant.Diagram.CodeLabelledRawBackedEncoding

/-!
# Opaque words for arity-dependent vertex labels

The dependent finite-table encoder is literally a framed list of each
vertex label's encoded bitstring. This representation lets shape machines
carry labels without decoding them or assuming one label type for all
arities. Each operation must still prove that surviving vertices retain
the arity selecting their original label encoder.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

/-- The shape and an opaque framed list of vertex-label bitstrings. -/
def wordFlatEncoding :
    BitEncoding (ShapeCode × List (List Bool)) :=
  prodBitEncoding ShapeCode.rawBackedBitEncoding
    (listBitEncoding bitstringEncoding)

/-- Serialize every vertex label with the encoder chosen by its arity. -/
def encodedWords {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) : List (List Bool) :=
  List.ofFn fun vertex =>
    (signatureEncoding (code.shape.arity vertex)).encode
      (code.signatureCode vertex)

/-- Forget dependent label values after encoding each of them once. -/
def wordFlat {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    ShapeCode × List (List Bool) :=
  (code.shape, encodedWords signatureEncoding code)

/-- Exposing label payloads changes no encoded bit. This equality includes
empty vertex tables and arbitrary arity-dependent label encodings. -/
theorem rawBacked_encode_eq_wordFlat
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    wordFlatEncoding.encode (wordFlat signatureEncoding code) =
      (rawBackedBitEncoding signatureEncoding).encode code := by
  rfl

/-- Encode each dependent label into an ordinary bitstring label while
retaining the shape. This is the typed view of the opaque word list. -/
def codeWords {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    LabelledCode (fun _ => List Bool) where
  shape := code.shape
  signatureCode vertex :=
    (signatureEncoding (code.shape.arity vertex)).encode
      (code.signatureCode vertex)

/-- The dependent code and its opaque-word version have identical raw
bitstrings, including all shape and list framing. -/
theorem rawBacked_encode_eq_codeWords
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    (rawBackedBitEncoding (fun _ => bitstringEncoding)).encode
        (codeWords signatureEncoding code) =
      (rawBackedBitEncoding signatureEncoding).encode code := by
  rfl

end Undec.Core.Holant.Diagram.LabelledCode
