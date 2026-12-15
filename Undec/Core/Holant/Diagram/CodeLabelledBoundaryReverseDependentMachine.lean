module

public import Undec.Core.Holant.Diagram.CodeLabelledWordEncoding
public import Undec.Core.Holant.Diagram.CodeLabelledBoundaryReverseMachine
public import Undec.Core.Holant.Diagram.CodeRawBackedBoundaryReverse
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Boundary reversal with arity-dependent vertex labels

Boundary reversal changes no internal arity. The existing shape TM2 can
therefore retain every label's encoded payload as an opaque framed word.
Exact serialization equality transports the resulting finite machine to
the native dependent labelled-code encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Reverse the ordered external boundary, retaining every dependent
vertex label. -/
def reverseBoundaryDependent
    {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode) :
    LabelledCode SignatureCode where
  shape := code.shape.reverseBoundary
  signatureCode := code.signatureCode

private theorem ext_of_shape_signature
    {SignatureCode : ℕ → Type}
    {first second : LabelledCode SignatureCode}
    (hshape : first.shape = second.shape)
    (hsignature : HEq first.signatureCode second.signatureCode) :
    first = second := by
  cases first with
  | mk firstShape firstSignature =>
    cases second with
    | mk secondShape secondSignature =>
      cases hshape
      cases hsignature
      rfl

/-- Two complete boundary reversals recover the original dependent-labelled
code, including all vertex signatures. -/
@[simp] theorem reverseBoundaryDependent_reverseBoundaryDependent
    {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode) :
    reverseBoundaryDependent (reverseBoundaryDependent code) = code := by
  apply ext_of_shape_signature
  · exact ShapeCode.reverseBoundary_reverseBoundary code.shape
  · rfl

theorem reverseBoundaryDependent_wellFormed
    {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode)
    (hwell : code.shape.WellFormed) :
    (reverseBoundaryDependent code).shape.WellFormed :=
  code.shape.reverseBoundary_wellFormed hwell

/-- The raw shape changes, while the list of arity-indexed label words
stays byte-for-byte identical. -/
theorem wordFlat_reverseBoundaryDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    wordFlat signatureEncoding (reverseBoundaryDependent code) =
      (code.shape.reverseBoundary,
        encodedWords signatureEncoding code) := by
  rfl

/-- Opaque-word conversion commutes with reversing the boundary order. -/
theorem codeWords_reverseBoundaryDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    codeWords signatureEncoding (reverseBoundaryDependent code) =
      reverseBoundaryConstant (codeWords signatureEncoding code) := by
  rfl

/-- The finite shape-reversal TM2 carries the opaque label-word list. -/
private noncomputable def wordReverseProgram :
    Program
      (ShapeCode × List (List Bool))
      (ShapeCode × List (List Bool))
      wordFlatEncoding wordFlatEncoding :=
  ShapeCode.reverseBoundaryProgramRawBacked.mapFirst
    (listBitEncoding bitstringEncoding)

/-- Standard two-tape polynomial-time reversal under the full dependent
raw-backed input and output encodings, uniform in the arity-indexed label
family and its encoders. -/
noncomputable def reverseBoundaryDependentProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program
      (LabelledCode SignatureCode)
      (LabelledCode SignatureCode)
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) where
  run := reverseBoundaryDependent
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := wordFlat signatureEncoding)
      (function := reverseBoundaryDependent)
      (raw := wordReverseProgram.outputSize)
    · intro code
      exact rawBacked_encode_eq_wordFlat signatureEncoding code
    · intro code
      change wordFlatEncoding.encode
        (code.shape.reverseBoundary,
          encodedWords signatureEncoding code) = _
      rw [← wordFlat_reverseBoundaryDependent]
      exact rawBacked_encode_eq_wordFlat signatureEncoding _
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := wordFlat signatureEncoding)
      (function := reverseBoundaryDependent)
      (raw := wordReverseProgram.polytime)
    · intro code
      exact rawBacked_encode_eq_wordFlat signatureEncoding code
    · intro code
      change wordFlatEncoding.encode
        (code.shape.reverseBoundary,
          encodedWords signatureEncoding code) = _
      rw [← wordFlat_reverseBoundaryDependent]
      exact rawBacked_encode_eq_wordFlat signatureEncoding _

end Undec.Core.Holant.Diagram.LabelledCode
