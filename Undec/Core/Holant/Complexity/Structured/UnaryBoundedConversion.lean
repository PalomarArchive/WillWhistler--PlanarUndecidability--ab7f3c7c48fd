module

public import Undec.Core.Holant.Complexity.Structured.FramedListSplitAt
public import Undec.Core.Holant.Complexity.Structured.UnaryRange
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# Converting a bounded binary count to unary

A binary count alone cannot pay for its unary output. This program
receives a separate unary bound, takes that many physical markers at
most, and therefore returns `min count bound` in unary. On inputs where
`count ≤ bound`, it gives an exact binary-to-unary conversion.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant
open Undec.Core.Holant.Complexity

private def boundedMarkerInput (input : ℕ × ℕ) :
    ℕ × List Unit :=
  (input.1, List.replicate input.2 ())

private theorem boundedMarkerInput_encode (input : ℕ × ℕ) :
    (prodBitEncoding natBitEncoding
      (listBitEncoding unitBitEncoding)).encode
        (boundedMarkerInput input) =
      (prodBitEncoding natBitEncoding unaryNatBitEncoding).encode
        input := by
  rfl

private theorem boundedMarkerOutput_encode (input : ℕ × ℕ) :
    (listBitEncoding unitBitEncoding).encode
        ((takeFramedList unitBitEncoding).run
          (boundedMarkerInput input)) =
      unaryNatBitEncoding.encode (min input.1 input.2) := by
  rw [takeFramedList_run]
  change (listBitEncoding unitBitEncoding).encode
      ((List.replicate input.2 ()).take input.1) =
    (listBitEncoding unitBitEncoding).encode
      (List.replicate (min input.1 input.2) ())
  rw [List.take_replicate]

/-- Convert a binary count to unary using an existing unary cap. The
output is the capped count on every input, including an oversized count. -/
noncomputable def boundedBinaryToUnary :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding unaryNatBitEncoding)
      unaryNatBitEncoding where
  run input := min input.1 input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := boundedMarkerInput)
      (function := fun input : ℕ × ℕ => min input.1 input.2)
      (raw := (takeFramedList unitBitEncoding).outputSize)
    · exact boundedMarkerInput_encode
    · exact boundedMarkerOutput_encode
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := boundedMarkerInput)
      (function := fun input : ℕ × ℕ => min input.1 input.2)
      (raw := (takeFramedList unitBitEncoding).polytime)
    · exact boundedMarkerInput_encode
    · exact boundedMarkerOutput_encode

@[simp] theorem boundedBinaryToUnary_run (count bound : ℕ) :
    boundedBinaryToUnary.run (count, bound) = min count bound :=
  rfl

theorem boundedBinaryToUnary_run_of_le
    (count bound : ℕ) (h : count ≤ bound) :
    boundedBinaryToUnary.run (count, bound) = count := by
  simp [h]

/-- Turn the physical frames of any input list into a unary count. The
machine prints one unit marker per actual entry and never trusts a
separate binary length claim. -/
noncomputable def framedListLengthUnary
    {α : Type} (encoding : BitEncoding α) :
    Program (List α) ℕ
      (listBitEncoding encoding) unaryNatBitEncoding where
  run values := values.length
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun values : List α => values.length)
      (raw := (mapFramedList
        (constant encoding unitBitEncoding ())).outputSize)
    · intro _; rfl
    · intro values
      rw [mapFramedList_run]
      change (listBitEncoding unitBitEncoding).encode
          (values.map fun _ => ()) =
        (listBitEncoding unitBitEncoding).encode
          (List.replicate values.length ())
      simp
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun values : List α => values.length)
      (raw := (mapFramedList
        (constant encoding unitBitEncoding ())).polytime)
    · intro _; rfl
    · intro values
      rw [mapFramedList_run]
      change (listBitEncoding unitBitEncoding).encode
          (values.map fun _ => ()) =
        (listBitEncoding unitBitEncoding).encode
          (List.replicate values.length ())
      simp

@[simp] theorem framedListLengthUnary_run
    {α : Type} (encoding : BitEncoding α) (values : List α) :
    (framedListLengthUnary encoding).run values = values.length :=
  rfl

end Undec.Core.Holant.Complexity.Structured
