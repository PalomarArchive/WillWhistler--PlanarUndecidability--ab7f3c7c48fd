module

public import Undec.Core.Holant.Complexity.TM2.FramedListAppend.Run

/-!
# Bit bounds for framed-list append

This file proves the exact affine runtime majorant and encoded-output bound
after the transition system and exact run have been completed.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListAppend

/-- The body of a framed list is exactly two bits shorter than its complete
encoding. -/
theorem framedListBody_length_add_two
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α) :
    (framedListBody encoding values).length + 2 =
      (listBitEncoding encoding).size values := by
  simp [BitEncoding.size,
    listBitEncoding_encode_eq_body]

/-- Closed form of the exact append runtime in terms of the two complete
list-encoding lengths. -/
theorem appendTime_eq
    {α : Type*}
    (encoding : BitEncoding α)
    (first second : List α) :
    appendTime encoding first second =
      3 * (listBitEncoding encoding).size first +
        2 * (listBitEncoding encoding).size second +
        3 := by
  have hbody :=
    framedListBody_length_add_two
      encoding first
  simp only [appendTime]
  omega

/-- The exact run fits `2X+1` in the complete product-encoded input length. -/
theorem appendTime_le
    {α : Type*}
    (encoding : BitEncoding α)
    (first second : List α) :
    appendTime encoding first second ≤
      2 * (inputEncoding encoding).size
          (first, second) +
        1 := by
  rw [appendTime_eq]
  simp only [inputEncoding,
    prodBitEncoding_size]
  omega

/-- Concatenating two lists cannot exceed their self-delimiting product
input length. -/
theorem append_size_le_inputSize
    {α : Type*}
    (encoding : BitEncoding α)
    (first second : List α) :
    (outputEncoding encoding).size
        (appendValues (first, second)) ≤
      (inputEncoding encoding).size
        (first, second) := by
  have happend :=
    listBitEncoding_size_append
      encoding first second
  simp only [appendValues, outputEncoding,
    inputEncoding, prodBitEncoding_size]
  omega

/-- Framed semantic list append has polynomial encoded-output growth. -/
theorem append_polynomialOutputSize
    {α : Type*}
    (encoding : BitEncoding α) :
    PolynomialOutputSize
      (inputEncoding encoding)
      (outputEncoding encoding)
      appendValues := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨first, second⟩
  have hsize :=
    append_size_le_inputSize
      encoding first second
  simpa using hsize.trans
    (Nat.le_add_right
      ((inputEncoding encoding).size
        (first, second)) 1)

end Undec.Core.Holant.Complexity.TM2FramedListAppend
