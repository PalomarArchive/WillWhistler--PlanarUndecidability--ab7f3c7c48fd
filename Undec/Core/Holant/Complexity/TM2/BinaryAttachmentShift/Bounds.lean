module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShift.Run

/-!
# Polynomial bounds for attachment-shift preparation

The parser and builder have a compact exact cost formula.  This module
then bounds both time and the intermediate addition-input word directly by
the complete nested-product input length.  It introduces no transition
equation.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift

/-- Closed form of the exact preparation cost. -/
theorem preparationTime_eq
    (vertex boundary entry : List Bool) :
    preparationTime vertex boundary entry =
      9 * vertex.length +
        5 * boundary.length +
        2 * entry.length + 11 := by
  simp [preparationTime, parseTime, buildTime,
    productFirstFrame_length]
  omega

/-- Exact physical input length of the nested offset/entry product. -/
theorem inputSize_eq
    (vertex boundary entry : List Bool) :
    inputEncoding.size ((vertex, boundary), entry) =
      4 * vertex.length +
        2 * boundary.length +
        entry.length + 3 := by
  simp [inputEncoding, offsetEncoding,
    prodBitEncoding_size, bitstringEncoding_size]
  omega

/-- Linear polynomial used by the standard witness. -/
noncomputable def preparationTimePolynomial :
    Polynomial ℕ :=
  Polynomial.C 3 * (Polynomial.X + 1)

@[simp]
theorem preparationTimePolynomial_eval
    (inputSize : ℕ) :
    preparationTimePolynomial.eval inputSize =
      3 * (inputSize + 1) := by
  simp [preparationTimePolynomial]

/-- Exact preparation time is at most three times the complete input length
plus one. -/
theorem preparationTime_le
    (vertex boundary entry : List Bool) :
    preparationTime vertex boundary entry ≤
      preparationTimePolynomial.eval
        (inputEncoding.size
          ((vertex, boundary), entry)) := by
  rw [preparationTimePolynomial_eval,
    preparationTime_eq, inputSize_eq]
  omega

/-- The selected offset cannot exceed the aggregate physical offset
payload. -/
theorem selectedOffset_length_le
    (vertex boundary entry : List Bool) :
    (selectedOffset
      ((vertex, boundary), entry)).length ≤
        vertex.length + boundary.length := by
  simp only [selectedOffset]
  split <;> omega

/-- The prepared addition input has linear encoded size. -/
theorem prepareWords_size_le
    (vertex boundary entry : List Bool) :
    additionInputEncoding.size
        (prepareWords ((vertex, boundary), entry)) ≤
      2 *
        (inputEncoding.size
            ((vertex, boundary), entry) + 1) := by
  have hselected :=
    selectedOffset_length_le vertex boundary entry
  simp only [prepareWords, additionInputEncoding,
    prodBitEncoding_size, bitstringEncoding_size,
    List.length_cons]
  omega

/-- Polynomial representation growth of the intermediate addition input. -/
theorem prepareWords_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding additionInputEncoding prepareWords := by
  refine ⟨2, 1, ?_⟩
  rintro ⟨⟨vertex, boundary⟩, entry⟩
  simpa [pow_one] using
    prepareWords_size_le vertex boundary entry

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift
