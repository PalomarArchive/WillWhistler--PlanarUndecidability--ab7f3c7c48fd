module

public import Undec.Core.Holant.Complexity.TM2.BinaryCompressOne.Run

/-!
# Binary one-index compression: bit-complexity bounds

The exact machine count is bounded only by physical encoded lengths.  The
complete run fits `5X+2`, and the canonical output is no longer than the
original index word, hence no longer than the complete product input.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryCompressOne

open Undec.Core.Holant.Encoding.IndexRemoval

/-- Comparison still takes exactly two transitions per occupied padded
column. -/
theorem buildTime_eq_two_mul_length
    (borrow : Bool)
    (first second : List Bool) :
    buildTime first second =
      2 *
        (binaryDifferenceBits
          borrow first second).length :=
  TM2BinarySubtraction.buildTime_eq_two_mul_length
    borrow first second

/-- Either terminal route is bounded by three scans of the retained index
plus its fixed dispatch cost. -/
theorem finishTime_le
    (finalBorrow : Bool)
    (index : List Bool) :
    finishTime finalBorrow index ≤
      3 * index.length + 5 := by
  cases finalBorrow <;>
    simp [finishTime]
  omega

/-- The complete exact run fits `5X+2` in the public self-delimiting
product-input length. -/
theorem compressionTime_le
    (removed index : List Bool) :
    compressionTime removed index ≤
      5 *
          (prodBitEncoding
              bitstringEncoding bitstringEncoding).size
            (removed, index) +
        2 := by
  have build :=
    buildTime_eq_two_mul_length
      false removed index
  have digits :=
    binaryDifferenceBits_length_le
      false removed index
  have finish :=
    finishTime_le
      (binaryBorrowOut false removed index)
      index
  simp only [prodBitEncoding_size,
    bitstringEncoding_size]
  unfold compressionTime
  omega

/-- Displayed polynomial time majorant. -/
noncomputable def compressionTimePolynomial :
    Polynomial ℕ :=
  5 * Polynomial.X + 2

@[simp]
theorem compressionTimePolynomial_eval
    (inputLength : ℕ) :
    compressionTimePolynomial.eval inputLength =
      5 * inputLength + 2 := by
  simp [compressionTimePolynomial]

/-- Canonical compression output is no longer than the original physical
index word. -/
theorem compressOneWords_size_le_index
    (removed index : List Bool) :
    bitstringEncoding.size
        (compressOneWords (removed, index)) ≤
      index.length := by
  have compressed :=
    natBitEncoding_size_mono
      (compressOne_le
        (littleEndianValue removed)
        (littleEndianValue index))
  have canonical :=
    canonicalLittleEndian_length_le index
  change
    natBitEncoding.size
        (compressOne
          (littleEndianValue removed)
          (littleEndianValue index)) ≤
      index.length
  calc
    natBitEncoding.size
        (compressOne
          (littleEndianValue removed)
          (littleEndianValue index)) ≤
        natBitEncoding.size
          (littleEndianValue index) :=
      compressed
    _ = (canonicalLittleEndian index).length := by
      rw [canonicalLittleEndian_eq_encode]
      rfl
    _ ≤ index.length :=
      canonical

/-- Raw compression output is bounded by the complete encoded input. -/
theorem compressOneWords_size_le
    (words : List Bool × List Bool) :
    bitstringEncoding.size
        (compressOneWords words) ≤
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).size words := by
  rcases words with ⟨removed, index⟩
  have output :=
    compressOneWords_size_le_index removed index
  simpa only [prodBitEncoding_size,
    bitstringEncoding_size] using
    output.trans (by omega)

/-- Raw one-index compression has polynomial output size. -/
theorem compressOneWords_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      bitstringEncoding
      compressOneWords := by
  refine ⟨1, 1, ?_⟩
  intro words
  have bound :=
    compressOneWords_size_le words
  simpa using bound.trans
    (Nat.le_add_right
      ((prodBitEncoding
        bitstringEncoding bitstringEncoding).size words)
      1)

end Undec.Core.Holant.Complexity.TM2BinaryCompressOne
