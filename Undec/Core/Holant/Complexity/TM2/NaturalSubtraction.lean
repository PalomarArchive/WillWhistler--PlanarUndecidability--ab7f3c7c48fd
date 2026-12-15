module

public import Undec.Core.Holant.Complexity.TM2.BinarySubtraction

/-!
# Truncated subtraction of canonical binary naturals

This module specialises the audited raw little-endian subtraction machine to
canonical natural words.  A Boolean parameter fixes the incoming borrow:

* `false` computes `first - second`;
* `true` computes `first - (second + 1)`.

Both outputs use canonical `natBitEncoding`, including the empty word for
zero and underflow.  The module supplies exact runs, output-size bounds, and
standard polynomial-time endpoints.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalSubtraction

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Natural subtraction with an optional incoming unit borrow. -/
def subtractWithBorrow
    (incomingBorrow : Bool)
    (values : ℕ × ℕ) : ℕ :=
  values.1 - (values.2 + incomingBorrow.toNat)

/-- Exact canonical run inherited from the shared raw-word subtraction
machine. -/
def subtractWithBorrow_evalsInTime
    (incomingBorrow : Bool)
    (first second : ℕ) :
    StateTransition.EvalsToInTime
      (TM2BinarySubtraction.machine
        incomingBorrow).step
      (Turing.initList
        (TM2BinarySubtraction.machine incomingBorrow)
        ((prodBitEncoding
            natBitEncoding natBitEncoding).encode
          (first, second)))
      (some
        (Turing.haltList
          (TM2BinarySubtraction.machine incomingBorrow)
          (natBitEncoding.encode
            (subtractWithBorrow incomingBorrow
              (first, second)))))
      (TM2BinarySubtraction.subtractionTime
        incomingBorrow
        (natBitEncoding.encode first)
        (natBitEncoding.encode second)) := by
  have run :=
    TM2BinarySubtraction.truncatedDifferenceWords_evalsInTime
      incomingBorrow
      (natBitEncoding.encode first)
      (natBitEncoding.encode second)
  have answer :=
    binaryTruncatedDifferenceBits_encodeNat
      incomingBorrow first second
  simpa only [prodBitEncoding_encode,
    bitstringEncoding_encode,
    TM2BinarySubtraction.truncatedDifferenceWords,
    subtractWithBorrow, answer] using run

/-- The inherited exact run fits `3X+2` in canonical encoded-pair length. -/
theorem subtractWithBorrow_time_le
    (incomingBorrow : Bool)
    (first second : ℕ) :
    TM2BinarySubtraction.subtractionTime
        incomingBorrow
        (natBitEncoding.encode first)
        (natBitEncoding.encode second) ≤
      3 *
          (prodBitEncoding
              natBitEncoding natBitEncoding).size
            (first, second) +
        2 := by
  have bound :=
    TM2BinarySubtraction.subtractionTime_le
      incomingBorrow
      (natBitEncoding.encode first)
      (natBitEncoding.encode second)
  simpa only [BitEncoding.size,
    prodBitEncoding_encode,
    bitstringEncoding_encode] using bound

/-- Truncated subtraction output is bounded by the first input's canonical
binary length. -/
theorem subtractWithBorrow_size_le_first
    (incomingBorrow : Bool)
    (first second : ℕ) :
    natBitEncoding.size
        (subtractWithBorrow incomingBorrow
          (first, second)) ≤
      natBitEncoding.size first := by
  apply natBitEncoding_size_mono
  exact Nat.sub_le first _

/-- Canonical subtraction has polynomial output size under the exact product
encoding. -/
theorem subtractWithBorrow_polynomialOutputSize
    (incomingBorrow : Bool) :
    PolynomialOutputSize
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      (subtractWithBorrow incomingBorrow) := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨first, second⟩
  have bound :=
    subtractWithBorrow_size_le_first
      incomingBorrow first second
  calc
    natBitEncoding.size
        (subtractWithBorrow incomingBorrow
          (first, second)) ≤
        natBitEncoding.size first :=
      bound
    _ ≤
        1 *
          ((prodBitEncoding
              natBitEncoding natBitEncoding).size
                (first, second) +
            1) ^ 1 := by
      simp
      omega

/-- Explicit standard-machine witness for canonical subtraction with fixed
incoming borrow. -/
noncomputable def subtractWithBorrowPolytimeWitness
    (incomingBorrow : Bool) :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        natBitEncoding natBitEncoding).encode
      natBitEncoding.encode
      (subtractWithBorrow incomingBorrow) where
  tm := TM2BinarySubtraction.machine incomingBorrow
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 3 * Polynomial.X + 2
  outputsFun values := by
    rcases values with ⟨first, second⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((prodBitEncoding
                natBitEncoding natBitEncoding).encode
              (first, second)).length
            (3 * Polynomial.X + 2))
        (subtractWithBorrow_evalsInTime
          incomingBorrow first second)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            subtractWithBorrow_time_le
              incomingBorrow first second)
    convert run using 1 <;> simp

/-- Canonical subtraction with fixed incoming borrow reaches Undec.Core.Holant's
standard polynomial-time endpoint. -/
theorem subtractWithBorrow_polytime
    (incomingBorrow : Bool) :
    PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      (subtractWithBorrow incomingBorrow) :=
  ⟨subtractWithBorrowPolytimeWitness
    incomingBorrow⟩

/-- Ordinary truncated natural subtraction. -/
abbrev subtract : ℕ × ℕ → ℕ :=
  subtractWithBorrow false

/-- Truncated subtraction of the successor of the second input. -/
abbrev subtractSucc : ℕ × ℕ → ℕ :=
  subtractWithBorrow true

@[simp]
theorem subtract_apply
    (first second : ℕ) :
    subtract (first, second) = first - second := by
  simp [subtractWithBorrow]

@[simp]
theorem subtractSucc_apply
    (first second : ℕ) :
    subtractSucc (first, second) =
      first - (second + 1) := by
  simp [subtractWithBorrow]

/-- Ordinary subtraction is polynomial-time. -/
theorem subtract_polytime :
    PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      subtract :=
  subtractWithBorrow_polytime false

/-- Subtracting the successor of the second input is polynomial-time. -/
theorem subtractSucc_polytime :
    PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      subtractSucc :=
  subtractWithBorrow_polytime true

end Undec.Core.Holant.Complexity.TM2NaturalSubtraction
