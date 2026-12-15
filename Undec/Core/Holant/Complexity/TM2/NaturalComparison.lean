module

public import Undec.Core.Holant.Complexity.TM2.BinaryComparison

/-!
# Strict comparison of canonical binary naturals

This module specialises the audited little-endian word-comparison machine to
mathlib's canonical binary natural encoding.  It contains no new parser or
arithmetic implementation: the exact run is the raw machine run, while the
semantic bridge is the independently proved arithmetic meaning of canonical
natural words.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalComparison

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Boolean strict comparison on a pair of naturals. -/
def lessThan
    (values : ℕ × ℕ) : Bool :=
  decide (values.1 < values.2)

/-- Exact canonical run inherited from the raw little-endian comparison
machine. -/
def lessThan_evalsInTime
    (first second : ℕ) :
    StateTransition.EvalsToInTime
      TM2BinaryComparison.machine.step
      (Turing.initList
        TM2BinaryComparison.machine
        ((prodBitEncoding
            natBitEncoding natBitEncoding).encode
          (first, second)))
      (some
        (Turing.haltList
          TM2BinaryComparison.machine
          (boolBitEncoding.encode
            (lessThan (first, second)))))
      (TM2BinaryComparison.comparisonTime
        (natBitEncoding.encode first)
        (natBitEncoding.encode second)) := by
  have run :=
    TM2BinaryComparison.lessThanWords_evalsInTime
      (natBitEncoding.encode first)
      (natBitEncoding.encode second)
  have answer :
      TM2BinaryComparison.lessThanWords
          (natBitEncoding.encode first,
            natBitEncoding.encode second) =
        decide (first < second) := by
    rw [TM2BinaryComparison.lessThanWords_eq_decide,
      littleEndianValue_encodeNat,
      littleEndianValue_encodeNat]
  simpa only [prodBitEncoding_encode,
    bitstringEncoding_encode,
    boolBitEncoding_encode,
    lessThan, answer] using run

/-- The inherited exact run fits `3X+1` in the canonical encoded pair
length. -/
theorem lessThan_time_le
    (first second : ℕ) :
    TM2BinaryComparison.comparisonTime
        (natBitEncoding.encode first)
        (natBitEncoding.encode second) ≤
      3 *
          (prodBitEncoding
              natBitEncoding natBitEncoding).size
            (first, second) +
        1 := by
  have bound :=
    TM2BinaryComparison.comparisonTime_le
      (natBitEncoding.encode first)
      (natBitEncoding.encode second)
  simpa only [BitEncoding.size,
    prodBitEncoding_encode,
    bitstringEncoding_encode] using bound

/-- Explicit standard-machine witness for strict natural comparison. -/
noncomputable def lessThanPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        natBitEncoding natBitEncoding).encode
      boolBitEncoding.encode
      lessThan where
  tm := TM2BinaryComparison.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 3 * Polynomial.X + 1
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
            (3 * Polynomial.X + 1))
        (lessThan_evalsInTime first second)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            lessThan_time_le first second)
    convert run using 1 <;> simp

/-- Strict natural comparison has constant one-bit encoded output size. -/
theorem lessThan_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding
        natBitEncoding natBitEncoding)
      boolBitEncoding
      lessThan := by
  refine ⟨1, 0, ?_⟩
  intro values
  simp

/-- Strict natural comparison reaches Undec.Core.Holant's standard polynomial-time
endpoint. -/
theorem lessThan_polytime :
    PolytimeComputable
      (prodBitEncoding
        natBitEncoding natBitEncoding)
      boolBitEncoding
      lessThan :=
  ⟨lessThanPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2NaturalComparison
