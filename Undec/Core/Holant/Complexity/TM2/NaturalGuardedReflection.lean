module

public import Undec.Core.Holant.Complexity.TM2.BinaryGuardedReflection

/-!
# Guarded reflection of canonical binary naturals

This module specialises the data-retaining raw-word machine to the total
natural operation

```text
(bound, value) ↦
  if value < bound then bound - 1 - value else value.
```

The out-of-range branch is essential for unchecked raw syntax: it preserves
malformed boundary labels rather than silently truncating them.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalGuardedReflection

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Guarded reflection of a natural below a supplied exclusive bound. -/
def guardedReflect
    (values : ℕ × ℕ) : ℕ :=
  if values.2 < values.1 then
    values.1 - 1 - values.2
  else
    values.2

/-- The raw-word operation agrees literally with canonical natural
encoding. -/
theorem guardedReflectionWords_encodeNat
    (bound value : ℕ) :
    TM2BinaryGuardedReflection.guardedReflectionWords
        (natBitEncoding.encode bound,
          natBitEncoding.encode value) =
      natBitEncoding.encode
        (guardedReflect (bound, value)) := by
  by_cases hvalue : value < bound
  · have hborrow :
        binaryBorrowOut true
            (natBitEncoding.encode bound)
            (natBitEncoding.encode value) =
          false := by
      rw [binaryBorrowOut_eq_decide,
        littleEndianValue_encodeNat,
        littleEndianValue_encodeNat]
      simp
      omega
    have difference :=
      binaryTruncatedDifferenceBits_encodeNat_sub_succ
        bound value
    rw [TM2BinaryGuardedReflection.guardedReflectionWords,
      TM2BinaryGuardedReflection.finishWord, hborrow]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [binaryTruncatedDifferenceBits,
      hborrow] at difference
    rw [difference]
    simp only [guardedReflect, hvalue, ↓reduceIte]
    congr 1
    omega
  · have hborrow :
        binaryBorrowOut true
            (natBitEncoding.encode bound)
            (natBitEncoding.encode value) =
          true := by
      rw [binaryBorrowOut_eq_decide,
        littleEndianValue_encodeNat,
        littleEndianValue_encodeNat]
      simp
      omega
    rw [TM2BinaryGuardedReflection.guardedReflectionWords,
      TM2BinaryGuardedReflection.finishWord, hborrow]
    simp [guardedReflect, hvalue]

/-- Exact canonical run inherited from the raw guarded-reflection machine. -/
def guardedReflect_evalsInTime
    (bound value : ℕ) :
    StateTransition.EvalsToInTime
      TM2BinaryGuardedReflection.machine.step
      (Turing.initList
        TM2BinaryGuardedReflection.machine
        ((prodBitEncoding
            natBitEncoding natBitEncoding).encode
          (bound, value)))
      (some
        (Turing.haltList
          TM2BinaryGuardedReflection.machine
          (natBitEncoding.encode
            (guardedReflect (bound, value)))))
      (TM2BinaryGuardedReflection.reflectionTime
        (natBitEncoding.encode bound)
        (natBitEncoding.encode value)) := by
  have run :=
    TM2BinaryGuardedReflection.guardedReflectionWords_evalsInTime
      (natBitEncoding.encode bound)
      (natBitEncoding.encode value)
  simpa only [prodBitEncoding_encode,
    bitstringEncoding_encode,
    guardedReflectionWords_encodeNat] using run

/-- The inherited exact run fits `4X+2` in canonical encoded-pair length. -/
theorem guardedReflect_time_le
    (bound value : ℕ) :
    TM2BinaryGuardedReflection.reflectionTime
        (natBitEncoding.encode bound)
        (natBitEncoding.encode value) ≤
      4 *
          (prodBitEncoding
              natBitEncoding natBitEncoding).size
            (bound, value) +
        2 := by
  have bound :=
    TM2BinaryGuardedReflection.reflectionTime_le
      (natBitEncoding.encode bound)
      (natBitEncoding.encode value)
  simpa only [BitEncoding.size,
    prodBitEncoding_encode,
    bitstringEncoding_encode] using bound

/-- Canonical guarded reflection is no longer than its encoded input pair. -/
theorem guardedReflect_size_le
    (bound value : ℕ) :
    natBitEncoding.size
        (guardedReflect (bound, value)) ≤
      (prodBitEncoding
        natBitEncoding natBitEncoding).size
          (bound, value) := by
  have raw :=
    TM2BinaryGuardedReflection.guardedReflectionWords_size_le
      (natBitEncoding.encode bound,
        natBitEncoding.encode value)
  simpa only [BitEncoding.size,
    guardedReflectionWords_encodeNat,
    prodBitEncoding_encode,
    bitstringEncoding_encode] using raw

/-- Canonical guarded reflection has polynomial output size. -/
theorem guardedReflect_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      guardedReflect := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨bound, value⟩
  have size := guardedReflect_size_le bound value
  simpa using size.trans
    (Nat.le_add_right
      ((prodBitEncoding
        natBitEncoding natBitEncoding).size
          (bound, value))
      1)

/-- Explicit standard-machine witness for canonical guarded reflection. -/
noncomputable def guardedReflectPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        natBitEncoding natBitEncoding).encode
      natBitEncoding.encode
      guardedReflect where
  tm := TM2BinaryGuardedReflection.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 4 * Polynomial.X + 2
  outputsFun values := by
    rcases values with ⟨bound, value⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((prodBitEncoding
                natBitEncoding natBitEncoding).encode
              (bound, value)).length
            (4 * Polynomial.X + 2))
        (guardedReflect_evalsInTime bound value)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            guardedReflect_time_le bound value)
    convert run using 1 <;> simp

/-- Canonical guarded reflection reaches Undec.Core.Holant's standard polynomial-time
endpoint. -/
theorem guardedReflect_polytime :
    PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      guardedReflect :=
  ⟨guardedReflectPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2NaturalGuardedReflection
