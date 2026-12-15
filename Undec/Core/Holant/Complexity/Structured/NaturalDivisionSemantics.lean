module

public import Undec.Core.Holant.Encoding.Natural
public import Mathlib.Tactic

/-!
# Binary long-division semantics

The canonical natural code is little-endian. Reversing it exposes bits from
most significant to least significant. A fold maintains quotient and
remainder; each incoming bit doubles the current represented prefix and
adds that bit. At most one subtraction of the divisor is then required.
The zero-divisor branch agrees with Lean's total natural division and mod.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- The value of a word read from most significant to least significant. -/
def msbValue (bits : List Bool) : ℕ :=
  bits.foldl (fun value bit => 2 * value + bit.toNat) 0

theorem msbValue_append_singleton
    (bits : List Bool) (bit : Bool) :
    msbValue (bits ++ [bit]) =
      2 * msbValue bits + bit.toNat := by
  simp [msbValue, List.foldl_append]

theorem msbValue_reverse_eq_littleEndian
    (bits : List Bool) :
    msbValue bits.reverse = littleEndianValue bits := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits ih =>
      rw [List.reverse_cons,
        msbValue_append_singleton, ih]
      simp only [littleEndianValue]
      omega

/-- One step of most-significant-bit-first long division. The pair is
`(quotient, remainder)`. -/
def longDivisionStep
    (divisor : ℕ) (state : ℕ × ℕ)
    (bit : Bool) : ℕ × ℕ :=
  let candidate := 2 * state.2 + bit.toNat
  if divisor ≠ 0 ∧ divisor ≤ candidate then
    (2 * state.1 + 1, candidate - divisor)
  else
    (2 * state.1, candidate)

/-- The full bit fold, with quotient and remainder initialized to zero. -/
def longDivisionBits
    (divisor : ℕ) (bits : List Bool) : ℕ × ℕ :=
  bits.foldl
    (fun state bit => longDivisionStep divisor state bit)
    (0, 0)

private theorem longDivisionStep_positive
    (divisor quotient remainder : ℕ)
    (bit : Bool)
    (hdivisor : 0 < divisor)
    (hremainder : remainder < divisor) :
    let result :=
      longDivisionStep divisor (quotient, remainder) bit
    result.1 * divisor + result.2 =
        2 * (quotient * divisor + remainder) +
          bit.toNat ∧
      result.2 < divisor := by
  let candidate := 2 * remainder + bit.toNat
  have hbit : bit.toNat ≤ 1 := by
    cases bit <;> decide
  have hcandidate : candidate < 2 * divisor := by
    dsimp [candidate]
    omega
  by_cases hsubtract : divisor ≤ candidate
  · have hsub :
        divisor + (candidate - divisor) =
          candidate := by omega
    have hcond :
        divisor ≠ 0 ∧
          divisor ≤ 2 * remainder + bit.toNat :=
      ⟨ne_of_gt hdivisor, by simpa [candidate] using hsubtract⟩
    have hstep :
        longDivisionStep divisor (quotient, remainder) bit =
          (2 * quotient + 1, candidate - divisor) := by
      simp [longDivisionStep, hcond, candidate]
    change
      (longDivisionStep divisor (quotient, remainder) bit).1 *
            divisor +
          (longDivisionStep divisor (quotient, remainder) bit).2 =
            2 * (quotient * divisor + remainder) +
              bit.toNat ∧
        (longDivisionStep divisor (quotient, remainder) bit).2 <
          divisor
    rw [hstep]
    simp only []
    constructor
    · calc
        (2 * quotient + 1) * divisor +
            (candidate - divisor) =
            2 * (quotient * divisor) +
              (divisor + (candidate - divisor)) := by ring
        _ = 2 * (quotient * divisor) + candidate := by
          rw [hsub]
        _ = 2 * (quotient * divisor + remainder) +
              bit.toNat := by
          dsimp [candidate]
          ring
    · omega
  · have hsmall : candidate < divisor := by omega
    have hcond :
        ¬(divisor ≠ 0 ∧
          divisor ≤ 2 * remainder + bit.toNat) := by
      intro h
      exact hsubtract (by simpa [candidate] using h.2)
    have hstep :
        longDivisionStep divisor (quotient, remainder) bit =
          (2 * quotient, candidate) := by
      simp [longDivisionStep, hcond, candidate]
    change
      (longDivisionStep divisor (quotient, remainder) bit).1 *
            divisor +
          (longDivisionStep divisor (quotient, remainder) bit).2 =
            2 * (quotient * divisor + remainder) +
              bit.toNat ∧
        (longDivisionStep divisor (quotient, remainder) bit).2 <
          divisor
    rw [hstep]
    simp only []
    constructor
    · dsimp [candidate]
      ring
    · exact hsmall

private theorem longDivisionStep_zero
    (remainder : ℕ) (bit : Bool) :
    longDivisionStep 0 (0, remainder) bit =
      (0, 2 * remainder + bit.toNat) := by
  simp [longDivisionStep]

private theorem longDivisionFold_positive
    (divisor : ℕ) (bits : List Bool)
    (quotient remainder value : ℕ)
    (hdivisor : 0 < divisor)
    (hremainder : remainder < divisor)
    (hvalue : quotient * divisor + remainder = value) :
    let result :=
      bits.foldl
        (fun state bit =>
          longDivisionStep divisor state bit)
        (quotient, remainder)
    result.1 * divisor + result.2 =
        bits.foldl
          (fun value bit => 2 * value + bit.toNat)
          value ∧
      result.2 < divisor := by
  induction bits generalizing quotient remainder value with
  | nil =>
      simpa using And.intro hvalue hremainder
  | cons bit bits ih =>
      let next :=
        longDivisionStep divisor (quotient, remainder) bit
      have hnext :=
        longDivisionStep_positive divisor quotient remainder
          bit hdivisor hremainder
      have hnextValue :
          next.1 * divisor + next.2 =
            2 * value + bit.toNat := by
        simpa [next, hvalue] using hnext.1
      have hnextRemainder : next.2 < divisor := by
        simpa [next] using hnext.2
      simpa [next] using
        ih next.1 next.2
          (2 * value + bit.toNat)
          hnextRemainder hnextValue

private theorem longDivisionFold_zero
    (bits : List Bool) (remainder : ℕ) :
    bits.foldl
        (fun state bit =>
          longDivisionStep 0 state bit)
        (0, remainder) =
      (0,
        bits.foldl
          (fun value bit => 2 * value + bit.toNat)
          remainder) := by
  induction bits generalizing remainder with
  | nil => rfl
  | cons bit bits ih =>
      simpa [longDivisionStep_zero] using
        ih (2 * remainder + bit.toNat)

/-- Long division on a bit word agrees with total natural quotient and
remainder, including the zero-divisor convention. -/
theorem longDivisionBits_correct
    (divisor : ℕ) (bits : List Bool) :
    longDivisionBits divisor bits =
      (msbValue bits / divisor,
        msbValue bits % divisor) := by
  by_cases hzero : divisor = 0
  · subst divisor
    simpa [longDivisionBits, msbValue] using
      longDivisionFold_zero bits 0
  · have hd : 0 < divisor := Nat.pos_of_ne_zero hzero
    have h :=
      longDivisionFold_positive divisor bits 0 0 0
        hd (by omega) (by omega)
    change
      (longDivisionBits divisor bits).1 * divisor +
          (longDivisionBits divisor bits).2 =
        msbValue bits ∧
      (longDivisionBits divisor bits).2 < divisor at h
    have hquotient :
        (longDivisionBits divisor bits).1 =
          msbValue bits / divisor := by
      have hlow :
          (longDivisionBits divisor bits).1 * divisor ≤
            msbValue bits := by omega
      have hhigh :
          msbValue bits <
            ((longDivisionBits divisor bits).1 + 1) *
              divisor := by
        calc
          msbValue bits =
              (longDivisionBits divisor bits).1 *
                divisor +
                  (longDivisionBits divisor bits).2 := h.1.symm
          _ < (longDivisionBits divisor bits).1 *
                divisor + divisor :=
            Nat.add_lt_add_left h.2 _
          _ = ((longDivisionBits divisor bits).1 + 1) *
                divisor := by ring
      exact (Nat.div_eq_of_lt_le hlow hhigh).symm
    have hremainder :
        (longDivisionBits divisor bits).2 =
          msbValue bits % divisor := by
      rw [← h.1, mul_comm,
        Nat.mul_add_mod,
        Nat.mod_eq_of_lt h.2]
    exact Prod.ext hquotient hremainder

/-- The canonical little-endian natural word is reversed before division. -/
theorem longDivisionBits_nat
    (dividend divisor : ℕ) :
    longDivisionBits divisor
        (natBitEncoding.encode dividend).reverse =
      (dividend / divisor, dividend % divisor) := by
  rw [longDivisionBits_correct,
    msbValue_reverse_eq_littleEndian,
    littleEndianValue_encodeNat]

end Undec.Core.Holant.Complexity.Structured
