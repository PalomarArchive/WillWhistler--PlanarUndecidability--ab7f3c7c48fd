module

public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Undec.Core.Holant.Complexity.TM2.BitListFramer
public import Undec.Core.Holant.Encoding.Natural
public import Mathlib.Tactic

/-!
# Natural multiplication from a framed bit fold

The multiplier is scanned least-significant bit first. A threaded state
contains the accumulated sum and the current power of two times the other
factor. Every client operation is assembled from proved standard machines;
the fold receives a separate prefix-state size bound.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

/-- Encode the accumulator and the current multiple. -/
protected abbrev multiplicationStateEncoding :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- Encode a multiplication step state and its next bit. -/
protected abbrev multiplicationStepInputEncoding :=
  prodBitEncoding Structured.multiplicationStateEncoding boolBitEncoding

open Undec.Core.Holant.Complexity.Structured (multiplicationStateEncoding multiplicationStepInputEncoding)

/-- Add the current power when the next multiplier bit is set, then double
that power for the following bit. -/
def multiplicationStep (input : (ℕ × ℕ) × Bool) : ℕ × ℕ :=
  (input.1.1 + if input.2 then input.1.2 else 0,
    2 * input.1.2)

/-- The fold client is a composition of addition, Boolean selection,
constants, duplication and projections, each with a standard TM2 witness. -/
noncomputable def multiplicationStepProgram :
    Program ((ℕ × ℕ) × Bool) (ℕ × ℕ)
      multiplicationStepInputEncoding
      multiplicationStateEncoding := by
  let state :=
    projectFirst multiplicationStateEncoding boolBitEncoding
  let accumulated :=
    (projectFirst natBitEncoding natBitEncoding).comp state
  let power :=
    (projectSecond natBitEncoding natBitEncoding).comp state
  let bit :=
    projectSecond multiplicationStateEncoding boolBitEncoding
  let zero :=
    constant multiplicationStepInputEncoding natBitEncoding 0
  let selected :=
    (selectByBool natBitEncoding).comp
      (bit.fanout (power.fanout zero))
  let newAccumulated :=
    add.comp (accumulated.fanout selected)
  let newPower :=
    add.comp (power.fanout power)
  exact
    (newAccumulated.fanout newPower).transport
      multiplicationStep
      (by
        rintro ⟨⟨acc, pow⟩, nextBit⟩
        cases nextBit <;>
          simp [newAccumulated, newPower, selected,
            accumulated, power, bit, zero, state,
            multiplicationStep, two_mul])

@[simp] theorem multiplicationStepProgram_run
    (input : (ℕ × ℕ) × Bool) :
    multiplicationStepProgram.run input =
      multiplicationStep input :=
  rfl

/-- Reinterpret the canonical natural word as a framed list of its bits. -/
def naturalBitsProgram :
    Program ℕ (List Bool)
      natBitEncoding (listBitEncoding boolBitEncoding) where
  run := natBitEncoding.encode
  outputSize :=
    TM2BitListFramer.natBits_polynomialOutputSize
  polytime :=
    TM2BitListFramer.natBits_polytime

@[simp] theorem naturalBitsProgram_run (value : ℕ) :
    naturalBitsProgram.run value =
      natBitEncoding.encode value :=
  rfl

/-- Prepare `(zero accumulator, first factor)` and the framed bits of the
second factor from the ordinary encoded input pair. -/
noncomputable def multiplicationInputProgram :
    Program (ℕ × ℕ) ((ℕ × ℕ) × List Bool)
      (prodBitEncoding natBitEncoding natBitEncoding)
      (inputEncoding multiplicationStateEncoding
        boolBitEncoding) := by
  let first := projectFirst natBitEncoding natBitEncoding
  let second := projectSecond natBitEncoding natBitEncoding
  let zero :=
    constant
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding 0
  let initial := zero.fanout first
  let bits := naturalBitsProgram.comp second
  exact
    (initial.fanout bits).transport
      (fun input => ((0, input.1), natBitEncoding.encode input.2))
      (by
        rintro ⟨firstFactor, secondFactor⟩
        rfl)

@[simp] theorem multiplicationInputProgram_run
    (input : ℕ × ℕ) :
    multiplicationInputProgram.run input =
      ((0, input.1), natBitEncoding.encode input.2) :=
  rfl

/-- The accumulator contains the value of the consumed little-endian word
times the initial power. The second state component tracks the next power. -/
theorem multiplicationStep_stateAfter
    (acc power : ℕ) (bits : List Bool) :
    stateAfter multiplicationStep (acc, power) bits =
      (acc + power * littleEndianValue bits,
        power * 2 ^ bits.length) := by
  induction bits generalizing acc power with
  | nil =>
      simp [stateAfter, littleEndianValue]
  | cons bit bits ih =>
      change
        stateAfter multiplicationStep
          (acc + if bit then power else 0, 2 * power)
          bits =
        (acc + power * littleEndianValue (bit :: bits),
          power * 2 ^ (bit :: bits).length)
      rw [ih]
      cases bit <;>
        simp [littleEndianValue, pow_succ] <;>
        constructor <;> ring

/-- The fold returns the exact product in its accumulator. -/
theorem multiplicationFold_first
    (first second : ℕ) :
    (foldWords multiplicationStep
      ((0, first), natBitEncoding.encode second)).1 =
      first * second := by
  rw [foldWords_eq_stateAfter,
    multiplicationStep_stateAfter,
    littleEndianValue_encodeNat]
  simp

/-- Any finite Boolean word has value below the first power of two outside
its bit width. -/
theorem littleEndianValue_lt_pow_length
    (bits : List Bool) :
    littleEndianValue bits < 2 ^ bits.length := by
  induction bits with
  | nil =>
      norm_num [littleEndianValue]
  | cons bit bits ih =>
      cases bit <;>
        simp only [littleEndianValue, List.length_cons,
          Bool.toNat_false, Bool.toNat_true,
          Nat.zero_add, pow_succ] <;>
        omega

theorem littleEndianValue_size_le_length
    (bits : List Bool) :
    natBitEncoding.size (littleEndianValue bits) ≤
      bits.length := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr
    (littleEndianValue_lt_pow_length bits)

private theorem powerTwo_size_le (exponent : ℕ) :
    natBitEncoding.size (2 ^ exponent) ≤
      2 * exponent + 1 := by
  rw [natBitEncoding_size_eq_natSize]
  have h := natSize_pow_le 2 exponent
  have htwo : Nat.size 2 = 2 := by decide
  rw [htwo] at h
  omega

/-- The two encoded state components grow at most linearly in the number of
consumed bits and the binary sizes of the initial components. -/
theorem multiplicationStep_state_size_le
    (acc power : ℕ) (bits : List Bool) :
    multiplicationStateEncoding.size
        (stateAfter multiplicationStep
          (acc, power) bits) ≤
      2 * natBitEncoding.size acc +
        3 * natBitEncoding.size power +
        8 * bits.length + 8 := by
  have hvalue := littleEndianValue_size_le_length bits
  have hpower := powerTwo_size_le bits.length
  have haccProduct :=
    natBitEncoding_size_mul_le power
      (littleEndianValue bits)
  have hacc :=
    natBitEncoding_size_add_le acc
      (power * littleEndianValue bits)
  have hnextPower :=
    natBitEncoding_size_mul_le power
      (2 ^ bits.length)
  rw [multiplicationStep_stateAfter,
    prodBitEncoding_size]
  change
    2 * natBitEncoding.size
        (acc + power * littleEndianValue bits) + 1 +
      natBitEncoding.size (power * 2 ^ bits.length) ≤
    2 * natBitEncoding.size acc +
      3 * natBitEncoding.size power +
        8 * bits.length + 8
  omega

/-- The fold host's explicit prefix-state obligation for multiplication. -/
theorem multiplicationStep_prefixBound :
    IntermediateStateSizeBound
      multiplicationStateEncoding boolBitEncoding
      multiplicationStep
      (monomialMajorant 16 1) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨acc, power⟩
  have hprefix : consumed.length ≤ entries.length := by
    rw [hsplit]
    simp
  have hentries :=
    entriesLength_le_inputSize
      multiplicationStateEncoding boolBitEncoding
      (acc, power) entries
  have hstate :=
    multiplicationStep_state_size_le acc power consumed
  simp only [monomialMajorant_eval, pow_one] at ⊢
  simp only [inputEncoding, prodBitEncoding_size,
    multiplicationStateEncoding] at hentries ⊢
  simp only [multiplicationStateEncoding,
    prodBitEncoding_size] at hstate
  omega

/-- The standard framed-list fold running the multiplication client. -/
noncomputable def multiplicationFoldProgram :
    Program ((ℕ × ℕ) × List Bool) (ℕ × ℕ)
      (inputEncoding multiplicationStateEncoding
        boolBitEncoding)
      multiplicationStateEncoding :=
  threadedListFold
    multiplicationStateEncoding boolBitEncoding
    multiplicationStepProgram 16 1
    multiplicationStep_prefixBound

@[simp] theorem multiplicationFoldProgram_run
    (input : (ℕ × ℕ) × List Bool) :
    multiplicationFoldProgram.run input =
      foldWords multiplicationStep input :=
  rfl

/-- Binary natural multiplication has an explicit polynomial-time standard
TM2 implementation assembled from the shared arithmetic and fold machines. -/
noncomputable def multiplication :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding :=
  ((projectFirst natBitEncoding natBitEncoding).comp
    (multiplicationFoldProgram.comp
      multiplicationInputProgram)).transport
        (fun input => input.1 * input.2)
        (by
          rintro ⟨first, second⟩
          simpa using multiplicationFold_first first second)

@[simp] theorem multiplication_run (first second : ℕ) :
    multiplication.run (first, second) =
      first * second :=
  rfl

end Undec.Core.Holant.Complexity.Structured
