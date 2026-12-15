module

public import Undec.Core.Holant.Complexity.TM2.WordStructural
public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.EncodingTransport
public import Mathlib.Data.Nat.Bits

/-!
# Constant-time binary shifts on natural-number codes

Mathlib's natural-number code is little-endian. Multiplication by two adds a
leading false bit for a positive input and leaves the empty code of zero
empty. The corresponding TM2 uses one peek and at most one push. Prepending
true gives the odd shift, and deleting the first bit gives division by two.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NatShift

open Turing
open Undec.Core.Holant.Complexity.TM2Run

theorem encodeNat_double (n : ℕ) :
    Computability.encodeNat (2 * n) =
      if n = 0 then [] else false :: Computability.encodeNat n := by
  have hbit : (Num.ofNat' (2 * n)) = (Num.ofNat' n).bit0 := by
    simpa only [Nat.bit_false, Bool.cond_false, two_mul] using
      (Num.ofNat'_bit false n)
  change Computability.encodeNum (Num.ofNat' (2 * n)) = _
  rw [hbit]
  change Computability.encodeNum ((Num.ofNat' n).bit0) =
    if n = 0 then [] else false :: Computability.encodeNum (Num.ofNat' n)
  cases h : Num.ofNat' n with
  | zero =>
      have hnumber : ((Num.ofNat' n : Num) : ℕ) = n :=
        Num.to_of_nat n
      rw [h] at hnumber
      have hn : n = 0 := by simpa using hnumber.symm
      subst n
      rfl
  | pos positive =>
      have hn : n ≠ 0 := by
        intro hzero
        subst n
        simp at h
      simp [hn, Num.bit0, Computability.encodeNum,
        Computability.encodePosNum]

theorem encodeNat_double_add_one (n : ℕ) :
    Computability.encodeNat (2 * n + 1) =
      true :: Computability.encodeNat n := by
  have hbit : Num.ofNat' (2 * n + 1) =
      (Num.ofNat' n).bit1 := by
    simpa only [Nat.bit_true, Bool.cond_true, two_mul] using
      (Num.ofNat'_bit true n)
  change Computability.encodeNum (Num.ofNat' (2 * n + 1)) = _
  rw [hbit]
  change Computability.encodeNum ((Num.ofNat' n).bit1) =
    true :: Computability.encodeNum (Num.ofNat' n)
  cases h : Num.ofNat' n with
  | zero =>
      simp [Num.bit1, Computability.encodeNum,
        Computability.encodePosNum]
  | pos positive =>
      simp [Num.bit1, Computability.encodeNum,
        Computability.encodePosNum]

theorem encodeNat_eq_bits (n : ℕ) :
    Computability.encodeNat n = n.bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit bit n hguard ih =>
      cases bit with
      | false =>
          have hne : n ≠ 0 := by
            intro hz
            have h := hguard hz
            cases h
          simp [encodeNat_double, hne, ih]
      | true =>
          simp [encodeNat_double_add_one, ih]

theorem encodeNat_div2 (n : ℕ) :
    Computability.encodeNat n.div2 =
      (Computability.encodeNat n).tail := by
  rw [encodeNat_eq_bits, encodeNat_eq_bits,
    Nat.div2_bits_eq_tail]

/-- A one-stack TM2 that peeks at the canonical code and prepends zero only
when the input word is nonempty. -/
abbrev doubleMachine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .peek () (fun _ value => value)
      (.branch Option.isSome
        (.push () (fun _ => false)
          (.load (fun _ => none) .halt))
        (.load (fun _ => none) .halt))

theorem double_step (bits : List Bool) :
    doubleMachine.step (Turing.initList doubleMachine bits) =
      some (Turing.haltList doubleMachine
        (if bits = [] then [] else false :: bits)) := by
  cases bits with
  | nil => rfl
  | cons bit bits => rfl

def double_evalsInTime (bits : List Bool) :
    StateTransition.EvalsToInTime doubleMachine.step
      (Turing.initList doubleMachine bits)
      (some (Turing.haltList doubleMachine
        (if bits = [] then [] else false :: bits))) 1 :=
  evalsToInTime_one doubleMachine.step (double_step bits)

theorem encodeNat_eq_nil_iff (n : ℕ) :
    Computability.encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    have hdecoded := congrArg Computability.decodeNat h
    rw [Computability.decode_encodeNat] at hdecoded
    simpa [Computability.decodeNat, Computability.decodeNum] using hdecoded
  · intro h
    subst n
    rfl

def double_evalsInTime_nat (n : ℕ) :
    StateTransition.EvalsToInTime doubleMachine.step
      (Turing.initList doubleMachine (Computability.encodeNat n))
      (some (Turing.haltList doubleMachine
        (Computability.encodeNat (2 * n)))) 1 := by
  simpa only [encodeNat_double, encodeNat_eq_nil_iff] using
    double_evalsInTime (Computability.encodeNat n)

/-- Exact one-step polynomial-time machine certificate for doubling a
natural number in its canonical binary representation. -/
noncomputable def doublePolytimeWitness :
    Turing.TM2ComputableInPolyTime
      natBitEncoding.encode natBitEncoding.encode
      (fun n : ℕ => 2 * n) where
  tm := doubleMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun n := by
    unfold Turing.TM2OutputsInTime
    simpa [natBitEncoding_encode] using
      double_evalsInTime_nat n

theorem double_polytime :
    PolytimeComputable natBitEncoding natBitEncoding
      (fun n : ℕ => 2 * n) :=
  ⟨doublePolytimeWitness⟩

theorem double_size_le (n : ℕ) :
    natBitEncoding.size (2 * n) ≤
      natBitEncoding.size n + 1 := by
  rw [natBitEncoding_size, natBitEncoding_size,
    encodeNat_double]
  by_cases h : n = 0
  · subst n
    simp
  · simp [h]

theorem double_polynomialOutputSize :
    PolynomialOutputSize natBitEncoding natBitEncoding
      (fun n : ℕ => 2 * n) := by
  refine ⟨1, 1, ?_⟩
  intro n
  simpa using double_size_le n

/-- The doubling primitive registered for later structured constructors. -/
noncomputable def doubleProgram :
    Structured.Program ℕ ℕ natBitEncoding natBitEncoding where
  run := fun n => 2 * n
  outputSize := double_polynomialOutputSize
  polytime := double_polytime

/-- The companion odd shift uses the existing one-step bit-prepend machine. -/
noncomputable def doubleAddOnePolytimeWitness :
    Turing.TM2ComputableInPolyTime
      natBitEncoding.encode natBitEncoding.encode
      (fun n : ℕ => 2 * n + 1) where
  tm := TM2WordStructural.prependMachine true
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun n := by
    unfold Turing.TM2OutputsInTime
    simpa [natBitEncoding_encode, encodeNat_double_add_one] using
      TM2WordStructural.prepend_evalsInTime true
        (Computability.encodeNat n)

theorem doubleAddOne_polytime :
    PolytimeComputable natBitEncoding natBitEncoding
      (fun n : ℕ => 2 * n + 1) :=
  ⟨doubleAddOnePolytimeWitness⟩

theorem doubleAddOne_size (n : ℕ) :
    natBitEncoding.size (2 * n + 1) =
      natBitEncoding.size n + 1 := by
  simp [natBitEncoding_size, encodeNat_double_add_one]

theorem doubleAddOne_polynomialOutputSize :
    PolynomialOutputSize natBitEncoding natBitEncoding
      (fun n : ℕ => 2 * n + 1) := by
  refine ⟨1, 1, ?_⟩
  intro n
  simpa only [pow_one, one_mul] using
    (doubleAddOne_size n).le

noncomputable def doubleAddOneProgram :
    Structured.Program ℕ ℕ natBitEncoding natBitEncoding where
  run := fun n => 2 * n + 1
  outputSize := doubleAddOne_polynomialOutputSize
  polytime := doubleAddOne_polytime

/-- Dropping the least significant bit is the standard half operation on
natural numbers. The existing one-step word-tail machine implements it. -/
theorem div2_polytime :
    PolytimeComputable natBitEncoding natBitEncoding Nat.div2 := by
  apply PolytimeComputable.transport_encoding
    (rawInputEncoding := bitstringEncoding)
    (rawOutputEncoding := bitstringEncoding)
    (rawFunction := List.tail)
    (inputMap := Computability.encodeNat)
    (function := Nat.div2)
  · intro n
    rfl
  · intro n
    exact (encodeNat_div2 n).symm
  · exact TM2WordStructural.tail_polytime

theorem div2_size_le (n : ℕ) :
    natBitEncoding.size n.div2 ≤
      natBitEncoding.size n := by
  simp only [natBitEncoding_size, encodeNat_div2]
  cases h : Computability.encodeNat n with
  | nil => simp
  | cons bit bits => simp

theorem div2_polynomialOutputSize :
    PolynomialOutputSize natBitEncoding natBitEncoding Nat.div2 := by
  refine ⟨1, 1, ?_⟩
  intro n
  have h := div2_size_le n
  simpa only [pow_one, one_mul] using
    h.trans (Nat.le_add_right _ _)

noncomputable def div2Program :
    Structured.Program ℕ ℕ natBitEncoding natBitEncoding where
  run := Nat.div2
  outputSize := div2_polynomialOutputSize
  polytime := div2_polytime

end Undec.Core.Holant.Complexity.TM2NatShift
