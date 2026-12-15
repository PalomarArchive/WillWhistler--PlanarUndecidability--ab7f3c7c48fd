module

public import Undec.Core.Holant.Complexity.Structured.FramedList
public import Undec.Core.Holant.Complexity.Structured.NaturalDivisionSemantics
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Undec.Core.Holant.Complexity.TM2.NatShift
public import Mathlib.Tactic

/-!
# Standard-machine binary natural division

This module lifts the MSB-first long-division recurrence to a framed-list
fold. The divisor is retained in the threaded state. A separate proof bounds
the quotient and remainder bit lengths after every consumed prefix, so the
host fold yields a polynomial-time standard TM2.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "quotientRemainderEncoding" =>
  prodBitEncoding natBitEncoding natBitEncoding

local notation "divisionStateEncoding" =>
  prodBitEncoding natBitEncoding quotientRemainderEncoding

local notation "divisionStepInputEncoding" =>
  prodBitEncoding divisionStateEncoding boolBitEncoding

/-- Retain the divisor while updating the quotient/remainder pair. -/
def threadedDivisionStep
    (input : (ℕ × (ℕ × ℕ)) × Bool) :
    ℕ × (ℕ × ℕ) :=
  (input.1.1,
    longDivisionStep input.1.1 input.1.2 input.2)

theorem threadedDivisionStep_fold
    (divisor : ℕ) (initial : ℕ × ℕ)
    (bits : List Bool) :
    stateAfter threadedDivisionStep
        (divisor, initial) bits =
      (divisor,
        bits.foldl
          (fun state bit =>
            longDivisionStep divisor state bit)
          initial) := by
  induction bits generalizing initial with
  | nil => rfl
  | cons bit bits ih =>
      simpa [stateAfter, threadedDivisionStep] using
        ih (longDivisionStep divisor initial bit)

theorem threadedDivisionStep_correct
    (dividend divisor : ℕ) :
    (foldWords threadedDivisionStep
      ((divisor, (0, 0)),
        (natBitEncoding.encode dividend).reverse)).2 =
      (dividend / divisor, dividend % divisor) := by
  rw [foldWords_eq_stateAfter,
    threadedDivisionStep_fold]
  exact longDivisionBits_nat dividend divisor

/-- One long-division step adds at most one bit to either changing state
component, regardless of the divisor. -/
theorem longDivisionStep_size_le
    (divisor quotient remainder : ℕ)
    (bit : Bool) :
    let next :=
      longDivisionStep divisor (quotient, remainder) bit
    natBitEncoding.size next.1 ≤
        natBitEncoding.size quotient + 1 ∧
      natBitEncoding.size next.2 ≤
        natBitEncoding.size remainder + 1 := by
  let candidate := 2 * remainder + bit.toNat
  have hcandidate :
      natBitEncoding.size candidate ≤
        natBitEncoding.size remainder + 1 := by
    have hle : candidate ≤ 2 * remainder + 1 := by
      dsimp [candidate]
      cases bit <;> simp
    exact
      (natBitEncoding_size_mono hle).trans_eq
        (TM2Natural.twoMulAddOne_size remainder)
  by_cases hcond :
      divisor ≠ 0 ∧ divisor ≤ candidate
  · have hstep :
        longDivisionStep divisor
          (quotient, remainder) bit =
          (2 * quotient + 1,
            candidate - divisor) := by
      simp [longDivisionStep, hcond, candidate]
    rw [hstep]
    constructor
    · simpa using
        (TM2Natural.twoMulAddOne_size quotient).le
    · exact
        (natBitEncoding_size_mono
          (Nat.sub_le candidate divisor)).trans
          hcandidate
  · have hstep :
        longDivisionStep divisor
          (quotient, remainder) bit =
          (2 * quotient, candidate) := by
      simp [longDivisionStep, hcond, candidate]
    rw [hstep]
    constructor
    · exact TM2NatShift.double_size_le quotient
    · exact hcandidate

/-- After any bit prefix, both mutable components grow by at most its
length in binary bits. This bound holds for every initial state. -/
theorem longDivisionFold_size_le
    (divisor quotient remainder : ℕ)
    (bits : List Bool) :
    let result :=
      bits.foldl
        (fun state bit =>
          longDivisionStep divisor state bit)
        (quotient, remainder)
    natBitEncoding.size result.1 ≤
        natBitEncoding.size quotient + bits.length ∧
      natBitEncoding.size result.2 ≤
        natBitEncoding.size remainder + bits.length := by
  induction bits generalizing quotient remainder with
  | nil =>
      simp
  | cons bit bits ih =>
      let next :=
        longDivisionStep divisor (quotient, remainder) bit
      have hstep :=
        longDivisionStep_size_le divisor quotient
          remainder bit
      have htail := ih next.1 next.2
      have hquotient :
          natBitEncoding.size next.1 ≤
            natBitEncoding.size quotient + 1 := by
        simpa only [next] using hstep.1
      have hremainder :
          natBitEncoding.size next.2 ≤
            natBitEncoding.size remainder + 1 := by
        simpa only [next] using hstep.2
      simpa only [List.foldl_cons,
        List.length_cons] using
        And.intro
          (htail.1.trans (by omega))
          (htail.2.trans (by omega))

/-- Every arithmetic branch of the long-division update is assembled from
proved natural and finite-domain standard machines. -/
noncomputable def threadedDivisionStepProgram :
    Program ((ℕ × (ℕ × ℕ)) × Bool)
      (ℕ × (ℕ × ℕ))
      divisionStepInputEncoding
      divisionStateEncoding := by
  let state :=
    projectFirst divisionStateEncoding boolBitEncoding
  let divisor :=
    (projectFirst natBitEncoding
      quotientRemainderEncoding).comp state
  let quotientRemainder :=
    (projectSecond natBitEncoding
      quotientRemainderEncoding).comp state
  let quotient :=
    (projectFirst natBitEncoding natBitEncoding).comp
      quotientRemainder
  let remainder :=
    (projectSecond natBitEncoding natBitEncoding).comp
      quotientRemainder
  let bit :=
    projectSecond divisionStateEncoding boolBitEncoding
  let bitNat :=
    (ofFiniteDomain boolBitEncoding natBitEncoding
      Bool.toNat).comp bit
  let doubledRemainder :=
    TM2NatShift.doubleProgram.comp remainder
  let candidate :=
    add.comp (doubledRemainder.fanout bitNat)
  let zero :=
    constant divisionStepInputEncoding natBitEncoding 0
  let divisorPositive :=
    lessThan.comp (zero.fanout divisor)
  let candidateBelow :=
    lessThan.comp (candidate.fanout divisor)
  let gate :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding
      (fun conditions : Bool × Bool =>
        conditions.1 && !conditions.2)
  let subtractDivisor :=
    gate.comp (divisorPositive.fanout candidateBelow)
  let doubledQuotient :=
    TM2NatShift.doubleProgram.comp quotient
  let nextQuotient :=
    successor.comp doubledQuotient
  let quotientResult :=
    (selectByBool natBitEncoding).comp
      (subtractDivisor.fanout
        (nextQuotient.fanout doubledQuotient))
  let reducedCandidate :=
    subtract.comp (candidate.fanout divisor)
  let remainderResult :=
    (selectByBool natBitEncoding).comp
      (subtractDivisor.fanout
        (reducedCandidate.fanout candidate))
  exact
    (divisor.fanout
      (quotientResult.fanout remainderResult)).transport
        threadedDivisionStep
        (by
          rintro ⟨⟨d, ⟨q, r⟩⟩, nextBit⟩
          have hcandidate :
              candidate.run ((d, (q, r)), nextBit) =
                2 * r + nextBit.toNat := by
            simp [candidate, doubledRemainder,
              remainder, quotientRemainder,
              state, bitNat, bit,
              TM2NatShift.doubleProgram]
          by_cases hd : d = 0
          · subst d
            simp [threadedDivisionStep,
              longDivisionStep, state, divisor,
              quotientRemainder, quotient,
              remainder, bit, bitNat,
              doubledRemainder, candidate,
              zero, divisorPositive,
              candidateBelow, gate,
              subtractDivisor, doubledQuotient,
              nextQuotient, quotientResult,
              reducedCandidate, remainderResult,
              TM2NatShift.doubleProgram]
          · by_cases hbelow :
                2 * r + nextBit.toNat < d
            · simp [threadedDivisionStep,
                longDivisionStep, hd, hbelow,
                state, divisor,
                quotientRemainder, quotient,
                remainder, bit, bitNat,
                doubledRemainder, candidate,
                zero, divisorPositive,
                candidateBelow, gate,
                subtractDivisor, doubledQuotient,
                nextQuotient, quotientResult,
                reducedCandidate, remainderResult,
                TM2NatShift.doubleProgram]
            · have hle :
                  d ≤ 2 * r + nextBit.toNat := by omega
              simp [threadedDivisionStep,
                longDivisionStep, hd, hbelow, hle,
                state, divisor,
                quotientRemainder, quotient,
                remainder, bit, bitNat,
                doubledRemainder, candidate,
                zero, divisorPositive,
                candidateBelow, gate,
                subtractDivisor, doubledQuotient,
                nextQuotient, quotientResult,
                reducedCandidate, remainderResult,
                TM2NatShift.doubleProgram])

@[simp] theorem threadedDivisionStepProgram_run
    (input : (ℕ × (ℕ × ℕ)) × Bool) :
    threadedDivisionStepProgram.run input =
      threadedDivisionStep input :=
  rfl

/-- The threaded fold's public input controls every prefix quotient,
remainder and retained divisor. -/
theorem threadedDivisionStep_prefixBound :
    IntermediateStateSizeBound
      divisionStateEncoding boolBitEncoding
      threadedDivisionStep
      (monomialMajorant 16 1) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨divisor, ⟨quotient, remainder⟩⟩
  have hprefix : consumed.length ≤ entries.length := by
    rw [hsplit]
    simp
  have hentries :=
    entriesLength_le_inputSize
      divisionStateEncoding boolBitEncoding
      (divisor, (quotient, remainder)) entries
  have hmutable :=
    longDivisionFold_size_le
      divisor quotient remainder consumed
  rw [threadedDivisionStep_fold]
  simp only [monomialMajorant_eval, pow_one]
  simp only [prodBitEncoding_size] at hentries ⊢
  omega

/-- Prepare the retained divisor, zero quotient and remainder, and the
dividend's bits in most-significant-first order. -/
noncomputable def naturalDivisionInputProgram :
    Program (ℕ × ℕ)
      ((ℕ × (ℕ × ℕ)) × List Bool)
      (prodBitEncoding natBitEncoding natBitEncoding)
      (inputEncoding divisionStateEncoding
        boolBitEncoding) := by
  let dividend :=
    projectFirst natBitEncoding natBitEncoding
  let divisor :=
    projectSecond natBitEncoding natBitEncoding
  let zeroPair :=
    constant
      (prodBitEncoding natBitEncoding natBitEncoding)
      quotientRemainderEncoding (0, 0)
  let initial := divisor.fanout zeroPair
  let bits :=
    (reverseFramedList boolBitEncoding).comp
      (naturalBitsProgram.comp dividend)
  exact
    (initial.fanout bits).transport
      (fun input =>
        ((input.2, (0, 0)),
          (natBitEncoding.encode input.1).reverse))
      (by rintro ⟨dividend, divisor⟩; rfl)

@[simp] theorem naturalDivisionInputProgram_run
    (input : ℕ × ℕ) :
    naturalDivisionInputProgram.run input =
      ((input.2, (0, 0)),
        (natBitEncoding.encode input.1).reverse) :=
  rfl

/-- The complete framed-bit fold implementing long division. -/
noncomputable def naturalDivisionFoldProgram :
    Program
      ((ℕ × (ℕ × ℕ)) × List Bool)
      (ℕ × (ℕ × ℕ))
      (inputEncoding divisionStateEncoding
        boolBitEncoding)
      divisionStateEncoding :=
  threadedListFold
    divisionStateEncoding boolBitEncoding
    threadedDivisionStepProgram 16 1
    threadedDivisionStep_prefixBound

@[simp] theorem naturalDivisionFoldProgram_run
    (input : (ℕ × (ℕ × ℕ)) × List Bool) :
    naturalDivisionFoldProgram.run input =
      foldWords threadedDivisionStep input :=
  rfl

/-- Binary natural quotient and remainder are jointly computed by a
polynomial-time standard TM2, with Lean's divisor-zero convention. -/
noncomputable def naturalDivMod :
    Program (ℕ × ℕ) (ℕ × ℕ)
      (prodBitEncoding natBitEncoding natBitEncoding)
      quotientRemainderEncoding :=
  ((projectSecond natBitEncoding
      quotientRemainderEncoding).comp
    (naturalDivisionFoldProgram.comp
      naturalDivisionInputProgram)).transport
        (fun input =>
          (input.1 / input.2,
            input.1 % input.2))
        (by
          rintro ⟨dividend, divisor⟩
          simpa using
            threadedDivisionStep_correct
              dividend divisor)

@[simp] theorem naturalDivMod_run
    (dividend divisor : ℕ) :
    naturalDivMod.run (dividend, divisor) =
      (dividend / divisor, dividend % divisor) :=
  rfl

end Undec.Core.Holant.Complexity.Structured
