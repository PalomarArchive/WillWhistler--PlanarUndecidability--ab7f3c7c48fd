module

public import Undec.Core.Holant.Complexity.Structured.RationalNormalization
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Undec.Core.Holant.Statement.RationalHeight
public import Mathlib.Tactic

/-!
# Polynomial-time exact rational list sum

The fold uses canonical rational addition. Its intermediate-size bound is
proved in binary bits from rational height; a bound on one addition alone
would not control an arbitrary number of fold steps.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open Undec.Core.Holant.Statement

theorem integerSize_le_natAbsSize_add_one
    (value : ℤ) :
    intBitEncoding.size value ≤
      Nat.size value.natAbs + 1 := by
  cases value with
  | ofNat magnitude =>
      have hencode :
          (Computability.encodeNat magnitude).length =
            Nat.size magnitude :=
        natBitEncoding_size_eq_natSize magnitude
      change (Computability.encodeNat magnitude).length + 1 ≤
        Nat.size magnitude + 1
      omega
  | negSucc magnitude =>
      have hencode :
          (Computability.encodeNat magnitude).length =
            Nat.size magnitude :=
        natBitEncoding_size_eq_natSize magnitude
      have hsize :
          Nat.size magnitude ≤
            Nat.size (magnitude + 1) := by
        simpa [Nat.succ_eq_add_one] using
          Nat.size_le_size (Nat.le_succ magnitude)
      simp only [Int.natAbs_negSucc,
        intBitEncoding_size_negSucc,
        hencode, Nat.succ_eq_add_one]
      omega

theorem natAbsSize_le_integerSize
    (value : ℤ) :
    Nat.size value.natAbs ≤
      intBitEncoding.size value := by
  cases value with
  | ofNat magnitude =>
      have hencode :
          (Computability.encodeNat magnitude).length =
            Nat.size magnitude :=
        natBitEncoding_size_eq_natSize magnitude
      change Nat.size magnitude ≤
        (Computability.encodeNat magnitude).length + 1
      omega
  | negSucc magnitude =>
      have hencode :
          (Computability.encodeNat magnitude).length =
            Nat.size magnitude :=
        natBitEncoding_size_eq_natSize magnitude
      have hsize :=
        natBitEncoding_size_succ_le magnitude
      simp only [Int.natAbs_negSucc,
        intBitEncoding_size_negSucc,
        hencode, Nat.succ_eq_add_one]
      simpa only [natBitEncoding_size_eq_natSize]
        using hsize

/-- Canonical rational word size is linearly bounded by binary height. -/
theorem rationalSize_le_heightSize
    (value : ℚ) :
    ratBitEncoding.size value ≤
      3 * Nat.size (ratHeight value) + 3 := by
  have hnum :=
    (Nat.size_le_size
      (num_natAbs_le_ratHeight value))
  have hden :=
    (Nat.size_le_size
      (den_le_ratHeight value))
  have hint :=
    integerSize_le_natAbsSize_add_one value.num
  simp only [ratBitEncoding_size,
    natBitEncoding_size_eq_natSize]
  omega

/-- Binary height is bounded by the canonical rational word size. -/
theorem heightSize_le_rationalSize
    (value : ℚ) :
    Nat.size (ratHeight value) ≤
      ratBitEncoding.size value := by
  have hnum :=
    natAbsSize_le_integerSize value.num
  have hden :
      Nat.size value.den ≤
        ratBitEncoding.size value := by
    simp only [ratBitEncoding_size,
      natBitEncoding_size_eq_natSize]
    omega
  rcases le_total value.num.natAbs value.den with h | h
  · rw [ratHeight, max_eq_right h]
    exact hden
  · rw [ratHeight, max_eq_left h]
    simp only [ratBitEncoding_size,
      natBitEncoding_size_eq_natSize]
    omega

/-- One rational addition increases height's binary length by at most
the other operand's height length plus two bits. -/
theorem rationalAdd_heightSize_le
    (left right : ℚ) :
    Nat.size (ratHeight (left + right)) ≤
      Nat.size (ratHeight left) +
        Nat.size (ratHeight right) + 2 := by
  have hheight :=
    Nat.size_le_size (ratHeight_add_le left right)
  have hfirst :=
    natBitEncoding_size_mul_le 2
      (ratHeight left)
  have hsecond :=
    natBitEncoding_size_mul_le
      (2 * ratHeight left)
      (ratHeight right)
  simp only [natBitEncoding_size_eq_natSize] at hfirst hsecond
  have htwo : Nat.size 2 = 2 := by decide
  rw [htwo] at hfirst
  omega

/-- Every prefix sum has binary height linear in the consumed framed
input size and the initial accumulator size. -/
theorem rationalFold_heightSize_le
    (initial : ℚ) (entries : List ℚ) :
    Nat.size
        (ratHeight
          (entries.foldl (fun state entry =>
            state + entry) initial)) ≤
      Nat.size (ratHeight initial) +
        3 * listEncodingTokenCount
          ratBitEncoding entries := by
  induction entries generalizing initial with
  | nil =>
      simp [listEncodingTokenCount]
  | cons entry entries ih =>
      have hstep :=
        rationalAdd_heightSize_le initial entry
      have hentry :=
        heightSize_le_rationalSize entry
      have htail := ih (initial + entry)
      simp only [List.foldl_cons,
        listEncodingTokenCount] at ⊢
      omega

/-- All prefix accumulators of the rational sum fit in a linear
polynomial of the complete framed input length. -/
theorem rationalSumStep_prefixBound :
    IntermediateStateSizeBound
      ratBitEncoding ratBitEncoding
      (fun input : ℚ × ℚ => input.1 + input.2)
      (monomialMajorant 16 1) := by
  intro initial entries consumed remaining hsplit
  have hprefix :
      listEncodingTokenCount ratBitEncoding consumed ≤
        listEncodingTokenCount ratBitEncoding entries := by
    have happend :=
      listBitEncoding_size_append
        ratBitEncoding consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining :
        1 ≤ listEncodingTokenCount
          ratBitEncoding remaining := by
      induction remaining with
      | nil => simp [listEncodingTokenCount]
      | cons entry remaining ih =>
          simp only [listEncodingTokenCount]
          omega
    omega
  have hheight :=
    rationalFold_heightSize_le initial consumed
  have hinitial :=
    heightSize_le_rationalSize initial
  have hresult :=
    rationalSize_le_heightSize
      (stateAfter
        (fun input : ℚ × ℚ => input.1 + input.2)
        initial consumed)
  simp only [stateAfter] at hresult
  simp only [stateAfter] at ⊢
  simp only [monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  omega

/-- The standard framed-list fold for exact rational summation. -/
noncomputable def rationalSumFoldProgram :
    Program (ℚ × List ℚ) ℚ
      (inputEncoding ratBitEncoding ratBitEncoding)
      ratBitEncoding :=
  threadedListFold
    ratBitEncoding ratBitEncoding
    rationalAddition 16 1
    rationalSumStep_prefixBound

private theorem rationalFold_eq_add_sum
    (entries : List ℚ) (initial : ℚ) :
    entries.foldl (fun state entry => state + entry)
        initial =
      initial + entries.sum := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry entries ih =>
      simpa [List.foldl_cons, List.sum_cons,
        add_assoc] using ih (initial + entry)

/-- Exact sum of any framed rational list in polynomial time. -/
noncomputable def rationalListSum :
    Program (List ℚ) ℚ
      (listBitEncoding ratBitEncoding)
      ratBitEncoding := by
  let entriesEncoding := listBitEncoding ratBitEncoding
  let initial :=
    constant entriesEncoding ratBitEncoding 0
  let input :=
    initial.fanout (Program.identity entriesEncoding)
  exact
    (rationalSumFoldProgram.comp input).transport
      List.sum
      (by
        intro entries
        change entries.foldl
            (fun state entry => state + entry) 0 =
          entries.sum
        simpa using
          rationalFold_eq_add_sum entries 0)

@[simp] theorem rationalListSum_run
    (entries : List ℚ) :
    rationalListSum.run entries = entries.sum :=
  rfl

end Undec.Core.Holant.Complexity.Structured
