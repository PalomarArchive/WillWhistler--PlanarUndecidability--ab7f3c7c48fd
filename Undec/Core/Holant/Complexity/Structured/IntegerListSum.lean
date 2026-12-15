module

public import Undec.Core.Holant.Complexity.Structured.RationalListSum
public import Undec.Core.Holant.Complexity.Structured.IntegerAddition
public import Mathlib.Tactic

/-!
# Source-paid signed-integer list summation

The canonical binary integer addition machine folds over physical
framed entries. Every prefix accumulator has bit size linear in the
consumed input frames, giving a standard-TM2 polynomial-time list
sum. This is the final accumulation primitive for finite signed
coefficient formulas such as diagonal rank-digit recovery.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

/-- One binary integer addition costs at most two new bits beyond the
two operand words. -/
theorem intBitEncoding_size_add_le
    (left right : ℤ) :
    intBitEncoding.size (left + right) ≤
      intBitEncoding.size left +
        intBitEncoding.size right + 2 := by
  have habs := Int.natAbs_add_le left right
  have hsize := Nat.size_le_size habs
  have hadd := natBitEncoding_size_add_le
    left.natAbs right.natAbs
  have hresult := integerSize_le_natAbsSize_add_one (left + right)
  have hleft := natAbsSize_le_integerSize left
  have hright := natAbsSize_le_integerSize right
  simp only [natBitEncoding_size_eq_natSize] at hadd
  omega

/-- A prefix integer sum fits in its initial word and the consumed
framed entry tokens. -/
theorem integerFold_size_le
    (initial : ℤ) (entries : List ℤ) :
    intBitEncoding.size
        (entries.foldl (fun state entry => state + entry) initial) ≤
      intBitEncoding.size initial +
        2 * listEncodingTokenCount intBitEncoding entries := by
  induction entries generalizing initial with
  | nil => simp [listEncodingTokenCount]
  | cons entry entries ih =>
      have hstep := intBitEncoding_size_add_le initial entry
      have htail := ih (initial + entry)
      simp only [List.foldl_cons, listEncodingTokenCount] at ⊢
      omega

/-- Every prefix state of the physical fold has a linear source-size
bound, including a supplied nonzero initial accumulator. -/
theorem integerSumStep_prefixBound :
    IntermediateStateSizeBound
      intBitEncoding intBitEncoding
      (fun input : ℤ × ℤ => input.1 + input.2)
      (monomialMajorant 2 1) := by
  intro initial entries consumed remaining hsplit
  have hprefix :
      listEncodingTokenCount intBitEncoding consumed ≤
        listEncodingTokenCount intBitEncoding entries := by
    have happend :=
      listBitEncoding_size_append
        intBitEncoding consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining :
        1 ≤ listEncodingTokenCount
          intBitEncoding remaining := by
      induction remaining with
      | nil => simp [listEncodingTokenCount]
      | cons entry remaining ih =>
          simp only [listEncodingTokenCount]
          omega
    omega
  have hsize := integerFold_size_le initial consumed
  simp only [stateAfter,
    monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  omega

/-- Standard-TM2 fold of canonical binary integer addition over an
actual framed list. -/
noncomputable def integerSumFoldProgram :
    Program (ℤ × List ℤ) ℤ
      (inputEncoding intBitEncoding intBitEncoding)
      intBitEncoding :=
  threadedListFold intBitEncoding intBitEncoding
    integerAddition 2 1 integerSumStep_prefixBound

private theorem integerFold_eq_add_sum
    (entries : List ℤ) (initial : ℤ) :
    entries.foldl (fun state entry => state + entry) initial =
      initial + entries.sum := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry entries ih =>
      simpa [List.foldl_cons, List.sum_cons,
        add_assoc] using ih (initial + entry)

/-- Exact signed sum of any framed integer list in polynomial time. -/
noncomputable def integerListSum :
    Program (List ℤ) ℤ
      (listBitEncoding intBitEncoding)
      intBitEncoding := by
  let E := listBitEncoding intBitEncoding
  let initial := constant E intBitEncoding 0
  let prepared := initial.fanout (Program.identity E)
  exact (integerSumFoldProgram.comp prepared).transport
    List.sum (fun entries => by
      change entries.foldl
        (fun state entry => state + entry) 0 = entries.sum
      simpa using integerFold_eq_add_sum entries 0)

@[simp] theorem integerListSum_run (entries : List ℤ) :
    integerListSum.run entries = entries.sum := rfl

end Undec.Core.Holant.Complexity.Structured
