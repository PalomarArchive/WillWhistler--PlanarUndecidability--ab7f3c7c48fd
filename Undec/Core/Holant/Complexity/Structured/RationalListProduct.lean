module

public import Undec.Core.Holant.Complexity.Structured.RationalListSum

/-!
# Polynomial-time exact rational list product

Products of an input-length list of reduced rational numbers have
polynomial bit length. The proof bounds every prefix accumulator, which
is the condition required by the generic framed-list TM2 fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open Undec.Core.Holant.Statement

/-- Multiplication adds at most the binary heights of its operands. -/
theorem rationalMul_heightSize_le
    (left right : ℚ) :
    Nat.size (ratHeight (left * right)) ≤
      Nat.size (ratHeight left) +
        Nat.size (ratHeight right) := by
  have hheight := Nat.size_le_size (ratHeight_mul_le left right)
  have hmul := natBitEncoding_size_mul_le
    (ratHeight left) (ratHeight right)
  simp only [natBitEncoding_size_eq_natSize] at hmul
  exact hheight.trans hmul

/-- The accumulator height of every rational product is bounded by the
height of its initial state plus the encoded consumed entries. -/
theorem rationalProductFold_heightSize_le
    (initial : ℚ) (entries : List ℚ) :
    Nat.size
        (ratHeight
          (entries.foldl (fun state entry =>
            state * entry) initial)) ≤
      Nat.size (ratHeight initial) +
        listEncodingTokenCount ratBitEncoding entries := by
  induction entries generalizing initial with
  | nil =>
      simp [listEncodingTokenCount]
  | cons entry entries ih =>
      have hstep := rationalMul_heightSize_le initial entry
      have hentry := heightSize_le_rationalSize entry
      have htail := ih (initial * entry)
      simp only [List.foldl_cons,
        listEncodingTokenCount] at ⊢
      omega

/-- Every prefix product fits in a linear polynomial of the whole
framed input size, even when the initial accumulator is arbitrary. -/
theorem rationalProductStep_prefixBound :
    IntermediateStateSizeBound
      ratBitEncoding ratBitEncoding
      (fun input : ℚ × ℚ => input.1 * input.2)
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
    rationalProductFold_heightSize_le initial consumed
  have hinitial := heightSize_le_rationalSize initial
  have hresult :=
    rationalSize_le_heightSize
      (stateAfter
        (fun input : ℚ × ℚ => input.1 * input.2)
        initial consumed)
  simp only [stateAfter] at hresult
  simp only [stateAfter] at ⊢
  simp only [monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  omega

/-- The standard TM2 framed-list fold for rational multiplication. -/
noncomputable def rationalProductFoldProgram :
    Program (ℚ × List ℚ) ℚ
      (inputEncoding ratBitEncoding ratBitEncoding)
      ratBitEncoding :=
  threadedListFold
    ratBitEncoding ratBitEncoding
    rationalMultiplication 16 1
    rationalProductStep_prefixBound

private theorem rationalFold_eq_mul_prod
    (entries : List ℚ) (initial : ℚ) :
    entries.foldl (fun state entry => state * entry)
        initial =
      initial * entries.prod := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry entries ih =>
      simpa [List.foldl_cons, List.prod_cons,
        mul_assoc] using ih (initial * entry)

/-- Exact product of any framed rational list in polynomial time. -/
noncomputable def rationalListProduct :
    Program (List ℚ) ℚ
      (listBitEncoding ratBitEncoding)
      ratBitEncoding := by
  let entriesEncoding := listBitEncoding ratBitEncoding
  let initial :=
    constant entriesEncoding ratBitEncoding 1
  let input :=
    initial.fanout (Program.identity entriesEncoding)
  exact
    (rationalProductFoldProgram.comp input).transport
      List.prod
      (by
        intro entries
        change entries.foldl
            (fun state entry => state * entry) 1 =
          entries.prod
        simpa using
          rationalFold_eq_mul_prod entries 1)

@[simp] theorem rationalListProduct_run
    (entries : List ℚ) :
    rationalListProduct.run entries = entries.prod :=
  rfl

end Undec.Core.Holant.Complexity.Structured
