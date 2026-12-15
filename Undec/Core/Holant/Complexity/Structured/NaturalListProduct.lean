module

public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Polynomial-time product of an encoded natural list

Binary multiplication adds bit lengths. Consequently every prefix
product has a size bound in the complete framed input, and the
standard threaded-list machine can multiply a variable-length list.
This is the denominator product needed by a source-paid multinomial
compiler; generating its factorial inputs is a separate operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

private theorem naturalProductFold_size_le
    (initial : ℕ) (entries : List ℕ) :
    natBitEncoding.size
        (entries.foldl (fun state entry => state * entry) initial) ≤
      natBitEncoding.size initial +
        listEncodingTokenCount natBitEncoding entries := by
  induction entries generalizing initial with
  | nil => simp [listEncodingTokenCount]
  | cons entry entries ih =>
      have hstep := natBitEncoding_size_mul_le initial entry
      have htail := ih (initial * entry)
      simp only [List.foldl_cons, listEncodingTokenCount] at ⊢
      omega

/-- Every prefix product is linearly bounded by the complete encoded
initial state and source list. -/
theorem naturalProductStep_prefixBound :
    IntermediateStateSizeBound
      natBitEncoding natBitEncoding
      (fun input : ℕ × ℕ => input.1 * input.2)
      (monomialMajorant 2 1) := by
  intro initial entries consumed remaining hsplit
  have hsize := naturalProductFold_size_le initial consumed
  have hprefix :
      listEncodingTokenCount natBitEncoding consumed ≤
        listEncodingTokenCount natBitEncoding entries := by
    have happend :=
      listBitEncoding_size_append
        natBitEncoding consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining :
        1 ≤ listEncodingTokenCount
          natBitEncoding remaining := by
      induction remaining with
      | nil => simp [listEncodingTokenCount]
      | cons entry remaining ih =>
          simp only [listEncodingTokenCount]
          omega
    omega
  simp only [stateAfter, monomialMajorant_eval,
    pow_one, inputEncoding, prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  omega

/-- Standard TM2 fold over a supplied initial product and framed
natural factors. -/
noncomputable def naturalProductFoldProgram :
    Program (ℕ × List ℕ) ℕ
      (inputEncoding natBitEncoding natBitEncoding)
      natBitEncoding :=
  threadedListFold natBitEncoding natBitEncoding
    multiplication 2 1 naturalProductStep_prefixBound

private theorem naturalFold_eq_mul_prod
    (entries : List ℕ) (initial : ℕ) :
    entries.foldl (fun state entry => state * entry) initial =
      initial * entries.prod := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry entries ih =>
      simpa [List.foldl_cons, List.prod_cons,
        mul_assoc] using ih (initial * entry)

/-- Exact product of an arbitrary framed list of binary naturals. -/
noncomputable def naturalListProduct :
    Program (List ℕ) ℕ
      (listBitEncoding natBitEncoding)
      natBitEncoding := by
  let entriesEncoding := listBitEncoding natBitEncoding
  let initial :=
    constant entriesEncoding natBitEncoding 1
  let input :=
    initial.fanout (Program.identity entriesEncoding)
  exact (naturalProductFoldProgram.comp input).transport
    List.prod (by
      intro entries
      change entries.foldl
          (fun state entry => state * entry) 1 = entries.prod
      simpa using naturalFold_eq_mul_prod entries 1)

@[simp] theorem naturalListProduct_run
    (entries : List ℕ) :
    naturalListProduct.run entries = entries.prod := rfl

end Undec.Core.Holant.Complexity.Structured
