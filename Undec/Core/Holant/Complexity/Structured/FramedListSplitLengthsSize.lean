module

public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Encoding.Product
public import Mathlib.Data.List.SplitLengths
public import Mathlib.Tactic

/-!
# Size of answer transcripts split into prescribed blocks

`List.splitLengths` is the semantic regrouping used in composed finite-query
recovery. Each block is a prefix of a suffix of the original answer list,
so its framed word fits within the original answer word. This yields a
quadratic bound for the entire nested block transcript, even when the
requested lengths exceed the number of available answers.

The standard TM2 that computes this split is a separate construction.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Every answer block produced by `splitLengths` fits inside the complete
original answer word. -/
theorem splitLengths_block_size_le
    {α : Type} (encoding : BitEncoding α)
    (lengths : List ℕ) (answers : List α) :
    ∀ block ∈ lengths.splitLengths answers,
      (listBitEncoding encoding).size block ≤
        (listBitEncoding encoding).size answers := by
  induction lengths generalizing answers with
  | nil =>
      simp
  | cons count lengths ih =>
      intro block hblock
      simp only [List.splitLengths_cons, List.mem_cons] at hblock
      rcases hblock with rfl | htail
      · exact listBitEncoding_size_take_le encoding answers count
      · exact (ih (answers.drop count) block htail).trans
          (listBitEncoding_size_drop_le encoding answers count)

/-- An explicit bound for the whole nested framed transcript. It depends
on the number of requested blocks and on the original answer word, not on
the numeric magnitudes of the requested lengths. -/
theorem splitLengths_nested_size_le
    {α : Type} (encoding : BitEncoding α)
    (lengths : List ℕ) (answers : List α) :
    (listBitEncoding (listBitEncoding encoding)).size
        (lengths.splitLengths answers) ≤
      2 * (lengths.length *
          ((listBitEncoding encoding).size answers + 1) + 1) := by
  have h := listBitEncoding_size_le
    (listBitEncoding encoding)
    (lengths.splitLengths answers)
    ((listBitEncoding encoding).size answers)
    (splitLengths_block_size_le encoding lengths answers)
  simpa only [List.length_splitLengths] using h

/-- Semantic answer splitting has a quadratic representation-size bound
under the standard product input and nested-list output encodings. -/
theorem splitLengths_polynomialOutputSize
    {α : Type} (encoding : BitEncoding α) :
    PolynomialOutputSize
      (prodBitEncoding
        (listBitEncoding natBitEncoding)
        (listBitEncoding encoding))
      (listBitEncoding (listBitEncoding encoding))
      (fun pair : List ℕ × List α =>
        pair.1.splitLengths pair.2) := by
  refine ⟨4, 2, ?_⟩
  intro pair
  let size :=
    (prodBitEncoding
      (listBitEncoding natBitEncoding)
      (listBitEncoding encoding)).size pair
  have hlength : pair.1.length ≤ size := by
    have h := length_le_listBitEncodingSize
      natBitEncoding pair.1
    simp only [size, prodBitEncoding_size]
    omega
  have hanswers :
      (listBitEncoding encoding).size pair.2 ≤ size := by
    simp only [size, prodBitEncoding_size]
    omega
  have hmul :
      pair.1.length *
          ((listBitEncoding encoding).size pair.2 + 1) ≤
        size * (size + 1) :=
    Nat.mul_le_mul hlength
      (Nat.add_le_add_right hanswers 1)
  calc
    (listBitEncoding (listBitEncoding encoding)).size
        (pair.1.splitLengths pair.2) ≤
      2 * (pair.1.length *
          ((listBitEncoding encoding).size pair.2 + 1) + 1) :=
      splitLengths_nested_size_le encoding pair.1 pair.2
    _ ≤ 2 * (size * (size + 1) + 1) := by
      exact Nat.mul_le_mul_left 2
        (Nat.add_le_add_right hmul 1)
    _ ≤ 4 * (size + 1) ^ 2 := by nlinarith

end Undec.Core.Holant.Complexity.Structured
