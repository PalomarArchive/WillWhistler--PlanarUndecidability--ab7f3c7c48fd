module

public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Diagram.RawBoundaryReverse
public import Undec.Core.Holant.Diagram.RawSize
public import Mathlib.Tactic.Linarith

/-!
# Encoded-size growth of raw boundary reversal

This module proves a direct cubic representation bound for total raw
boundary reversal on arbitrary, possibly malformed, table records.  The
operation preserves every table length.  An in-range reflected boundary
attachment is bounded by the stored boundary count; an out-of-range
attachment is retained verbatim.

This is a representation-size theorem only.  Dependent correctness, parser
preservation, proof-level effectivity, denotation, source preservation,
oriented substitution, and bit-machine running time have separate audit
roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

private theorem natBitEncoding_size_two_mul_le
    (value : ℕ) :
    natBitEncoding.size (2 * value) ≤
      2 * natBitEncoding.size value + 1 := by
  simpa [two_mul] using
    natBitEncoding_size_add_le value value

/-- Every reflected attachment payload has binary length bounded by an
affine expression in the complete old raw-shape length. -/
theorem reverseBoundaryAttachment_bitSize_le
    (code : RawShapeCode)
    {entry : ℕ}
    (hentry : entry ∈ code.attach) :
    natBitEncoding.size
        (reverseBoundaryAttachment
          code.boundaryCount entry) ≤
      2 * bitEncoding.size code + 3 := by
  unfold reverseBoundaryAttachment
  split
  · rename_i hboundary
    let reflected :=
      reverseBoundaryIndex
        code.boundaryCount (entry / 2)
    have hreflected :
        natBitEncoding.size reflected ≤
          bitEncoding.size code := by
      by_cases hindex :
          entry / 2 < code.boundaryCount
      · have hvalue :
            reflected ≤ code.boundaryCount := by
          exact Nat.le_of_lt
            (reverseBoundaryIndex_lt hindex)
        exact
          (natBitEncoding_size_mono hvalue).trans
            (boundaryCount_bitSize_le code)
      · have heq :
            reflected = entry / 2 := by
          simp [reflected, reverseBoundaryIndex,
            hindex]
        rw [heq]
        exact
          (natBitEncoding_size_mono
            (Nat.div_le_self entry 2)).trans
            (tableEntry_bitSize_le code
              (by simp [serialise]) hentry)
    have htwice :=
      natBitEncoding_size_two_mul_le reflected
    have hplus :=
      natBitEncoding_size_add_le
        (2 * reflected) 1
    have hone :
        natBitEncoding.size 1 = 1 := by
      rfl
    dsimp only [reflected] at hreflected htwice hplus ⊢
    omega
  · exact
      (tableEntry_bitSize_le code
        (by simp [serialise]) hentry).trans
        (by omega)

/-- Every natural payload in the reversed raw serialisation has one uniform
binary-length bound. -/
theorem reverseBoundary_tableEntry_bitSize_le
    (code : RawShapeCode)
    {row : List ℕ}
    (hrow :
      row ∈ code.reverseBoundary.serialise)
    {entry : ℕ}
    (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤
      2 * bitEncoding.size code + 3 := by
  simp only [serialise, List.mem_append,
    List.mem_cons, List.not_mem_nil,
    or_false] at hrow
  rcases hrow with hfixed | hport
  · rcases hfixed with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact (flagCount_bitSize_le code).trans
        (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact (vertexCount_bitSize_le code).trans
        (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact (boundaryCount_bitSize_le code).trans
        (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact (circles_bitSize_le code).trans
        (by omega)
    · simp only [reverseBoundary,
        List.mem_map] at hentry
      rcases hentry with
        ⟨oldEntry, holdEntry, rfl⟩
      exact
        reverseBoundaryAttachment_bitSize_le
          code holdEntry
    · change entry ∈ code.pairing at hentry
      exact
        (tableEntry_bitSize_le code
          (by simp [serialise]) hentry).trans
          (by omega)
    · change entry ∈ code.arity at hentry
      exact
        (tableEntry_bitSize_le code
          (by simp [serialise]) hentry).trans
          (by omega)
    · change
        entry ∈ code.boundaryFlag.reverse at hentry
      have hold :
          entry ∈ code.boundaryFlag := by
        simpa using hentry
      exact
        (tableEntry_bitSize_le code
          (by simp [serialise]) hold).trans
          (by omega)
  · change row ∈ code.portFlag at hport
    exact
      (tableEntry_bitSize_le code
        (by simp [serialise, hport])
        hentry).trans
        (by omega)

/-- Direct aggregate cubic representation bound for total raw boundary
reversal. -/
theorem reverseBoundary_bitSize_le
    (code : RawShapeCode) :
    let inputSize := bitEncoding.size code
    bitEncoding.size code.reverseBoundary ≤
      2 *
        (inputSize *
          (2 *
              (inputSize *
                  (2 * inputSize + 4) +
                1) +
            1) +
        1) := by
  dsimp only
  let inputSize := bitEncoding.size code
  let output := code.reverseBoundary
  let rowBound :=
    2 *
      (inputSize * (2 * inputSize + 4) + 1)
  have hrowLength :
      ∀ row ∈ output.serialise,
        row.length ≤ inputSize := by
    intro row hrow
    exact
      (rowLength_le_itemCount output hrow).trans
        (by
          dsimp [output, inputSize]
          rw [reverseBoundary_itemCount]
          exact itemCount_le_bitSize code)
  have hrowSize :
      ∀ row ∈ output.serialise,
        (listBitEncoding natBitEncoding).size
            row ≤ rowBound := by
    intro row hrow
    have hlist :=
      listBitEncoding_size_le natBitEncoding
        row (2 * inputSize + 3)
        (by
          intro entry hentry
          exact
            reverseBoundary_tableEntry_bitSize_le
              code hrow hentry)
    calc
      (listBitEncoding natBitEncoding).size row ≤
          2 *
            (row.length *
                (2 * inputSize + 3 + 1) +
              1) :=
        hlist
      _ ≤ rowBound := by
        dsimp [rowBound]
        exact
          Nat.mul_le_mul_left 2
            (Nat.add_le_add_right
              (by
                simpa [Nat.add_assoc] using
                  Nat.mul_le_mul_right
                    (2 * inputSize + 4)
                    (hrowLength row hrow))
              1)
  have hrowCount :
      output.serialise.length ≤
        inputSize := by
    dsimp [output, inputSize]
    rw [reverseBoundary_serialise_length]
    exact serialise_length_le_bitSize code
  change
    (listBitEncoding
      (listBitEncoding natBitEncoding)).size
        output.serialise ≤ _
  have houter :=
    listBitEncoding_size_le
      (listBitEncoding natBitEncoding)
      output.serialise rowBound hrowSize
  calc
    (listBitEncoding
      (listBitEncoding natBitEncoding)).size
        output.serialise ≤
      2 *
        (output.serialise.length *
            (rowBound + 1) +
          1) :=
      houter
    _ ≤
      2 *
        (inputSize *
          (2 *
              (inputSize *
                  (2 * inputSize + 4) +
                1) +
            1) +
        1) := by
      dsimp [rowBound]
      exact
        Nat.mul_le_mul_left 2
          (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ hrowCount)
            1)

/-- Total raw boundary reversal has polynomial output size under the
canonical raw-shape encoding. -/
theorem reverseBoundary_polynomialOutputSize :
    Complexity.PolynomialOutputSize
      bitEncoding bitEncoding reverseBoundary := by
  refine ⟨16, 3, ?_⟩
  intro code
  let inputSize := bitEncoding.size code
  have hexplicit :=
    reverseBoundary_bitSize_le code
  have hcubic :
      2 *
          (inputSize *
            (2 *
                (inputSize *
                    (2 * inputSize + 4) +
                  1) +
              1) +
          1) ≤
        16 * (inputSize + 1) ^ 3 := by
    nlinarith
  exact hexplicit.trans hcubic

end Undec.Core.Holant.Diagram.RawShapeCode
