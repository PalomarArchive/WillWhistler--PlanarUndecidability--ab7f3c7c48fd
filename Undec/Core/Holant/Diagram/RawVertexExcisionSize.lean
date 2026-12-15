module

public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Diagram.RawSize
public import Undec.Core.Holant.Diagram.RawVertexExcision
public import Undec.Core.Holant.Encoding.Product
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith

/-!
# Encoded-size growth of raw vertex excision

This module proves a representation-size bound for the exact total raw
vertex-excision function.  The proof applies to malformed raw tables and
out-of-range vertex requests:

- the selected port row is bounded by the old represented port payload;
- deleting one arity entry and one port row cannot increase those tables;
- attachment compression cannot enlarge surviving old payloads;
- an attachment redirected to the boundary gains at most two bits;
- the boundary count gains at most one bit.

The final theorem packages a uniform cubic bound under the exact external
encoding of `ExciseVertexInput`.  This is deliberately an output-size
theorem, not a bit-machine running-time theorem.  Proof-level effectivity,
parser preservation, and semantic denotation remain in separate modules and
audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Encoding.IndexRemoval

/-- Exact external bit encoding used for a raw diagram and the requested
vertex index. -/
def exciseVertexInputBitEncoding :
    BitEncoding ExciseVertexInput :=
  prodBitEncoding bitEncoding natBitEncoding

/-- The defaulting selected port row contains no more entries than the
complete old port-table payload. -/
theorem vertexPortRow_length_le_portPayload
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.vertexPortRow removedVertex).length ≤
      (code.portFlag.map List.length).sum := by
  unfold vertexPortRow
  by_cases hremoved :
      removedVertex < code.portFlag.length
  · rw [List.getD_eq_getElem
      (l := code.portFlag) (d := []) hremoved]
    exact
      List.le_sum_of_mem
        (List.mem_map.mpr
          ⟨code.portFlag[removedVertex],
            List.getElem_mem hremoved, rfl⟩)
  · rw [List.getD_eq_default code.portFlag []
      (Nat.le_of_not_gt hremoved)]
    simp

/-- The selected row length is bounded by the complete raw structural item
count, without a table-validity hypothesis. -/
theorem vertexPortRow_length_le_itemCount
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.vertexPortRow removedVertex).length ≤
      code.itemCount := by
  have hports :=
    vertexPortRow_length_le_portPayload
      code removedVertex
  unfold itemCount
  omega

/-- The selected row length is bounded by the complete old bit encoding. -/
theorem vertexPortRow_length_le_bitSize
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.vertexPortRow removedVertex).length ≤
      bitEncoding.size code :=
  (vertexPortRow_length_le_itemCount
      code removedVertex).trans
    (itemCount_le_bitSize code)

/-- Deleting one raw port row cannot increase the total number of port
payload entries. -/
theorem exciseVertex_portPayload_le
    (code : RawShapeCode) (removedVertex : ℕ) :
    (((eraseOne code.portFlag removedVertex).map
        List.length).sum) ≤
      (code.portFlag.map List.length).sum := by
  have hsub :
      ((eraseOne code.portFlag removedVertex).map
          List.length).Sublist
        (code.portFlag.map List.length) := by
    rw [← eraseOne_map]
    exact
      List.eraseIdx_sublist
        (code.portFlag.map List.length)
        removedVertex
  exact hsub.sum_le_sum (by intro; omega)

/-- Total raw vertex excision has at most twice the old structural item
count.  The factor two covers the deliberately total malformed-input case:
the defaulting selected row and erased-row behaviour are bounded
independently. -/
theorem exciseVertex_itemCount_le_twice
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.exciseVertex removedVertex).itemCount ≤
      2 * code.itemCount := by
  have harity :=
    length_eraseOne_le code.arity removedVertex
  have hports :=
    exciseVertex_portPayload_le
      code removedVertex
  have hselected :=
    vertexPortRow_length_le_portPayload
      code removedVertex
  unfold itemCount
  simp only [exciseVertex, List.length_mapIdx,
    List.length_append]
  omega

/-- Total raw vertex excision cannot increase the number of outer
serialisation rows. -/
theorem exciseVertex_serialise_length_le
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.exciseVertex removedVertex).serialise.length ≤
      code.serialise.length := by
  simp only [serialise_length, exciseVertex]
  exact
    Nat.add_le_add_left
      (length_eraseOne_le code.portFlag removedVertex) 8

/-- An entry in the defaulting selected port row was represented in the old
raw diagram. -/
theorem vertexPortRow_entry_bitSize_le
    (code : RawShapeCode) (removedVertex : ℕ)
    {entry : ℕ}
    (hentry :
      entry ∈ code.vertexPortRow removedVertex) :
    natBitEncoding.size entry ≤
      bitEncoding.size code := by
  unfold vertexPortRow at hentry
  by_cases hremoved :
      removedVertex < code.portFlag.length
  · rw [List.getD_eq_getElem
      (l := code.portFlag) (d := []) hremoved] at hentry
    exact
      tableEntry_bitSize_le code
        (by
          simp [serialise,
            List.getElem_mem hremoved])
        hentry
  · rw [List.getD_eq_default code.portFlag []
      (Nat.le_of_not_gt hremoved)] at hentry
    simp at hentry

private theorem natBitEncoding_size_add_le
    {left right bound : ℕ}
    (hleft :
      natBitEncoding.size left ≤ bound)
    (hright : right ≤ bound) :
    natBitEncoding.size (left + right) ≤
      bound + 1 := by
  simp only [natBitEncoding_size_eq_natSize] at hleft ⊢
  apply Nat.size_le.mpr
  have hleftPower :
      left < 2 ^ bound :=
    Nat.size_le.mp hleft
  have hrightPower :
      right < 2 ^ bound :=
    hright.trans_lt bound.lt_two_pow_self
  calc
    left + right < 2 ^ bound + 2 ^ bound :=
      Nat.add_lt_add hleftPower hrightPower
    _ = 2 ^ (bound + 1) := by
      rw [pow_succ]
      omega

private theorem natBitEncoding_size_twice_add_one_le
    {left right bound : ℕ}
    (hleft :
      natBitEncoding.size left ≤ bound)
    (hright : right ≤ bound) :
    natBitEncoding.size
        (2 * (left + right) + 1) ≤
      bound + 2 := by
  simp only [natBitEncoding_size_eq_natSize] at hleft ⊢
  apply Nat.size_le.mpr
  have hleftPower :
      left < 2 ^ bound :=
    Nat.size_le.mp hleft
  have hrightPower :
      right < 2 ^ bound :=
    hright.trans_lt bound.lt_two_pow_self
  have hsum :
      left + right < 2 ^ (bound + 1) := by
    calc
      left + right < 2 ^ bound + 2 ^ bound :=
        Nat.add_lt_add hleftPower hrightPower
      _ = 2 ^ (bound + 1) := by
        rw [pow_succ]
        omega
  calc
    2 * (left + right) + 1 <
        2 * 2 ^ (bound + 1) := by
      omega
    _ = 2 ^ (bound + 2) := by
      rw [show bound + 2 = (bound + 1) + 1 by omega,
        pow_succ]
      omega

/-- Transforming one old attachment during total raw excision gains at most
two bits.  The bound covers malformed attachment tags and flags absent from
the selected port row. -/
theorem exciseAttachment_bitSize_le
    (code : RawShapeCode) (removedVertex flag : ℕ)
    {entry : ℕ} (hentry : entry ∈ code.attach) :
    natBitEncoding.size
        (code.exciseAttachment
          removedVertex flag entry) ≤
      bitEncoding.size code + 2 := by
  have hold :
      natBitEncoding.size entry ≤
        bitEncoding.size code :=
    tableEntry_bitSize_le code
      (by simp [serialise]) hentry
  by_cases heven : entry % 2 = 0
  · rw [exciseAttachment, ite_eq_left heven]
    by_cases hremoved :
        entry / 2 = removedVertex
    · rw [ite_eq_left hremoved]
      exact
        natBitEncoding_size_twice_add_one_le
          (boundaryCount_bitSize_le code)
          ((List.idxOf_le_length :
              (code.vertexPortRow removedVertex).idxOf flag ≤
                (code.vertexPortRow removedVertex).length).trans
            (vertexPortRow_length_le_bitSize
              code removedVertex))
    · rw [ite_eq_right hremoved]
      have hvalue :
          2 * compressOne removedVertex (entry / 2) ≤
            entry := by
        have hcompressed :=
          compressOne_le removedVertex (entry / 2)
        have hdivision :=
          Nat.mod_add_div entry 2
        omega
      exact
        (natBitEncoding_size_mono hvalue).trans
          (hold.trans (Nat.le_add_right _ 2))
  · rw [exciseAttachment, ite_eq_right heven]
    exact hold.trans (Nat.le_add_right _ 2)

/-- Every attachment payload emitted by total raw vertex excision is at
most two bits longer than the old complete raw-diagram encoding. -/
theorem exciseVertex_attach_entry_bitSize_le
    (code : RawShapeCode) (removedVertex : ℕ)
    {entry : ℕ}
    (hentry :
      entry ∈
        (code.exciseVertex removedVertex).attach) :
    natBitEncoding.size entry ≤
      bitEncoding.size code + 2 := by
  obtain ⟨position, hposition, hget⟩ :=
    List.getElem_of_mem hentry
  have holdPosition :
      position < code.attach.length := by
    simpa only [exciseVertex, List.length_mapIdx] using
      hposition
  simp only [exciseVertex, List.getElem_mapIdx] at hget
  rw [← hget]
  exact
    exciseAttachment_bitSize_le
      code removedVertex position
      (List.getElem_mem holdPosition)

/-- Every unchanged pairing payload in an excised raw table remains bounded
by the complete old encoding. -/
theorem exciseVertex_pairing_entry_bitSize_le
    (code : RawShapeCode) (removedVertex : ℕ)
    {entry : ℕ}
    (hentry :
      entry ∈
        (code.exciseVertex removedVertex).pairing) :
    natBitEncoding.size entry ≤
      bitEncoding.size code := by
  change entry ∈ code.pairing at hentry
  exact
    tableEntry_bitSize_le code
      (by simp [serialise]) hentry

/-- Every surviving arity payload in an excised raw table remains bounded by
the complete old encoding. -/
theorem exciseVertex_arity_entry_bitSize_le
    (code : RawShapeCode) (removedVertex : ℕ)
    {entry : ℕ}
    (hentry :
      entry ∈
        (code.exciseVertex removedVertex).arity) :
    natBitEncoding.size entry ≤
      bitEncoding.size code := by
  change
    entry ∈ eraseOne code.arity removedVertex at hentry
  have hold : entry ∈ code.arity := by
    exact List.eraseIdx_subset hentry
  exact
    tableEntry_bitSize_le code
      (by simp [serialise]) hold

/-- Every payload in a surviving port row remains bounded by the complete
old encoding. -/
theorem exciseVertex_portFlag_entry_bitSize_le
    (code : RawShapeCode) (removedVertex : ℕ)
    {row : List ℕ}
    (hrow :
      row ∈
        (code.exciseVertex removedVertex).portFlag)
    {entry : ℕ} (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤
      bitEncoding.size code := by
  change
    row ∈ eraseOne code.portFlag removedVertex at hrow
  have holdRow : row ∈ code.portFlag := by
    exact List.eraseIdx_subset hrow
  exact
    tableEntry_bitSize_le code
      (by simp [serialise, holdRow]) hentry

/-- Every boundary-flag payload emitted by total raw vertex excision was
already represented either in the old boundary table or in the selected
old port row. -/
theorem exciseVertex_boundaryFlag_entry_bitSize_le
    (code : RawShapeCode) (removedVertex : ℕ)
    {entry : ℕ}
    (hentry :
      entry ∈
        (code.exciseVertex removedVertex).boundaryFlag) :
    natBitEncoding.size entry ≤
      bitEncoding.size code := by
  change
    entry ∈
      code.boundaryFlag ++
        code.vertexPortRow removedVertex at hentry
  rw [List.mem_append] at hentry
  rcases hentry with hold | hselected
  · exact
      tableEntry_bitSize_le code
        (by simp [serialise]) hold
  · exact
      vertexPortRow_entry_bitSize_le
        code removedVertex hselected

/-- Every natural-number payload in every emitted serialisation row has
binary length at most two plus the old complete encoded length. -/
theorem exciseVertex_tableEntry_bitSize_le
    (code : RawShapeCode) (removedVertex : ℕ)
    {row : List ℕ}
    (hrow :
      row ∈
        (code.exciseVertex removedVertex).serialise)
    {entry : ℕ} (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤
      bitEncoding.size code + 2 := by
  simp only [serialise, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrow
  rcases hrow with hfixed | hport
  · rcases hfixed with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (flagCount_bitSize_le code).trans
          (Nat.le_add_right _ 2)
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (natBitEncoding_size_mono
          (Nat.sub_le _ _)).trans
          ((vertexCount_bitSize_le code).trans
            (Nat.le_add_right _ 2))
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (natBitEncoding_size_add_le
          (boundaryCount_bitSize_le code)
          (vertexPortRow_length_le_bitSize
            code removedVertex)).trans
          (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (circles_bitSize_le code).trans
          (Nat.le_add_right _ 2)
    · exact
        exciseVertex_attach_entry_bitSize_le
          code removedVertex hentry
    · exact
        (exciseVertex_pairing_entry_bitSize_le
          code removedVertex hentry).trans
            (Nat.le_add_right _ 2)
    · exact
        (exciseVertex_arity_entry_bitSize_le
          code removedVertex hentry).trans
            (Nat.le_add_right _ 2)
    · exact
        (exciseVertex_boundaryFlag_entry_bitSize_le
          code removedVertex hentry).trans
            (Nat.le_add_right _ 2)
  · exact
      (exciseVertex_portFlag_entry_bitSize_le
        code removedVertex hport hentry).trans
          (Nat.le_add_right _ 2)

/-- Explicit cubic representation bound for total raw vertex excision.  The
displayed expression records the two nested self-delimiting list layers. -/
theorem exciseVertex_bitSize_le
    (code : RawShapeCode) (removedVertex : ℕ) :
    let inputSize := bitEncoding.size code
    bitEncoding.size
        (code.exciseVertex removedVertex) ≤
      2 *
        (inputSize *
          (2 *
              (2 * inputSize * (inputSize + 3) + 1) +
            1) +
        1) := by
  dsimp only
  let inputSize := bitEncoding.size code
  let output := code.exciseVertex removedVertex
  let rowBound :=
    2 * (2 * inputSize * (inputSize + 3) + 1)
  have hrowLength :
      ∀ row ∈ output.serialise,
        row.length ≤ 2 * inputSize := by
    intro row hrow
    exact
      (rowLength_le_itemCount output hrow).trans
        ((exciseVertex_itemCount_le_twice
          code removedVertex).trans
            (Nat.mul_le_mul_left 2
              (itemCount_le_bitSize code)))
  have hrowSize :
      ∀ row ∈ output.serialise,
        (listBitEncoding natBitEncoding).size row ≤
          rowBound := by
    intro row hrow
    have hlist :=
      listBitEncoding_size_le natBitEncoding row
        (inputSize + 2)
        (by
          intro entry hentry
          exact
            exciseVertex_tableEntry_bitSize_le
              code removedVertex hrow hentry)
    calc
      (listBitEncoding natBitEncoding).size row ≤
          2 *
            (row.length * (inputSize + 2 + 1) + 1) :=
        hlist
      _ ≤ rowBound := by
        dsimp [rowBound]
        exact
          Nat.mul_le_mul_left 2
            (Nat.add_le_add_right
              (by
                simpa [Nat.add_assoc, Nat.mul_assoc] using
                  Nat.mul_le_mul_right
                    (inputSize + 3)
                    (hrowLength row hrow))
              1)
  have hrowCount :
      output.serialise.length ≤ inputSize := by
    exact
      (exciseVertex_serialise_length_le
        code removedVertex).trans
          (serialise_length_le_bitSize code)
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
        (output.serialise.length * (rowBound + 1) + 1) :=
      houter
    _ ≤
      2 *
        (inputSize *
          (2 *
              (2 * inputSize * (inputSize + 3) + 1) +
            1) +
        1) := by
      dsimp [rowBound]
      exact
        Nat.mul_le_mul_left 2
          (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ hrowCount) 1)

/-- The diagram component is a subrepresentation of the complete encoded
raw vertex-excision input. -/
theorem shape_bitSize_le_exciseVertexInput
    (input : ExciseVertexInput) :
    bitEncoding.size input.1 ≤
      exciseVertexInputBitEncoding.size input := by
  simp [exciseVertexInputBitEncoding]
  omega

/-- Canonical total raw vertex excision has polynomial output size under
its exact external input and output encodings. -/
theorem exciseVertex_polynomialOutputSize :
    Complexity.PolynomialOutputSize
      exciseVertexInputBitEncoding bitEncoding
      exciseVertexFromInput := by
  refine ⟨8, 3, ?_⟩
  rintro ⟨code, removedVertex⟩
  let inputSize := bitEncoding.size code
  have hexplicit :=
    exciseVertex_bitSize_le code removedVertex
  have hcubic :
      2 *
          (inputSize *
            (2 *
                (2 * inputSize * (inputSize + 3) + 1) +
              1) +
          1) ≤
        8 * (inputSize + 1) ^ 3 := by
    nlinarith
  have hinput :
      inputSize + 1 ≤
        exciseVertexInputBitEncoding.size
          (code, removedVertex) + 1 :=
    Nat.add_le_add_right
      (shape_bitSize_le_exciseVertexInput
        (code, removedVertex)) 1
  calc
    bitEncoding.size
        (exciseVertexFromInput
          (code, removedVertex)) ≤
      2 *
        (inputSize *
          (2 *
              (2 * inputSize * (inputSize + 3) + 1) +
            1) +
        1) :=
      hexplicit
    _ ≤ 8 * (inputSize + 1) ^ 3 :=
      hcubic
    _ ≤
      8 *
        (exciseVertexInputBitEncoding.size
          (code, removedVertex) + 1) ^ 3 :=
      Nat.mul_le_mul_left 8
        (Nat.pow_le_pow_left hinput 3)

end Undec.Core.Holant.Diagram.RawShapeCode
