module

public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Diagram.RawGlue
public import Undec.Core.Holant.Diagram.RawSize
public import Undec.Core.Holant.Encoding.Product
public import Mathlib.Tactic.Linarith

/-!
# Encoded-size growth of raw pair gluing

This module proves a representation-size bound for the exact total raw
pair-gluing function.  The proof applies even to malformed raw tables and
out-of-range boundary positions:

- deleting or compressing indices never increases structural table size;
- rewiring selects only an old pairing payload (or the zero default);
- the free-circle counter is the only payload that can gain one bit.

The final theorem packages a uniform cubic bound under an explicit encoding
of `GluePairInput`.  This is deliberately an output-size theorem, not a
machine-running-time theorem.  Computability, parser preservation, and
semantic denotation remain in separate modules and audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Encoding.IndexRemoval

/-- Exact external bit encoding used for a raw diagram and its ordered pair
of requested boundary positions. -/
def gluePairInputBitEncoding : BitEncoding GluePairInput :=
  prodBitEncoding bitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)

/-- A defaulting lookup in the old pairing table has no larger encoded
payload than the complete old diagram. -/
theorem partnerIndex_bitSize_le
    (code : RawShapeCode) (flag : ℕ) :
    natBitEncoding.size (code.partnerIndex flag) ≤
      bitEncoding.size code := by
  by_cases hflag : flag < code.pairing.length
  · rw [partnerIndex,
      List.getD_eq_getElem
        (l := code.pairing) (d := 0) hflag]
    exact
      tableEntry_bitSize_le code
        (by simp [serialise])
        (List.getElem_mem hflag)
  · rw [partnerIndex,
      List.getD_eq_default code.pairing 0
        (Nat.le_of_not_gt hflag)]
    change 0 ≤ bitEncoding.size code
    omega

/-- Total raw pair gluing preserves the number of outer serialisation rows.
In particular, malformed extra port rows are retained rather than hidden by
the size proof. -/
theorem gluePair_serialise_length
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    (code.gluePair firstBoundary secondBoundary).serialise.length =
      code.serialise.length := by
  simp [serialise, gluePair]

/-- Total raw pair gluing never increases the number of represented scalar
and table entries.  No validation hypothesis is required. -/
theorem gluePair_itemCount_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    (code.gluePair firstBoundary secondBoundary).itemCount ≤
      code.itemCount := by
  have hattach :
      (eraseTwo code.attach
        (code.boundaryFlagIndex firstBoundary)
        (code.boundaryFlagIndex secondBoundary)).length ≤
          code.attach.length :=
    length_eraseTwo_le code.attach _ _
  have hpairing :
      (eraseTwo
        (code.pairing.map
          (rewirePartner
            (code.boundaryFlagIndex firstBoundary)
            (code.boundaryFlagIndex secondBoundary)
            (code.partnerIndex
              (code.boundaryFlagIndex firstBoundary))
            (code.partnerIndex
              (code.boundaryFlagIndex secondBoundary))))
        (code.boundaryFlagIndex firstBoundary)
        (code.boundaryFlagIndex secondBoundary)).length ≤
          code.pairing.length := by
    simpa using
      length_eraseTwo_le
        (code.pairing.map
          (rewirePartner
            (code.boundaryFlagIndex firstBoundary)
            (code.boundaryFlagIndex secondBoundary)
            (code.partnerIndex
              (code.boundaryFlagIndex firstBoundary))
            (code.partnerIndex
              (code.boundaryFlagIndex secondBoundary))))
        (code.boundaryFlagIndex firstBoundary)
        (code.boundaryFlagIndex secondBoundary)
  have hboundary :
      (eraseTwo code.boundaryFlag
        firstBoundary secondBoundary).length ≤
          code.boundaryFlag.length :=
    length_eraseTwo_le code.boundaryFlag _ _
  have hports :
      ((code.portFlag.map
        (List.map
          (compressTwo
            (code.boundaryFlagIndex firstBoundary)
            (code.boundaryFlagIndex secondBoundary)))).map
        List.length).sum =
      (code.portFlag.map List.length).sum := by
    simp only [List.map_map, Function.comp_def, List.length_map]
  unfold itemCount
  simp only [gluePair, List.length_map]
  omega

/-- Every attachment payload emitted by total raw pair gluing is no longer
than the old complete raw-diagram encoding. -/
theorem gluePair_attach_entry_bitSize_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ)
    {entry : ℕ}
    (hentry :
      entry ∈
        (code.gluePair firstBoundary secondBoundary).attach) :
    natBitEncoding.size entry ≤ bitEncoding.size code := by
  simp only [gluePair, List.mem_map] at hentry
  rcases hentry with ⟨oldEntry, holdErased, rfl⟩
  have hold : oldEntry ∈ code.attach :=
    eraseTwo_subset _ _ _ holdErased
  exact
    (natBitEncoding_size_mono
      (compressBoundaryAttachment_le
        firstBoundary secondBoundary oldEntry)).trans
      (tableEntry_bitSize_le code
        (by simp [serialise]) hold)

private theorem rewirePartner_bitSize_le
    (code : RawShapeCode)
    (firstFlag secondFlag partner : ℕ)
    (hpartner : partner ∈ code.pairing) :
    natBitEncoding.size
        (rewirePartner firstFlag secondFlag
          (code.partnerIndex firstFlag)
          (code.partnerIndex secondFlag) partner) ≤
      bitEncoding.size code := by
  unfold rewirePartner
  split
  · exact partnerIndex_bitSize_le code secondFlag
  · split
    · exact partnerIndex_bitSize_le code firstFlag
    · exact
        tableEntry_bitSize_le code
          (by simp [serialise]) hpartner

/-- Every pairing payload emitted by total raw pair gluing is no longer than
the old complete raw-diagram encoding. -/
theorem gluePair_pairing_entry_bitSize_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ)
    {entry : ℕ}
    (hentry :
      entry ∈
        (code.gluePair firstBoundary secondBoundary).pairing) :
    natBitEncoding.size entry ≤ bitEncoding.size code := by
  simp only [gluePair, List.mem_map] at hentry
  rcases hentry with ⟨rewiredEntry, hrewiredErased, rfl⟩
  have hrewired :
      rewiredEntry ∈
        code.pairing.map
          (rewirePartner
            (code.boundaryFlagIndex firstBoundary)
            (code.boundaryFlagIndex secondBoundary)
            (code.partnerIndex
              (code.boundaryFlagIndex firstBoundary))
            (code.partnerIndex
              (code.boundaryFlagIndex secondBoundary))) :=
    eraseTwo_subset _ _ _ hrewiredErased
  rw [List.mem_map] at hrewired
  rcases hrewired with ⟨oldPartner, holdPartner, rfl⟩
  exact
    (natBitEncoding_size_mono
      (compressTwo_le
        (code.boundaryFlagIndex firstBoundary)
        (code.boundaryFlagIndex secondBoundary)
        (rewirePartner
          (code.boundaryFlagIndex firstBoundary)
          (code.boundaryFlagIndex secondBoundary)
          (code.partnerIndex
            (code.boundaryFlagIndex firstBoundary))
          (code.partnerIndex
            (code.boundaryFlagIndex secondBoundary))
          oldPartner))).trans
      (rewirePartner_bitSize_le code
        (code.boundaryFlagIndex firstBoundary)
        (code.boundaryFlagIndex secondBoundary)
        oldPartner holdPartner)

/-- Every unchanged arity payload in a glued raw table remains bounded by
the complete old raw-diagram encoding. -/
theorem gluePair_arity_entry_bitSize_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ)
    {entry : ℕ}
    (hentry :
      entry ∈
        (code.gluePair firstBoundary secondBoundary).arity) :
    natBitEncoding.size entry ≤ bitEncoding.size code := by
  change entry ∈ code.arity at hentry
  exact
    tableEntry_bitSize_le code
      (by simp [serialise]) hentry

/-- Every port-flag payload emitted by total raw pair gluing is no longer
than the old complete raw-diagram encoding. -/
theorem gluePair_portFlag_entry_bitSize_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ)
    {row : List ℕ}
    (hrow :
      row ∈
        (code.gluePair firstBoundary secondBoundary).portFlag)
    {entry : ℕ} (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤ bitEncoding.size code := by
  simp only [gluePair, List.mem_map] at hrow
  rcases hrow with ⟨oldRow, holdRow, rfl⟩
  rw [List.mem_map] at hentry
  rcases hentry with ⟨oldEntry, holdEntry, rfl⟩
  exact
    (natBitEncoding_size_mono
      (compressTwo_le
        (code.boundaryFlagIndex firstBoundary)
        (code.boundaryFlagIndex secondBoundary)
        oldEntry)).trans
      (tableEntry_bitSize_le code
        (by simp [serialise, holdRow]) holdEntry)

/-- Every boundary-flag payload emitted by total raw pair gluing is no
longer than the old complete raw-diagram encoding. -/
theorem gluePair_boundaryFlag_entry_bitSize_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ)
    {entry : ℕ}
    (hentry :
      entry ∈
        (code.gluePair firstBoundary secondBoundary).boundaryFlag) :
    natBitEncoding.size entry ≤ bitEncoding.size code := by
  simp only [gluePair, List.mem_map] at hentry
  rcases hentry with ⟨oldEntry, holdErased, rfl⟩
  have hold : oldEntry ∈ code.boundaryFlag :=
    eraseTwo_subset _ _ _ holdErased
  exact
    (natBitEncoding_size_mono
      (compressTwo_le
        (code.boundaryFlagIndex firstBoundary)
        (code.boundaryFlagIndex secondBoundary)
        oldEntry)).trans
      (tableEntry_bitSize_le code
        (by simp [serialise]) hold)

/-- The free-circle counter emitted by raw pair gluing gains at most one bit
relative to the complete old raw-diagram encoding. -/
theorem gluePair_circles_bitSize_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    natBitEncoding.size
        (code.gluePair firstBoundary secondBoundary).circles ≤
      bitEncoding.size code + 1 := by
  simp only [gluePair]
  split
  · exact
      (natBitEncoding_size_succ_le code.circles).trans
        (Nat.add_le_add_right
          (circles_bitSize_le code) 1)
  · exact
      (circles_bitSize_le code).trans
        (Nat.le_add_right _ 1)

/-- Every natural-number payload in every emitted serialisation row has
binary length at most one plus the old complete encoded length. -/
theorem gluePair_tableEntry_bitSize_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ)
    {row : List ℕ}
    (hrow :
      row ∈
        (code.gluePair firstBoundary secondBoundary).serialise)
    {entry : ℕ} (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤ bitEncoding.size code + 1 := by
  simp only [serialise, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrow
  rcases hrow with hfixed | hport
  · rcases hfixed with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (natBitEncoding_size_mono
          (Nat.sub_le _ _)).trans
          ((flagCount_bitSize_le code).trans
            (Nat.le_add_right _ 1))
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (vertexCount_bitSize_le code).trans
          (Nat.le_add_right _ 1)
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (natBitEncoding_size_mono
          (Nat.sub_le _ _)).trans
          ((boundaryCount_bitSize_le code).trans
            (Nat.le_add_right _ 1))
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        gluePair_circles_bitSize_le
          code firstBoundary secondBoundary
    · exact
        (gluePair_attach_entry_bitSize_le
          code firstBoundary secondBoundary hentry).trans
            (Nat.le_add_right _ 1)
    · exact
        (gluePair_pairing_entry_bitSize_le
          code firstBoundary secondBoundary hentry).trans
            (Nat.le_add_right _ 1)
    · exact
        (gluePair_arity_entry_bitSize_le
          code firstBoundary secondBoundary hentry).trans
            (Nat.le_add_right _ 1)
    · exact
        (gluePair_boundaryFlag_entry_bitSize_le
          code firstBoundary secondBoundary hentry).trans
            (Nat.le_add_right _ 1)
  · exact
      (gluePair_portFlag_entry_bitSize_le
        code firstBoundary secondBoundary hport hentry).trans
          (Nat.le_add_right _ 1)

/-- Explicit cubic representation bound for total raw pair gluing.  The
displayed expression records the two nested self-delimiting list layers. -/
theorem gluePair_bitSize_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    let inputSize := bitEncoding.size code
    bitEncoding.size
        (code.gluePair firstBoundary secondBoundary) ≤
      2 *
        (inputSize *
          (2 * (inputSize * (inputSize + 2) + 1) + 1) +
        1) := by
  dsimp only
  let inputSize := bitEncoding.size code
  let output :=
    code.gluePair firstBoundary secondBoundary
  let rowBound :=
    2 * (inputSize * (inputSize + 2) + 1)
  have hrowLength :
      ∀ row ∈ output.serialise,
        row.length ≤ inputSize := by
    intro row hrow
    exact
      (rowLength_le_itemCount output hrow).trans
        ((gluePair_itemCount_le
          code firstBoundary secondBoundary).trans
            (itemCount_le_bitSize code))
  have hrowSize :
      ∀ row ∈ output.serialise,
        (listBitEncoding natBitEncoding).size row ≤
          rowBound := by
    intro row hrow
    have hlist :=
      listBitEncoding_size_le natBitEncoding row
        (inputSize + 1)
        (by
          intro entry hentry
          exact
            gluePair_tableEntry_bitSize_le
              code firstBoundary secondBoundary
              hrow hentry)
    calc
      (listBitEncoding natBitEncoding).size row ≤
          2 *
            (row.length * (inputSize + 1 + 1) + 1) :=
        hlist
      _ ≤ rowBound := by
        dsimp [rowBound]
        exact
          Nat.mul_le_mul_left 2
            (Nat.add_le_add_right
              (by
                simpa [Nat.add_assoc] using
                  Nat.mul_le_mul_right
                    (inputSize + 2)
                    (hrowLength row hrow))
              1)
  have hrowCount :
      output.serialise.length ≤ inputSize := by
    dsimp [output]
    rw [gluePair_serialise_length]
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
        (output.serialise.length * (rowBound + 1) + 1) :=
      houter
    _ ≤
      2 *
        (inputSize *
          (2 * (inputSize * (inputSize + 2) + 1) + 1) +
        1) := by
      dsimp [rowBound]
      exact
        Nat.mul_le_mul_left 2
          (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ hrowCount) 1)

/-- The diagram component is a subrepresentation of the complete encoded
raw-gluing input. -/
theorem shape_bitSize_le_gluePairInput
    (input : GluePairInput) :
    bitEncoding.size input.1 ≤
      gluePairInputBitEncoding.size input := by
  simp [gluePairInputBitEncoding]
  omega

/-- Canonical total raw pair gluing has polynomial output size under its
exact external input and output encodings. -/
theorem gluePair_polynomialOutputSize :
    Complexity.PolynomialOutputSize
      gluePairInputBitEncoding bitEncoding
      gluePairFromInput := by
  refine ⟨8, 3, ?_⟩
  rintro ⟨code, ⟨firstBoundary, secondBoundary⟩⟩
  let inputSize := bitEncoding.size code
  have hexplicit :=
    gluePair_bitSize_le code
      firstBoundary secondBoundary
  have hcubic :
      2 *
          (inputSize *
            (2 * (inputSize * (inputSize + 2) + 1) + 1) +
          1) ≤
        8 * (inputSize + 1) ^ 3 := by
    nlinarith
  have hinput :
      inputSize + 1 ≤
        gluePairInputBitEncoding.size
          (code, (firstBoundary, secondBoundary)) + 1 :=
    Nat.add_le_add_right
      (shape_bitSize_le_gluePairInput
        (code, (firstBoundary, secondBoundary))) 1
  calc
    bitEncoding.size
        (gluePairFromInput
          (code, (firstBoundary, secondBoundary))) ≤
      2 *
        (inputSize *
          (2 * (inputSize * (inputSize + 2) + 1) + 1) +
        1) :=
      hexplicit
    _ ≤ 8 * (inputSize + 1) ^ 3 :=
      hcubic
    _ ≤
      8 *
        (gluePairInputBitEncoding.size
          (code, (firstBoundary, secondBoundary)) + 1) ^ 3 :=
      Nat.mul_le_mul_left 8
        (Nat.pow_le_pow_left hinput 3)

end Undec.Core.Holant.Diagram.RawShapeCode
