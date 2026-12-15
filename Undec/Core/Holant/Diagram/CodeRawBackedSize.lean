module

public import Undec.Core.Holant.Diagram.CodeRawBackedEncoding
public import Undec.Core.Holant.Diagram.CodeEncoding
public import Undec.Core.Holant.Diagram.RawSize

/-!
# Size comparison for the two dependent shape encodings

The raw-backed and dependency-ordered encodings of `ShapeCode` have
polynomially related lengths. This is representation accounting; it does not
construct a machine translating between the two encodings.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

private theorem raw_itemCount (code : ShapeCode) :
    (RawShapeCode.ofShapeCode code).itemCount =
      4 + 2 * code.flagCount + code.vertexCount +
        code.boundaryCount + code.portCount := by
  simp [RawShapeCode.itemCount, RawShapeCode.ofShapeCode,
    portCount, List.map_ofFn, Fin.sum_ofFn]
  omega

private theorem raw_serialise_length (code : ShapeCode) :
    (RawShapeCode.ofShapeCode code).serialise.length =
      8 + code.vertexCount := by
  simp [RawShapeCode.serialise_length,
    RawShapeCode.ofShapeCode]

/-- The direct dependent-field encoding has polynomial size in the
raw-backed table encoding. -/
theorem direct_size_le_rawBacked_cubic (code : ShapeCode) :
    bitEncoding.size code ≤
      125000 * (rawBackedBitEncoding.size code + 1) ^ 3 := by
  let raw := RawShapeCode.ofShapeCode code
  let length := rawBackedBitEncoding.size code
  have hsize : raw.TablesWellSized :=
    RawShapeCode.ofShapeCode_tablesWellSized code
  have hflags : code.flagCount ≤ length := by
    change raw.flagCount ≤ RawShapeCode.bitEncoding.size raw
    exact hsize.flagCount_le_bitSize
  have hvertices : code.vertexCount ≤ length := by
    change raw.vertexCount ≤ RawShapeCode.bitEncoding.size raw
    exact hsize.vertexCount_le_bitSize
  have hboundary : code.boundaryCount ≤ length := by
    change raw.boundaryCount ≤ RawShapeCode.bitEncoding.size raw
    exact hsize.boundaryCount_le_bitSize
  have hports : code.portCount ≤ length := by
    have hitem := RawShapeCode.itemCount_le_bitSize raw
    rw [raw_itemCount] at hitem
    change code.portCount ≤ RawShapeCode.bitEncoding.size raw
    omega
  have hcircles : natBitEncoding.size code.circles ≤ length := by
    change natBitEncoding.size raw.circles ≤
      RawShapeCode.bitEncoding.size raw
    exact RawShapeCode.circles_bitSize_le raw
  have hbudget :
      code.flagCount + code.vertexCount +
        code.boundaryCount + code.portCount +
        natBitEncoding.size code.circles + 1 ≤
          5 * (length + 1) := by
    omega
  calc
    bitEncoding.size code ≤
        1000 * (code.flagCount + code.vertexCount +
          code.boundaryCount + code.portCount +
          natBitEncoding.size code.circles + 1) ^ 3 :=
      bitEncoding_size_le_cubic_tableBits code
    _ ≤ 1000 * (5 * (length + 1)) ^ 3 := by
      gcongr
    _ = 125000 * (rawBackedBitEncoding.size code + 1) ^ 3 := by
      dsimp [length]
      ring

private theorem raw_entry_size_le (code : ShapeCode)
    {row : List ℕ}
    (hrow : row ∈ (RawShapeCode.ofShapeCode code).serialise)
    {entry : ℕ} (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤
      2 * (bitEncoding.size code + 1) := by
  let raw := RawShapeCode.ofShapeCode code
  let length := bitEncoding.size code
  have hcounts :=
    tableItemCount_add_circleBits_le_bitEncoding_size code
  have hflag : code.flagCount ≤ length := by omega
  have hvertex : code.vertexCount ≤ length := by omega
  have hboundary : code.boundaryCount ≤ length := by omega
  have hport : code.portCount ≤ length := by omega
  have hcircle : natBitEncoding.size code.circles ≤ length := by omega
  have hnat {value : ℕ} (hvalue : value ≤ 2 * (length + 1)) :
      natBitEncoding.size value ≤ 2 * (length + 1) := by
    rw [natBitEncoding_size_eq_natSize]
    exact (natSize_le_self value).trans hvalue
  have hsize : raw.TablesWellSized :=
    RawShapeCode.ofShapeCode_tablesWellSized code
  have hattach :
      ∀ value ∈ raw.attach,
        natBitEncoding.size value ≤ 2 * (length + 1) := by
    intro value hvalue
    have h := hsize.attachBounds value hvalue
    dsimp [RawShapeCode.attachmentEntryInBounds,
      raw, RawShapeCode.ofShapeCode] at h
    apply hnat
    omega
  have hpairing :
      ∀ value ∈ raw.pairing,
        natBitEncoding.size value ≤ 2 * (length + 1) := by
    intro value hvalue
    have h := hsize.pairingTable.2 value hvalue
    apply hnat
    dsimp [raw, RawShapeCode.ofShapeCode] at h
    omega
  have harity :
      ∀ value ∈ raw.arity,
        natBitEncoding.size value ≤ 2 * (length + 1) := by
    change ∀ value ∈ List.ofFn code.arity,
      natBitEncoding.size value ≤ 2 * (length + 1)
    rw [List.forall_mem_ofFn_iff]
    intro vertex
    apply hnat
    have hsingle : code.arity vertex ≤ code.portCount := by
      unfold portCount
      exact Finset.single_le_sum
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ vertex)
    omega
  have hboundaryFlag :
      ∀ value ∈ raw.boundaryFlag,
        natBitEncoding.size value ≤ 2 * (length + 1) := by
    intro value hvalue
    have h := hsize.boundaryTable.2 value hvalue
    apply hnat
    dsimp [raw, RawShapeCode.ofShapeCode] at h
    omega
  have hportFlag :
      ∀ values ∈ raw.portFlag, ∀ value ∈ values,
        natBitEncoding.size value ≤ 2 * (length + 1) := by
    change
      ∀ values ∈
        List.ofFn (fun vertex : Fin code.vertexCount =>
          (List.ofFn (code.portFlag vertex)).map Fin.val),
        ∀ value ∈ values,
          natBitEncoding.size value ≤ 2 * (length + 1)
    rw [List.forall_mem_ofFn_iff]
    intro vertex value hvalue
    rcases List.mem_map.mp hvalue with ⟨flag, _, rfl⟩
    apply hnat
    have hindex := flag.isLt
    omega
  simp only [RawShapeCode.serialise, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with hfixed | hportrow
  · rcases hfixed with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at hentry
      subst entry
      change natBitEncoding.size code.flagCount ≤ _
      exact hnat (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      change natBitEncoding.size code.vertexCount ≤ _
      exact hnat (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      change natBitEncoding.size code.boundaryCount ≤ _
      exact hnat (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      change natBitEncoding.size code.circles ≤ _
      omega
    · exact hattach entry hentry
    · exact hpairing entry hentry
    · exact harity entry hentry
    · exact hboundaryFlag entry hentry
  · exact hportFlag row hportrow entry hentry

/-- The raw-backed encoding also has polynomial size in the direct
dependent-field encoding. -/
theorem rawBacked_size_le_direct_cubic (code : ShapeCode) :
    rawBackedBitEncoding.size code ≤
      1000 * (bitEncoding.size code + 1) ^ 3 := by
  let raw := RawShapeCode.ofShapeCode code
  let length := bitEncoding.size code
  have hcounts :=
    tableItemCount_add_circleBits_le_bitEncoding_size code
  have hitem : raw.itemCount ≤ 4 + 5 * length := by
    rw [raw_itemCount]
    omega
  have hrows : raw.serialise.length ≤ 8 + length := by
    rw [raw_serialise_length]
    omega
  have hraw := RawShapeCode.bitEncoding_size_le_of_entryBound
    raw (2 * (length + 1)) (by
      intro row hrow entry hentry
      exact raw_entry_size_le code hrow hentry)
  have hformula :
      2 * (raw.serialise.length *
          (2 * (raw.itemCount * (2 * (length + 1) + 1) + 1) + 1) + 1) ≤
        1000 * (length + 1) ^ 3 := by
    let t := length + 1
    have ht : 1 ≤ t := by dsimp [t]; omega
    have hrowbound : raw.serialise.length ≤ 8 * t := by
      dsimp [t]
      omega
    have hitembound : raw.itemCount ≤ 5 * t := by
      dsimp [t]
      omega
    have hentrybound : 2 * (length + 1) + 1 ≤ 3 * t := by
      dsimp [t]
      omega
    have hinner :
        2 * (raw.itemCount * (2 * (length + 1) + 1) + 1) + 1 ≤
          33 * t ^ 2 := by
      have hmul :
          raw.itemCount * (2 * (length + 1) + 1) ≤
            (5 * t) * (3 * t) := by gcongr
      have ht2 : 1 ≤ t ^ 2 := by nlinarith
      nlinarith
    have houter :
        raw.serialise.length *
            (2 * (raw.itemCount * (2 * (length + 1) + 1) + 1) + 1) ≤
          (8 * t) * (33 * t ^ 2) := by gcongr
    have ht3 : 1 ≤ t ^ 3 := by nlinarith
    dsimp [t] at *
    nlinarith
  change RawShapeCode.bitEncoding.size raw ≤ _
  exact hraw.trans hformula

/-- The two decodable shape encodings have polynomially related bit
lengths. A running-time translator is a separate obligation. -/
theorem polynomiallyRelated_direct_rawBacked :
    Undec.Core.Holant.Complexity.PolynomiallyRelatedEncodings
      bitEncoding rawBackedBitEncoding :=
  ⟨⟨125000, 3, direct_size_le_rawBacked_cubic⟩,
    ⟨1000, 3, rawBacked_size_le_direct_cubic⟩⟩

end Undec.Core.Holant.Diagram.ShapeCode
