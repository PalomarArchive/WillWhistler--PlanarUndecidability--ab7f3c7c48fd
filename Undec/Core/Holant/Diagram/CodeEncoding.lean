module

public import Undec.Core.Holant.Diagram.Code
public import Undec.Core.Holant.Encoding.FinitePi
public import Undec.Core.Holant.Encoding.DependentPair
public import Mathlib

/-!
# Bit encoding of numeric half-edge shapes

All fields of `ShapeCode` are finite tables. A dependent-pair encoding
records the counts and arity table before the index-dependent tables that
use them. The decoder checks every table length and every finite index.
This encoding applies to malformed shapes too; structural well-formedness
remains a separate decidable predicate.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- The dependency-ordered fields of a numeric shape. -/
abbrev Fields :=
  Σ flagCount : ℕ,
  Σ vertexCount : ℕ,
  Σ boundaryCount : ℕ,
  Σ arity : Fin vertexCount → ℕ,
  Σ _attach : Fin flagCount → Fin vertexCount ⊕ Fin boundaryCount,
  Σ _pairing : Fin flagCount → Fin flagCount,
  Σ _portFlag : (vertex : Fin vertexCount) →
      Fin (arity vertex) → Fin flagCount,
  Σ _boundaryFlag : Fin boundaryCount → Fin flagCount,
    ℕ

def toFields (code : ShapeCode) : Fields :=
  ⟨code.flagCount, code.vertexCount, code.boundaryCount,
    code.arity, code.attach, code.pairing, code.portFlag,
    code.boundaryFlag, code.circles⟩

def fromFields : Fields → ShapeCode
  | ⟨flagCount, vertexCount, boundaryCount,
      arity, attach, pairing, portFlag, boundaryFlag, circles⟩ =>
      { flagCount := flagCount
        vertexCount := vertexCount
        boundaryCount := boundaryCount
        attach := attach
        pairing := pairing
        arity := arity
        portFlag := portFlag
        boundaryFlag := boundaryFlag
        circles := circles }

private theorem fromFields_toFields (code : ShapeCode) :
    fromFields (toFields code) = code := by
  cases code
  rfl

private theorem toFields_fromFields (fields : Fields) :
    toFields (fromFields fields) = fields := by
  rcases fields with
    ⟨flagCount, vertexCount, boundaryCount,
      arity, attach, pairing, portFlag, boundaryFlag, circles⟩
  rfl

/-- Encode counts and all finite tables in their dependency order. -/
def fieldsEncoding : BitEncoding Fields :=
  sigmaBitEncoding natBitEncoding fun flagCount =>
  sigmaBitEncoding natBitEncoding fun vertexCount =>
  sigmaBitEncoding natBitEncoding fun boundaryCount =>
  sigmaBitEncoding
    (finitePiBitEncoding (fun _ : Fin vertexCount => natBitEncoding))
    fun arity =>
  sigmaBitEncoding
    (finitePiBitEncoding (fun _ : Fin flagCount =>
      sumBitEncoding (finBitEncoding vertexCount)
        (finBitEncoding boundaryCount)))
    fun _attach =>
  sigmaBitEncoding
    (finitePiBitEncoding (fun _ : Fin flagCount =>
      finBitEncoding flagCount))
    fun _pairing =>
  sigmaBitEncoding
    (finitePiBitEncoding (fun vertex : Fin vertexCount =>
      finitePiBitEncoding (fun _ : Fin (arity vertex) =>
        finBitEncoding flagCount)))
    fun _portFlag =>
  sigmaBitEncoding
    (finitePiBitEncoding (fun _ : Fin boundaryCount =>
      finBitEncoding flagCount))
    fun _boundaryFlag => natBitEncoding

/-- Decodable Boolean-string representation of every numeric half-edge
shape, including empty, open and malformed tables. -/
def bitEncoding : BitEncoding ShapeCode where
  encode code := fieldsEncoding.encode (toFields code)
  decode bits := fromFields <$> fieldsEncoding.decode bits
  decode_encode code := by
    rw [fieldsEncoding.decode_encode]
    simp [fromFields_toFields]

def arityEncoding (code : ShapeCode) :
    BitEncoding (Fin code.vertexCount → ℕ) :=
  finitePiBitEncoding (fun _ => natBitEncoding)

def attachEncoding (code : ShapeCode) :
    BitEncoding
      (Fin code.flagCount →
        Fin code.vertexCount ⊕ Fin code.boundaryCount) :=
  finitePiBitEncoding (fun _ =>
    sumBitEncoding (finBitEncoding code.vertexCount)
      (finBitEncoding code.boundaryCount))

def pairingEncoding (code : ShapeCode) :
    BitEncoding (Fin code.flagCount → Fin code.flagCount) :=
  finitePiBitEncoding (fun _ => finBitEncoding code.flagCount)

def portFlagEncoding (code : ShapeCode) :
    BitEncoding ((vertex : Fin code.vertexCount) →
      Fin (code.arity vertex) → Fin code.flagCount) :=
  finitePiBitEncoding (fun _vertex =>
    finitePiBitEncoding (fun _ => finBitEncoding code.flagCount))

def boundaryFlagEncoding (code : ShapeCode) :
    BitEncoding (Fin code.boundaryCount → Fin code.flagCount) :=
  finitePiBitEncoding (fun _ => finBitEncoding code.flagCount)

private theorem finitePi_cellSizes_le_size
    {n : ℕ} {α : Fin n → Type}
    (item : (index : Fin n) → BitEncoding (α index))
    (table : (index : Fin n) → α index) :
    (∑ index, (item index).size (table index)) ≤
      (finitePiBitEncoding item).size table := by
  let payloads :=
    List.ofFn fun index => (item index).encode (table index)
  have hsum :
      (payloads.map List.length).sum ≤
        listEncodingTokenCount bitstringEncoding payloads := by
    induction payloads with
    | nil => simp [listEncodingTokenCount]
    | cons payload rest ih =>
        simp only [List.map_cons, List.sum_cons,
          listEncodingTokenCount]
        rw [bitstringEncoding_size]
        omega
  change (∑ index, (item index).size (table index)) ≤
    (listBitEncoding bitstringEncoding).size payloads
  rw [listBitEncoding_size]
  rw [← Fin.sum_ofFn]
  have hrewrite :
      (List.ofFn fun index => (item index).size (table index)).sum =
        (payloads.map List.length).sum := by
    simp [payloads, List.map_ofFn, Function.comp_def, BitEncoding.size]
  rw [hrewrite]
  omega

/-- Exact bit-size decomposition of a numeric shape into its three counts,
five finite tables, and circle count. -/
theorem bitEncoding_size (code : ShapeCode) :
    bitEncoding.size code =
      2 * natBitEncoding.size code.flagCount + 1 +
      (2 * natBitEncoding.size code.vertexCount + 1 +
      (2 * natBitEncoding.size code.boundaryCount + 1 +
      (2 * (arityEncoding code).size code.arity + 1 +
      (2 * (attachEncoding code).size code.attach + 1 +
      (2 * (pairingEncoding code).size code.pairing + 1 +
      (2 * (portFlagEncoding code).size code.portFlag + 1 +
      (2 * (boundaryFlagEncoding code).size code.boundaryFlag + 1 +
        natBitEncoding.size code.circles))))))) := by
  change fieldsEncoding.size (toFields code) = _
  simp [fieldsEncoding, toFields, sigmaBitEncoding_size,
    arityEncoding, attachEncoding, pairingEncoding,
    portFlagEncoding, boundaryFlagEncoding]

/-- Every finite table entry and every bit of the encoded circle count
contributes to the serialized shape. The circle *value* is deliberately
excluded because it can be much larger than its binary length. -/
theorem tableItemCount_add_circleBits_le_bitEncoding_size
    (code : ShapeCode) :
    code.flagCount + code.vertexCount + code.boundaryCount +
      code.portCount + natBitEncoding.size code.circles ≤
        bitEncoding.size code := by
  have hflags : code.flagCount ≤
      (pairingEncoding code).size code.pairing :=
    finitePiBitEncoding_indexCount_le_size _ _
  have hvertices : code.vertexCount ≤
      (arityEncoding code).size code.arity :=
    finitePiBitEncoding_indexCount_le_size _ _
  have hboundaries : code.boundaryCount ≤
      (boundaryFlagEncoding code).size code.boundaryFlag :=
    finitePiBitEncoding_indexCount_le_size _ _
  have hports : code.portCount ≤
      (portFlagEncoding code).size code.portFlag := by
    unfold portCount
    calc
      (∑ vertex, code.arity vertex) ≤
          ∑ vertex,
            (finitePiBitEncoding (fun _ : Fin (code.arity vertex) =>
              finBitEncoding code.flagCount)).size
                (code.portFlag vertex) := by
          apply Finset.sum_le_sum
          intro vertex _
          exact finitePiBitEncoding_indexCount_le_size _ _
      _ ≤ (portFlagEncoding code).size code.portFlag :=
        finitePi_cellSizes_le_size _ _
  rw [bitEncoding_size]
  omega

theorem tableItemCount_le_bitEncoding_size (code : ShapeCode) :
    code.flagCount + code.vertexCount + code.boundaryCount +
      code.portCount ≤ bitEncoding.size code := by
  have h := tableItemCount_add_circleBits_le_bitEncoding_size code
  omega

theorem itemCount_le_bitEncoding_size_add_circles
    (code : ShapeCode) :
    code.itemCount ≤ bitEncoding.size code + code.circles := by
  have h := tableItemCount_le_bitEncoding_size code
  dsimp [itemCount] at h ⊢
  omega

/-- The complete decodable shape code has cubic bit length in its table
count plus the *binary length* of its circle count. This remains useful when
the number of circles is much larger than its encoding. -/
theorem bitEncoding_size_le_cubic_tableBits (code : ShapeCode) :
    bitEncoding.size code ≤
      1000 * (code.flagCount + code.vertexCount +
        code.boundaryCount + code.portCount +
        natBitEncoding.size code.circles + 1) ^ 3 := by
  let m := code.flagCount + code.vertexCount +
    code.boundaryCount + code.portCount +
    natBitEncoding.size code.circles + 1
  have hflag : code.flagCount ≤ m := by
    dsimp [m]
    omega
  have hvertex : code.vertexCount ≤ m := by
    dsimp [m]
    omega
  have hboundary : code.boundaryCount ≤ m := by
    dsimp [m]
    omega
  have harity (vertex : Fin code.vertexCount) :
      code.arity vertex ≤ m := by
    have hport : code.arity vertex ≤ code.portCount := by
      unfold portCount
      exact Finset.single_le_sum
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ vertex)
    dsimp [m]
    omega
  have hnat (value : ℕ) (hvalue : value ≤ m) :
      natBitEncoding.size value ≤ m := by
    rw [natBitEncoding_size_eq_natSize]
    exact (natSize_le_self value).trans hvalue
  have hfin {count : ℕ} (hcount : count ≤ m)
      (value : Fin count) :
      (finBitEncoding count).size value ≤ m := by
    rw [finBitEncoding_size]
    change natBitEncoding.size value.val ≤ m
    exact hnat value.val (by omega)
  have hflagBits : natBitEncoding.size code.flagCount ≤ m :=
    hnat _ hflag
  have hvertexBits : natBitEncoding.size code.vertexCount ≤ m :=
    hnat _ hvertex
  have hboundaryBits : natBitEncoding.size code.boundaryCount ≤ m :=
    hnat _ hboundary
  have hcircleBits : natBitEncoding.size code.circles ≤ m := by
    dsimp [m]
    omega
  have harityBits : (arityEncoding code).size code.arity ≤
      2 * (m * (m + 1) + 1) := by
    exact (finitePiBitEncoding_size_le
      (fun _ : Fin code.vertexCount => natBitEncoding)
      code.arity m (fun vertex => hnat _ (harity vertex))).trans
        (by gcongr)
  have hattachBits : (attachEncoding code).size code.attach ≤
      2 * (m * (m + 2) + 1) := by
    have h := finitePiBitEncoding_size_le
      (fun _ : Fin code.flagCount =>
        sumBitEncoding (finBitEncoding code.vertexCount)
          (finBitEncoding code.boundaryCount))
      code.attach (m + 1) (by
        intro flag
        cases hentry : code.attach flag with
        | inl vertex =>
            rw [sumBitEncoding_size_inl]
            have hv := hfin hvertex vertex
            omega
        | inr boundary =>
            rw [sumBitEncoding_size_inr]
            have hb := hfin hboundary boundary
            omega)
    exact h.trans (by gcongr)
  have hpairBits : (pairingEncoding code).size code.pairing ≤
      2 * (m * (m + 1) + 1) := by
    have h := finitePiBitEncoding_size_le
      (fun _ : Fin code.flagCount => finBitEncoding code.flagCount)
      code.pairing m (fun flag => hfin hflag (code.pairing flag))
    exact h.trans (by gcongr)
  have hboundaryFlagBits :
      (boundaryFlagEncoding code).size code.boundaryFlag ≤
        2 * (m * (m + 1) + 1) := by
    have h := finitePiBitEncoding_size_le
      (fun _ : Fin code.boundaryCount => finBitEncoding code.flagCount)
      code.boundaryFlag m
      (fun boundary => hfin hflag (code.boundaryFlag boundary))
    exact h.trans (by gcongr)
  let innerBound := 2 * (m * (m + 1) + 1)
  have hinner (vertex : Fin code.vertexCount) :
      (finitePiBitEncoding
          (fun _ : Fin (code.arity vertex) =>
            finBitEncoding code.flagCount)).size
          (code.portFlag vertex) ≤ innerBound := by
    have h := finitePiBitEncoding_size_le
      (fun _ : Fin (code.arity vertex) =>
        finBitEncoding code.flagCount)
      (code.portFlag vertex) m
      (fun port => hfin hflag (code.portFlag vertex port))
    exact h.trans (by dsimp [innerBound]; gcongr; exact harity vertex)
  have hportBits : (portFlagEncoding code).size code.portFlag ≤
      2 * (m * (innerBound + 1) + 1) := by
    have h := finitePiBitEncoding_size_le
      (fun vertex : Fin code.vertexCount =>
        finitePiBitEncoding (fun _ : Fin (code.arity vertex) =>
          finBitEncoding code.flagCount))
      code.portFlag innerBound hinner
    exact h.trans (by gcongr)
  rw [bitEncoding_size]
  change 2 * natBitEncoding.size code.flagCount + 1 +
      (2 * natBitEncoding.size code.vertexCount + 1 +
      (2 * natBitEncoding.size code.boundaryCount + 1 +
      (2 * (arityEncoding code).size code.arity + 1 +
      (2 * (attachEncoding code).size code.attach + 1 +
      (2 * (pairingEncoding code).size code.pairing + 1 +
      (2 * (portFlagEncoding code).size code.portFlag + 1 +
      (2 * (boundaryFlagEncoding code).size code.boundaryFlag + 1 +
        natBitEncoding.size code.circles))))))) ≤ 1000 * m ^ 3
  dsimp [innerBound] at *
  have hm : 0 < m := by dsimp [m]; omega
  have hpow0 : 1 ≤ m ^ 3 := by
    simpa using (Nat.pow_le_pow_right hm (show 0 ≤ 3 by omega))
  have hpow1 : m ≤ m ^ 3 := by
    simpa using (Nat.pow_le_pow_right hm (show 1 ≤ 3 by omega))
  have hpow2 : m ^ 2 ≤ m ^ 3 := by
    exact Nat.pow_le_pow_right hm (by omega)
  nlinarith

/-- The older item-count bound follows because a natural's binary length
does not exceed its value. -/
theorem bitEncoding_size_le_cubic (code : ShapeCode) :
    bitEncoding.size code ≤ 1000 * (code.itemCount + 1) ^ 3 := by
  have hcircle : natBitEncoding.size code.circles ≤ code.circles := by
    rw [natBitEncoding_size_eq_natSize]
    exact natSize_le_self _
  have hbudget :
      code.flagCount + code.vertexCount +
        code.boundaryCount + code.portCount +
        natBitEncoding.size code.circles + 1 ≤
          code.itemCount + 1 := by
    simp only [itemCount]
    omega
  exact (bitEncoding_size_le_cubic_tableBits code).trans
    (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hbudget 3))

end Undec.Core.Holant.Diagram.ShapeCode
