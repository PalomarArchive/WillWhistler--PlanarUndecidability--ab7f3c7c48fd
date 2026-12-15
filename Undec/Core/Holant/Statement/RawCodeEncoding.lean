module

public import Undec.Core.Holant.Statement.EncodingSize
public import Undec.Core.Holant.Encoding.DependentPair
public import Undec.Core.Holant.Encoding.List

/-!
# Decodable Boolean representation of statement input codes

The challenge uses a bracketed alphabet for its official input encoding.
This module gives the same dependent raw-code data a reusable Boolean
encoding, with an explicit decoder and a length comparison against the
challenge's encoding. The polynomial-time translation is proved separately
in `ChallengeRawCodeSerializer`.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

/-- Encode a row using a binary label and a framed list of edge indices. -/
def rowBitEncoding (edgeCount : ℕ) : BitEncoding (Row edgeCount) where
  encode row :=
    (prodBitEncoding natBitEncoding
      (listBitEncoding (finBitEncoding edgeCount))).encode
        (row.label, row.ports)
  decode bits :=
    (fun pair => (⟨pair.1, pair.2⟩ : Row edgeCount)) <$>
      (prodBitEncoding natBitEncoding
        (listBitEncoding (finBitEncoding edgeCount))).decode bits
  decode_encode row := by
    cases row
    rw [(prodBitEncoding natBitEncoding
      (listBitEncoding (finBitEncoding edgeCount))).decode_encode]
    rfl

@[simp] theorem rowBitEncoding_size (edgeCount : ℕ)
    (row : Row edgeCount) :
    (rowBitEncoding edgeCount).size row =
      2 * natBitEncoding.size row.label + 1 +
        (listBitEncoding (finBitEncoding edgeCount)).size row.ports := by
  change (prodBitEncoding natBitEncoding
    (listBitEncoding (finBitEncoding edgeCount))).size
      (row.label, row.ports) = _
  exact prodBitEncoding_size _ _ _

/-- The edge count and the two lists of rows indexed by it. -/
abbrev RawCode.Fields :=
  Σ edgeCount : ℕ,
    List (Row edgeCount) × List (Row edgeCount)

/-- View a raw code as its dependent pair of fields. -/
def RawCode.toFields (code : RawCode) : RawCode.Fields :=
  ⟨code.edgeCount, (code.left, code.right)⟩

/-- Construct a raw code from its dependent pair of fields. -/
def RawCode.fromFields (fields : RawCode.Fields) : RawCode :=
  ⟨fields.1, fields.2.1, fields.2.2⟩

private theorem RawCode.fromFields_toFields (code : RawCode) :
    RawCode.fromFields (RawCode.toFields code) = code := by
  cases code
  rfl

/-- Encode the edge count first; that count determines the type of every
edge index in the two row lists. -/
def rawCodeBitEncoding : BitEncoding RawCode where
  encode code :=
    (sigmaBitEncoding natBitEncoding
      (fun edgeCount =>
        prodBitEncoding
          (listBitEncoding (rowBitEncoding edgeCount))
          (listBitEncoding (rowBitEncoding edgeCount)))).encode
      code.toFields
  decode bits :=
    RawCode.fromFields <$>
      (sigmaBitEncoding natBitEncoding
        (fun edgeCount =>
          prodBitEncoding
            (listBitEncoding (rowBitEncoding edgeCount))
            (listBitEncoding (rowBitEncoding edgeCount)))).decode bits
  decode_encode code := by
    rw [(sigmaBitEncoding natBitEncoding
      (fun edgeCount =>
        prodBitEncoding
          (listBitEncoding (rowBitEncoding edgeCount))
          (listBitEncoding (rowBitEncoding edgeCount)))).decode_encode]
    simp [RawCode.fromFields_toFields]

@[simp] theorem rawCodeBitEncoding_size (code : RawCode) :
    rawCodeBitEncoding.size code =
      2 * natBitEncoding.size code.edgeCount + 2 +
        2 * (listBitEncoding (rowBitEncoding code.edgeCount)).size code.left +
        (listBitEncoding (rowBitEncoding code.edgeCount)).size code.right := by
  change (sigmaBitEncoding natBitEncoding
      (fun edgeCount =>
        prodBitEncoding
          (listBitEncoding (rowBitEncoding edgeCount))
          (listBitEncoding (rowBitEncoding edgeCount)))).size
      code.toFields = _
  rw [sigmaBitEncoding_size, prodBitEncoding_size]
  dsimp [RawCode.toFields]
  omega

/-- Framing the binary edge indices increases the port-list length by at
most a factor of two relative to the statement's bracketed list. -/
theorem portListBitEncoding_size_le {edgeCount : ℕ}
    (ports : List (Fin edgeCount)) :
    (listBitEncoding (finBitEncoding edgeCount)).size ports ≤
      2 * (encodeList
        (fun edge : Fin edgeCount => encodeNat edge.val) ports).length := by
  induction ports with
  | nil =>
      simp [listBitEncoding_size, listEncodingTokenCount,
        encodeList_length]
  | cons port ports ih =>
      have hport :
          (finBitEncoding edgeCount).size port =
            (encodeNat port.val).length := by
        rw [finBitEncoding_size, encodeNat_length]
      rw [encodeList_length_cons]
      simp only [listBitEncoding_size, listEncodingTokenCount] at ih ⊢
      omega

/-- Each row's binary representation has at most twice the challenge row
length, even for malformed rows and empty port lists. -/
theorem rowBitEncoding_size_le_encodeRow_length {edgeCount : ℕ}
    (row : Row edgeCount) :
    (rowBitEncoding edgeCount).size row ≤
      2 * (encodeRow row).length := by
  have hports := portListBitEncoding_size_le row.ports
  have hlabel :
      natBitEncoding.size row.label =
        (encodeNat row.label).length := by
    rw [natBitEncoding_size, encodeNat_length]
  rw [rowBitEncoding_size, encodeRow_length, hlabel]
  omega

/-- The binary row-list framing is bounded by four times the challenge's
row-list length. -/
theorem rowListBitEncoding_size_le {edgeCount : ℕ}
    (rows : List (Row edgeCount)) :
    (listBitEncoding (rowBitEncoding edgeCount)).size rows ≤
      4 * (encodeList encodeRow rows).length := by
  induction rows with
  | nil =>
      simp [listBitEncoding_size, listEncodingTokenCount,
        encodeList_length]
  | cons row rows ih =>
      have hrow := rowBitEncoding_size_le_encodeRow_length row
      rw [encodeList_length_cons]
      simp only [listBitEncoding_size, listEncodingTokenCount] at ih ⊢
      omega

/-- The complete Boolean code is linearly bounded by the exact challenge
input length, with no validity or planarity assumption. -/
theorem rawCodeBitEncoding_size_le_encodeRawCode_length
    (code : RawCode) :
    rawCodeBitEncoding.size code ≤
      8 * (encodeRawCode code).length := by
  have hleft := rowListBitEncoding_size_le code.left
  have hright := rowListBitEncoding_size_le code.right
  have hcount :
      natBitEncoding.size code.edgeCount =
        (encodeNat code.edgeCount).length := by
    rw [natBitEncoding_size, encodeNat_length]
  rw [rawCodeBitEncoding_size, encodeRawCode_length, hcount]
  omega

/-- The statement's port-list delimiters fit within the framed Boolean
representation. -/
theorem encodePortList_length_le_bitEncoding {edgeCount : ℕ}
    (ports : List (Fin edgeCount)) :
    (encodeList
      (fun edge : Fin edgeCount => encodeNat edge.val) ports).length ≤
        (listBitEncoding (finBitEncoding edgeCount)).size ports := by
  induction ports with
  | nil =>
      simp [listBitEncoding_size, listEncodingTokenCount,
        encodeList_length]
  | cons port ports ih =>
      have hport :
          (finBitEncoding edgeCount).size port =
            (encodeNat port.val).length := by
        rw [finBitEncoding_size, encodeNat_length]
      rw [encodeList_length_cons]
      simp only [listBitEncoding_size, listEncodingTokenCount] at ih ⊢
      omega

theorem encodeRow_length_le_twice_rowBitEncoding_size
    {edgeCount : ℕ} (row : Row edgeCount) :
    (encodeRow row).length ≤
      2 * (rowBitEncoding edgeCount).size row := by
  have hports := encodePortList_length_le_bitEncoding row.ports
  have hportsMin :
      2 ≤ (listBitEncoding (finBitEncoding edgeCount)).size
        row.ports := by
    have hstatement :
        2 ≤ (encodeList
          (fun edge : Fin edgeCount => encodeNat edge.val)
            row.ports).length := by
      rw [encodeList_length]
      omega
    omega
  have hlabel :
      natBitEncoding.size row.label =
        (encodeNat row.label).length := by
    rw [natBitEncoding_size, encodeNat_length]
  rw [rowBitEncoding_size, encodeRow_length, hlabel]
  omega

theorem encodeRowList_length_le_bitEncoding {edgeCount : ℕ}
    (rows : List (Row edgeCount)) :
    (encodeList encodeRow rows).length ≤
      (listBitEncoding (rowBitEncoding edgeCount)).size rows := by
  induction rows with
  | nil =>
      simp [listBitEncoding_size, listEncodingTokenCount,
        encodeList_length]
  | cons row rows ih =>
      have hrow := encodeRow_length_le_twice_rowBitEncoding_size row
      rw [encodeList_length_cons]
      simp only [listBitEncoding_size, listEncodingTokenCount] at ih ⊢
      omega

/-- Both raw-code encodings are linearly equivalent in length on every code,
without a well-formedness assumption. -/
theorem encodeRawCode_length_le_rawCodeBitEncoding_size
    (code : RawCode) :
    (encodeRawCode code).length ≤
      rawCodeBitEncoding.size code := by
  have hleft := encodeRowList_length_le_bitEncoding code.left
  have hright := encodeRowList_length_le_bitEncoding code.right
  have hleftMin : 2 ≤ (encodeList encodeRow code.left).length := by
    rw [encodeList_length]
    omega
  have hcount :
      natBitEncoding.size code.edgeCount =
        (encodeNat code.edgeCount).length := by
    rw [natBitEncoding_size, encodeNat_length]
  rw [rawCodeBitEncoding_size, encodeRawCode_length, hcount]
  omega

/-- The same upper length comparison for certified planar inputs. -/
theorem rawCodeBitEncoding_size_le_encodePlaneInput_length
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    rawCodeBitEncoding.size input.val ≤
      8 * (encodePlaneInput P input).length := by
  exact rawCodeBitEncoding_size_le_encodeRawCode_length input.val

/-- The converse comparison for certified planar inputs. -/
theorem encodePlaneInput_length_le_rawCodeBitEncoding_size
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (encodePlaneInput P input).length ≤
      rawCodeBitEncoding.size input.val := by
  exact encodeRawCode_length_le_rawCodeBitEncoding_size input.val

end Undec.Core.Holant.Statement
