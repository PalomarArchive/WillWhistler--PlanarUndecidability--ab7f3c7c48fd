module

public import Undec.Core.Holant.Statement.EncodingProperties

/-!
# Exact lengths of the statement encodings

These equations expose the bytes contributed by each field and delimiter.
They are the arithmetic interface for later polynomial bit bounds and for
comparison with the integrated Boolean-string encodings.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

theorem encodeBits_length (bits : List Bool) :
    (encodeBits bits).length = bits.length := by
  simp [encodeBits]

theorem encodeNat_length (n : ℕ) :
    (encodeNat n).length = (Computability.encodeNat n).length := by
  simp [encodeNat]

private theorem encodePosNum_length_le_value (n : PosNum) :
    (Computability.encodePosNum n).length ≤ (n : ℕ) := by
  induction n with
  | one => simp [Computability.encodePosNum]
  | bit0 n ih =>
      simp only [Computability.encodePosNum, List.length_cons,
        PosNum.cast_bit0]
      have hn : 1 ≤ (n : ℕ) := PosNum.to_nat_pos n
      omega
  | bit1 n ih =>
      simp only [Computability.encodePosNum, List.length_cons,
        PosNum.cast_bit1]
      omega

/-- The concrete binary natural code has at most `n + 1` bits. -/
theorem encodeNat_length_le_self_add_one (n : ℕ) :
    (encodeNat n).length ≤ n + 1 := by
  rw [encodeNat_length]
  let m : Num := n
  have hm : (m : ℕ) = n := Num.to_of_nat n
  change (Computability.encodeNum m).length ≤ n + 1
  cases h : m with
  | zero =>
      rw [h] at hm
      simp [Computability.encodeNum, h] at *
  | pos p =>
      rw [h] at hm
      change (Computability.encodePosNum p).length ≤ n + 1
      have hp := encodePosNum_length_le_value p
      change (p : ℕ) = n at hm
      omega

theorem encodeBool_length (b : Bool) :
    (encodeBool b).length = 1 := rfl

theorem encodeInt_length (z : ℤ) :
    (encodeInt z).length = 1 + (encodeNat z.natAbs).length := by
  simp [encodeInt]
  omega

theorem encodePair_length {α β : Type}
    (encodeA : α → List Alphabet) (encodeB : β → List Alphabet)
    (pair : α × β) :
    (encodePair encodeA encodeB pair).length =
      3 + (encodeA pair.1).length + (encodeB pair.2).length := by
  simp [encodePair]
  omega

theorem encodeList_length {α : Type}
    (encode : α → List Alphabet) (xs : List α) :
    (encodeList encode xs).length =
      2 + (xs.map (fun x => 1 + (encode x).length)).sum := by
  simp [encodeList, List.length_flatMap]
  omega

theorem encodeList_length_cons {α : Type}
    (encode : α → List Alphabet) (x : α) (xs : List α) :
    (encodeList encode (x :: xs)).length =
      1 + (encode x).length + (encodeList encode xs).length := by
  rw [encodeList_length, encodeList_length]
  simp
  omega

theorem list_length_le_encodeList_length {α : Type}
    (encode : α → List Alphabet) (xs : List α) :
    xs.length ≤ (encodeList encode xs).length := by
  induction xs with
  | nil => simp [encodeList_length]
  | cons x xs ih =>
      rw [encodeList_length_cons]
      simp only [List.length_cons]
      omega

theorem encodeBitPair_length (pair : List Bool × List Bool) :
    (encodeBitPair pair).length =
      3 + pair.1.length + pair.2.length := by
  simp [encodeBitPair, encodePair_length, encodeBits_length]

theorem encodeRat_length (q : ℚ) :
    (encodeRat q).length =
      3 + (encodeInt q.num).length + (encodeNat q.den).length := by
  simp [encodeRat, encodePair_length]

theorem encodeValue_length {d : ℕ} (P : Presentation d) (x : P.K) :
    (encodeValue P x).length =
      2 + ((List.ofFn (P.coordinates x)).map
        (fun q => 1 + (encodeRat q).length)).sum := by
  exact encodeList_length encodeRat _

theorem encodeRow_length {e : ℕ} (row : Row e) :
    (encodeRow row).length =
      3 + (encodeNat row.label).length +
        (encodeList (fun edge : Fin e => encodeNat edge.val) row.ports).length := by
  exact encodePair_length encodeNat
    (encodeList (fun edge : Fin e => encodeNat edge.val)) _

theorem row_portCount_le_encodeRow_length {e : ℕ} (row : Row e) :
    row.ports.length ≤ (encodeRow row).length := by
  rw [encodeRow_length]
  have h := list_length_le_encodeList_length
    (fun edge : Fin e => encodeNat edge.val) row.ports
  omega

theorem sidePorts_length_le_encodedRows {e : ℕ} (rows : List (Row e)) :
    (sidePorts rows).length ≤ (encodeList encodeRow rows).length := by
  induction rows with
  | nil => simp [sidePorts, encodeList_length]
  | cons row rows ih =>
      have hrow := row_portCount_le_encodeRow_length row
      rw [encodeList_length_cons]
      simp only [sidePorts, List.flatMap_cons, List.length_append] at ih ⊢
      omega

theorem sidePorts_length_of_count_one {e : ℕ} (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1) :
    (sidePorts rows).length = e := by
  classical
  have huniv : (sidePorts rows).toFinset =
      (Finset.univ : Finset (Fin e)) := by
    apply Finset.eq_univ_iff_forall.mpr
    intro edge
    rw [List.mem_toFinset]
    apply List.count_pos_iff.mp
    rw [hcount edge]
    omega
  have hsum := List.sum_toFinset_count_eq_length (sidePorts rows)
  rw [huniv] at hsum
  simpa [hcount] using hsum.symm

theorem encodeRawCode_length (code : RawCode) :
    (encodeRawCode code).length =
      4 + (encodeNat code.edgeCount).length +
        (encodeList encodeRow code.left).length +
        (encodeList encodeRow code.right).length := by
  simp [encodeRawCode]
  omega

/-- Incidence-valid inputs list every edge on the left, so their encoded
length controls the actual number of edges. -/
theorem edgeCount_le_encodeRawCode_length {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hcode : code.WellFormed palette) :
    code.edgeCount ≤ (encodeRawCode code).length := by
  have hports := sidePorts_length_of_count_one code.left hcode.2.2.1
  have hleft := sidePorts_length_le_encodedRows code.left
  rw [encodeRawCode_length]
  omega

theorem vertexRows_le_encodeRawCode_length (code : RawCode) :
    code.left.length + code.right.length ≤ (encodeRawCode code).length := by
  have hleft := list_length_le_encodeList_length encodeRow code.left
  have hright := list_length_le_encodeList_length encodeRow code.right
  rw [encodeRawCode_length]
  omega

theorem activeVertexCount_le_encodeRawCode_length (code : RawCode) :
    activeVertexCount code ≤ (encodeRawCode code).length := by
  have hleft := List.length_filter_le
    (fun row : Row code.edgeCount => !row.ports.isEmpty) code.left
  have hright := List.length_filter_le
    (fun row : Row code.edgeCount => !row.ports.isEmpty) code.right
  have hrows := vertexRows_le_encodeRawCode_length code
  unfold activeVertexCount
  omega

theorem encodePlaneInput_length {d : ℕ} (P : Presentation d)
    (input : PlaneInput P) :
    (encodePlaneInput P input).length =
      (encodeRawCode input.val).length := rfl

theorem edgeCount_le_encodePlaneInput_length {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    input.val.edgeCount ≤ (encodePlaneInput P input).length := by
  exact edgeCount_le_encodeRawCode_length P.palette input.val input.property.1

theorem activeVertexCount_le_encodePlaneInput_length {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    activeVertexCount input.val ≤ (encodePlaneInput P input).length :=
  activeVertexCount_le_encodeRawCode_length input.val

theorem edgeAssignment_card (d e : ℕ) :
    Fintype.card (Fin e → Fin d) = d ^ e := by
  simp

/-- At fixed domain size, the number of summands in a valid Holant input is
at most a fixed-base exponential in its serialized input length. -/
theorem edgeAssignment_card_le_input_size {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    Fintype.card (Fin input.val.edgeCount → Fin d) ≤
      (max 1 d) ^ (encodePlaneInput P input).length := by
  rw [edgeAssignment_card]
  calc
    d ^ input.val.edgeCount ≤ (max 1 d) ^ input.val.edgeCount :=
      Nat.pow_le_pow_left (Nat.le_max_right 1 d) _
    _ ≤ (max 1 d) ^ (encodePlaneInput P input).length :=
      Nat.pow_le_pow_right (by omega)
        (edgeCount_le_encodePlaneInput_length P input)

theorem encodeRecoveryInput_length {d : ℕ} (P : Presentation d)
    (input : List Bool × List P.K) :
    (encodeRecoveryInput P input).length =
      3 + input.1.length +
        (encodeList (encodeValue P) input.2).length := by
  simp [encodeRecoveryInput, encodePair_length, encodeBits_length]

end Undec.Core.Holant.Statement
