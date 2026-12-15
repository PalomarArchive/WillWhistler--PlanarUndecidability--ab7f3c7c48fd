module

public import Undec.Core.Holant.Encoding.Table
public import Undec.Core.Holant.Encoding.Product

/-!
# Bit encodings of finite dependent tables

The payload for each finite index is framed as one list element. The
decoder checks the table length and decodes every cell, so this works for
dependent result types and for the empty index set.
-/

@[expose] public section

namespace Undec.Core.Holant

universe u

/-- Decode the framed cells of a finite dependent table. -/
protected def decodeFinitePi {n : ℕ} {α : Fin n → Type u}
    (item : (index : Fin n) → BitEncoding (α index))
    (payloads : List (List Bool)) :
    Option ((index : Fin n) → α index) :=
  if hlength : payloads.length = n then
    if hsome : ∀ index : Fin n,
        ((item index).decode
          (Encoding.Table.entry payloads hlength index)).isSome = true then
      some (fun index =>
        ((item index).decode
          (Encoding.Table.entry payloads hlength index)).get
            (hsome index))
    else none
  else none

open Undec.Core.Holant (decodeFinitePi)

private theorem decodeFinitePi_ofFn {n : ℕ} {α : Fin n → Type u}
    (item : (index : Fin n) → BitEncoding (α index))
    (table : (index : Fin n) → α index) :
    decodeFinitePi item
        (List.ofFn fun index => (item index).encode (table index)) =
      some table := by
  let payloads :=
    List.ofFn fun index => (item index).encode (table index)
  have hlength : payloads.length = n := by simp [payloads]
  have hentry (index : Fin n) :
      Encoding.Table.entry payloads hlength index =
        (item index).encode (table index) := by
    simp [payloads]
  have hsome : ∀ index : Fin n,
      ((item index).decode
        (Encoding.Table.entry payloads hlength index)).isSome = true := by
    intro index
    rw [hentry, (item index).decode_encode]
    rfl
  change decodeFinitePi item payloads = some table
  unfold decodeFinitePi
  rw [dite_eq_left hlength, dite_eq_left hsome]
  congr 1
  funext index
  simp only [hentry, (item index).decode_encode, Option.get_some]

/-- Encode a function on `Fin n`, with an index-dependent encoder for each
cell. This is an effective table encoding, including when `n = 0`. -/
def finitePiBitEncoding {n : ℕ} {α : Fin n → Type u}
    (item : (index : Fin n) → BitEncoding (α index)) :
    BitEncoding ((index : Fin n) → α index) where
  encode table :=
    (listBitEncoding bitstringEncoding).encode
      (List.ofFn fun index => (item index).encode (table index))
  decode bits :=
    match (listBitEncoding bitstringEncoding).decode bits with
    | none => none
    | some payloads => decodeFinitePi item payloads
  decode_encode table := by
    rw [(listBitEncoding bitstringEncoding).decode_encode]
    exact decodeFinitePi_ofFn item table

/-- Every table position contributes at least one separator token, so the
number of positions is bounded by the encoded bit length. -/
theorem finitePiBitEncoding_indexCount_le_size
    {n : ℕ} {α : Fin n → Type u}
    (item : (index : Fin n) → BitEncoding (α index))
    (table : (index : Fin n) → α index) :
    n ≤ (finitePiBitEncoding item).size table := by
  let payloads :=
    List.ofFn fun index => (item index).encode (table index)
  have hlength : payloads.length = n := by simp [payloads]
  have hcount := length_le_listEncodingTokenCount
    bitstringEncoding payloads
  change n ≤ (listBitEncoding bitstringEncoding).size payloads
  rw [listBitEncoding_size]
  omega

/-- The encoded table contains the complete word for each indexed cell. -/
theorem finitePiBitEncoding_entry_size_le
    {n : ℕ} {α : Fin n → Type u}
    (item : (index : Fin n) → BitEncoding (α index))
    (table : (index : Fin n) → α index) (index : Fin n) :
    (item index).size (table index) ≤
      (finitePiBitEncoding item).size table := by
  have hmem : (item index).encode (table index) ∈
      List.ofFn (fun i => (item i).encode (table i)) :=
    List.mem_ofFn.mpr ⟨index, rfl⟩
  have h := elementSize_le_listBitEncodingSize
    bitstringEncoding hmem
  change ((item index).encode (table index)).length ≤
    (listBitEncoding bitstringEncoding).size
      (List.ofFn fun i => (item i).encode (table i))
  simpa only [bitstringEncoding_size] using h

/-- If each table entry has at most `bound` bits, the complete framed
table has at most `2 * (n * (bound + 1) + 1)` bits. -/
theorem finitePiBitEncoding_size_le {n : ℕ} {α : Fin n → Type u}
    (item : (index : Fin n) → BitEncoding (α index))
    (table : (index : Fin n) → α index) (bound : ℕ)
    (hbound : ∀ index, (item index).size (table index) ≤ bound) :
    (finitePiBitEncoding item).size table ≤
      2 * (n * (bound + 1) + 1) := by
  change (listBitEncoding bitstringEncoding).size
    (List.ofFn fun index => (item index).encode (table index)) ≤ _
  apply (listBitEncoding_size_le bitstringEncoding _ bound ?_).trans_eq
    (by simp)
  rw [List.forall_mem_ofFn_iff]
  intro index
  simpa [BitEncoding.size] using hbound index

end Undec.Core.Holant
