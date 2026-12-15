module

public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Encoding.List
public import Undec.Core.Holant.Encoding.Product

/-!
# Retained-value row-map semantics and representation growth

This module isolates the machine-independent contract for a recurring
standard-bit operation.  One value under an arbitrary Boolean encoding is
retained while a framed row under an arbitrary entry encoding is traversed,
and a two-input operation is applied to the retained value and each row
entry.  Results may use a third arbitrary Boolean encoding.

The contract is deliberately generic in the entry operation.  Binary
addition, flag shifting, and attachment shifting can therefore share one
framing host without sharing their mathematical semantics.  This file
proves the representation facts needed by that host:

* every per-entry product word fits inside the complete row input;
* the physical row length fits inside the complete row input; and
* a polynomial output bound for the entry operation lifts uniformly to the
  complete order-preserving row map.

No Turing-machine syntax is imported here.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2RetainedWordRow

variable {Retained Entry Result : Type*}

/-- Public input encoding: one retained value followed by one framed row
of encoded entries. -/
abbrev inputEncoding
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry) :
    BitEncoding (Retained × List Entry) :=
  prodBitEncoding retainedEncoding
    (listBitEncoding entryEncoding)

/-- Public output encoding for the transformed row. -/
abbrev outputEncoding
    (resultEncoding : BitEncoding Result) :
    BitEncoding (List Result) :=
  listBitEncoding resultEncoding

/-- Encoding used by each invocation of the retained-value/entry
operation. -/
abbrev entryInputEncoding
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry) :
    BitEncoding (Retained × Entry) :=
  prodBitEncoding retainedEncoding entryEncoding

/-- Apply one two-input operation pointwise while retaining the first
value. -/
def mapWords
    (transform :
      Retained × Entry → Result)
    (words : Retained × List Entry) :
    List Result :=
  words.2.map fun entry =>
    transform (words.1, entry)

/-- Every retained-value/entry pair used during the traversal fits inside
the complete retained-value row input. -/
theorem entryPairSize_le_inputSize
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    (hentry : entry ∈ entries) :
    (entryInputEncoding retainedEncoding
      entryEncoding).size
        (retained, entry) ≤
      (inputEncoding retainedEncoding
        entryEncoding).size
        (retained, entries) := by
  have helement :=
    elementSize_le_listBitEncodingSize
      entryEncoding hentry
  simp only [entryInputEncoding, inputEncoding,
    prodBitEncoding_size] at helement ⊢
  omega

/-- The number of physical row frames is bounded by the complete input
word. -/
theorem rowLength_le_inputSize
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (retained : Retained)
    (entries : List Entry) :
    entries.length ≤
      (inputEncoding retainedEncoding
        entryEncoding).size
        (retained, entries) := by
  have hlength :=
    length_le_listBitEncodingSize
      entryEncoding entries
  simp only [inputEncoding, prodBitEncoding_size] at ⊢
  omega

/-- A uniform monomial entry bound remains valid when measured against the
complete retained-value row input. -/
theorem mappedEntry_size_le_inputSize
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (resultEncoding : BitEncoding Result)
    (transform :
      Retained × Entry → Result)
    (constant exponent : ℕ)
    (htransform :
      ∀ words,
        resultEncoding.size (transform words) ≤
          constant *
            ((entryInputEncoding retainedEncoding
                entryEncoding).size
                words + 1) ^
              exponent)
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    (hentry : entry ∈ entries) :
    resultEncoding.size
        (transform (retained, entry)) ≤
      constant *
        ((inputEncoding retainedEncoding
            entryEncoding).size
            (retained, entries) + 1) ^
          exponent := by
  have hpair :=
    entryPairSize_le_inputSize
      retainedEncoding entryEncoding
      retained hentry
  exact
    (htransform (retained, entry)).trans
      (Nat.mul_le_mul_left constant
        (Nat.pow_le_pow_left
          (Nat.add_le_add_right hpair 1)
          exponent))

/-- Explicit lifted size bound for the complete mapped row.  The extra
power accounts for the number of physical row frames; no semantic
well-formedness assumption is used. -/
theorem mapWords_size_le
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (resultEncoding : BitEncoding Result)
    (transform :
      Retained × Entry → Result)
    (constant exponent : ℕ)
    (htransform :
      ∀ words,
        resultEncoding.size (transform words) ≤
          constant *
            ((entryInputEncoding retainedEncoding
                entryEncoding).size
                words + 1) ^
              exponent)
    (retained : Retained)
    (entries : List Entry) :
    (outputEncoding resultEncoding).size
        (mapWords transform (retained, entries)) ≤
      (2 * (constant + 2)) *
        ((inputEncoding retainedEncoding
            entryEncoding).size
            (retained, entries) + 1) ^
          (exponent + 1) := by
  let inputSize :=
    (inputEncoding retainedEncoding
      entryEncoding).size
      (retained, entries)
  let base := inputSize + 1
  have hbase : 1 ≤ base := by
    simp [base]
  have hbasePower :
      1 ≤ base ^ exponent :=
    Nat.one_le_pow exponent base hbase
  have helements :
      ∀ value ∈ mapWords transform (retained, entries),
        resultEncoding.size value ≤
          constant * base ^ exponent := by
    intro value hvalue
    rcases List.mem_map.mp hvalue with
      ⟨entry, hentry, rfl⟩
    simpa [inputSize, base] using
      mappedEntry_size_le_inputSize
        retainedEncoding entryEncoding resultEncoding
        transform constant exponent htransform
        retained hentry
  have hlist :=
    listBitEncoding_size_le
      resultEncoding
      (mapWords transform (retained, entries))
      (constant * base ^ exponent)
      helements
  have hlength :=
    rowLength_le_inputSize
      retainedEncoding entryEncoding retained entries
  change entries.length ≤ inputSize at hlength
  have hlengthBase :
      entries.length ≤ base := by
    exact hlength.trans (by simp [base])
  have hentryPlus :
      constant * base ^ exponent + 1 ≤
        (constant + 1) * base ^ exponent := by
    calc
      constant * base ^ exponent + 1
          ≤ constant * base ^ exponent +
              base ^ exponent :=
        Nat.add_le_add_left hbasePower _
      _ = (constant + 1) * base ^ exponent := by
        simp [Nat.add_mul]
  have hproduct :
      entries.length *
            (constant * base ^ exponent + 1) ≤
        (constant + 1) *
          base ^ (exponent + 1) := by
    calc
      entries.length *
            (constant * base ^ exponent + 1)
          ≤
        base * ((constant + 1) *
          base ^ exponent) :=
        Nat.mul_le_mul hlengthBase hentryPlus
      _ =
        (constant + 1) *
          base ^ (exponent + 1) := by
        simp [pow_succ]
        ac_rfl
  have hlargePower :
      1 ≤ base ^ (exponent + 1) :=
    Nat.one_le_pow (exponent + 1) base hbase
  have hinside :
      entries.length *
            (constant * base ^ exponent + 1) + 1 ≤
        (constant + 2) *
          base ^ (exponent + 1) := by
    calc
      entries.length *
              (constant * base ^ exponent + 1) + 1
          ≤
        (constant + 1) *
              base ^ (exponent + 1) +
            base ^ (exponent + 1) :=
        Nat.add_le_add hproduct hlargePower
      _ =
        (constant + 2) *
          base ^ (exponent + 1) := by
        simp only [Nat.add_mul, one_mul]
        omega
  have hmappedLength :
      (mapWords transform
        (retained, entries)).length =
          entries.length := by
    simp [mapWords]
  rw [hmappedLength] at hlist
  exact hlist.trans (by
    simpa [inputSize, base, Nat.mul_assoc] using
      (Nat.mul_le_mul_left 2 hinside))

/-- Polynomial representation growth of a retained-value/word operation
lifts to its complete retained-value row map. -/
theorem mapWords_polynomialOutputSize
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (resultEncoding : BitEncoding Result)
    (transform :
      Retained × Entry → Result)
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding
        transform) :
    PolynomialOutputSize
      (inputEncoding retainedEncoding
        entryEncoding)
      (outputEncoding resultEncoding)
      (mapWords transform) := by
  rcases htransform with
    ⟨constant, exponent, htransform⟩
  exact
    ⟨2 * (constant + 2), exponent + 1,
      fun words => by
        rcases words with ⟨retained, entries⟩
        exact
          mapWords_size_le
            retainedEncoding entryEncoding
            resultEncoding transform
            constant exponent htransform
            retained entries⟩

end Undec.Core.Holant.Complexity.TM2RetainedWordRow
