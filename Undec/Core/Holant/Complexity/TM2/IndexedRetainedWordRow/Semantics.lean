module

public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow.Semantics
public import Undec.Core.Holant.Encoding.Natural
public import Mathlib.Data.List.Indexes

/-!
# Indexed retained-value row-map semantics

This module isolates the machine-independent contract for the indexed
variant of `TM2RetainedWordRow`.  A value under an arbitrary Boolean
encoding is retained while a canonically framed row is traversed.  The
client receives the retained value, the zero-based physical frame index,
and the current entry:

```lean
Retained × (ℕ × Entry) → Result.
```

The index is determined only by the number of list frames already consumed.
No decoded field controls the traversal.  The auxiliary `mapWordsFrom`
operation exposes an arbitrary starting offset for the recursive machine
proof; the public operation starts at zero and agrees definitionally with
`List.mapIdx`.

The representation argument factors through an explicitly indexed row.
This makes the extra binary counter overhead independently auditable and
lets the existing retained-row output-size theorem handle the client
results.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow

variable {Retained Entry Result : Type*}

/-- Public input encoding: one retained value followed by one framed row. -/
abbrev inputEncoding
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry) :
    BitEncoding (Retained × List Entry) :=
  TM2RetainedWordRow.inputEncoding
    retainedEncoding entryEncoding

/-- Public output encoding for the transformed row. -/
abbrev outputEncoding
    (resultEncoding : BitEncoding Result) :
    BitEncoding (List Result) :=
  TM2RetainedWordRow.outputEncoding resultEncoding

/-- Encoding consumed by one indexed client invocation.  The nesting order
matches the physical word assembled by the host: retained frame, index
frame, then the entry payload. -/
abbrev entryInputEncoding
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry) :
    BitEncoding (Retained × (ℕ × Entry)) :=
  prodBitEncoding retainedEncoding
    (prodBitEncoding natBitEncoding entryEncoding)

/-- Canonical encoding of an index/entry pair. -/
abbrev indexedEntryEncoding
    (entryEncoding : BitEncoding Entry) :
    BitEncoding (ℕ × Entry) :=
  prodBitEncoding natBitEncoding entryEncoding

/-- Attach consecutive physical indices beginning at `offset`. -/
def indexedEntriesFrom
    (offset : ℕ) (entries : List Entry) :
    List (ℕ × Entry) :=
  (entries.zipIdx offset).map fun entryAndIndex =>
    (entryAndIndex.2, entryAndIndex.1)

/-- Attach zero-based physical indices to a complete row. -/
def indexedEntries
    (entries : List Entry) :
    List (ℕ × Entry) :=
  indexedEntriesFrom 0 entries

/-- Retain the first component and attach zero-based indices to the row. -/
def indexRow
    (words : Retained × List Entry) :
    Retained × List (ℕ × Entry) :=
  (words.1, indexedEntries words.2)

/-- Indexed pointwise mapping from an arbitrary starting offset. -/
def mapWordsFrom
    (transform : Retained × (ℕ × Entry) → Result)
    (retained : Retained)
    (offset : ℕ)
    (entries : List Entry) :
    List Result :=
  TM2RetainedWordRow.mapWords transform
    (retained, indexedEntriesFrom offset entries)

/-- Public zero-based indexed retained-row map. -/
def mapWords
    (transform : Retained × (ℕ × Entry) → Result)
    (words : Retained × List Entry) :
    List Result :=
  TM2RetainedWordRow.mapWords transform (indexRow words)

@[simp]
theorem indexedEntriesFrom_nil
    (offset : ℕ) :
    indexedEntriesFrom (Entry := Entry) offset [] = [] :=
  rfl

@[simp]
theorem indexedEntriesFrom_cons
    (offset : ℕ) (entry : Entry) (entries : List Entry) :
    indexedEntriesFrom offset (entry :: entries) =
      (offset, entry) ::
        indexedEntriesFrom (offset + 1) entries := by
  simp [indexedEntriesFrom, List.zipIdx_cons]

@[simp]
theorem indexedEntries_length
    (entries : List Entry) :
    (indexedEntries entries).length = entries.length := by
  simp [indexedEntries, indexedEntriesFrom]

@[simp]
theorem mapWordsFrom_nil
    (transform : Retained × (ℕ × Entry) → Result)
    (retained : Retained)
    (offset : ℕ) :
    mapWordsFrom transform retained offset [] = [] :=
  rfl

@[simp]
theorem mapWordsFrom_cons
    (transform : Retained × (ℕ × Entry) → Result)
    (retained : Retained)
    (offset : ℕ)
    (entry : Entry)
    (entries : List Entry) :
    mapWordsFrom transform retained offset
        (entry :: entries) =
      transform (retained, (offset, entry)) ::
        mapWordsFrom transform retained
          (offset + 1) entries := by
  simp [mapWordsFrom, TM2RetainedWordRow.mapWords]

/-- The public semantic operation is literally `List.mapIdx` with the
retained value threaded into every call. -/
theorem mapWords_eq_mapIdx
    (transform : Retained × (ℕ × Entry) → Result)
    (retained : Retained)
    (entries : List Entry) :
    mapWords transform (retained, entries) =
      entries.mapIdx fun index entry =>
        transform (retained, (index, entry)) := by
  rw [List.mapIdx_eq_zipIdx_map]
  simp [mapWords, indexRow,
    TM2RetainedWordRow.mapWords,
    indexedEntries, indexedEntriesFrom]

/-- The number of indexed calls is the number of physical input frames. -/
@[simp]
theorem mapWords_length
    (transform : Retained × (ℕ × Entry) → Result)
    (words : Retained × List Entry) :
    (mapWords transform words).length = words.2.length := by
  rcases words with ⟨retained, entries⟩
  simp [mapWords_eq_mapIdx]

/-! ## Representation growth of the explicit indexing pass -/

/-- The retained payload is physically bounded by the complete public
input. -/
theorem retainedSize_le_inputSize
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (retained : Retained)
    (entries : List Entry) :
    retainedEncoding.size retained ≤
      (inputEncoding retainedEncoding
        entryEncoding).size (retained, entries) := by
  simp [inputEncoding, prodBitEncoding_size]
  omega

/-- Every occurring entry payload is physically bounded by the complete
public input. -/
theorem entrySize_le_inputSize
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    (hentry : entry ∈ entries) :
    entryEncoding.size entry ≤
      (inputEncoding retainedEncoding
        entryEncoding).size (retained, entries) := by
  have helement :=
    elementSize_le_listBitEncodingSize
      entryEncoding hentry
  have hlist :
      (listBitEncoding entryEncoding).size entries ≤
        (inputEncoding retainedEncoding
          entryEncoding).size (retained, entries) := by
    simp [inputEncoding, prodBitEncoding_size]
  exact helement.trans hlist

/-- Every index attached to a physical frame has binary length at most the
complete public input length. -/
theorem indexSize_le_inputSize
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (retained : Retained)
    (entries : List Entry)
    {index : ℕ}
    (hindex : index < entries.length) :
    natBitEncoding.size index ≤
      (inputEncoding retainedEncoding
        entryEncoding).size (retained, entries) := by
  have hbinary : natBitEncoding.size index ≤ index := by
    rw [natBitEncoding_size_eq_natSize]
    exact natSize_le_self index
  have hlength :=
    TM2RetainedWordRow.rowLength_le_inputSize
      retainedEncoding entryEncoding retained entries
  exact hbinary.trans
    ((Nat.le_of_lt hindex).trans hlength)

/-- One indexed client word is at most an affine multiple of the complete
public row input. -/
theorem entryInputSize_le
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    {index : ℕ}
    (hentry : entry ∈ entries)
    (hindex : index < entries.length) :
    (entryInputEncoding retainedEncoding
      entryEncoding).size
        (retained, (index, entry)) ≤
      5 *
        ((inputEncoding retainedEncoding
            entryEncoding).size
          (retained, entries) + 1) := by
  let inputSize :=
    (inputEncoding retainedEncoding
      entryEncoding).size (retained, entries)
  have hretained :=
    retainedSize_le_inputSize retainedEncoding
      entryEncoding retained entries
  have hentrySize :=
    entrySize_le_inputSize retainedEncoding
      entryEncoding retained hentry
  have hindexSize :=
    indexSize_le_inputSize retainedEncoding
      entryEncoding retained entries hindex
  change retainedEncoding.size retained ≤ inputSize at hretained
  change entryEncoding.size entry ≤ inputSize at hentrySize
  change natBitEncoding.size index ≤ inputSize at hindexSize
  have hgoal :
      2 * retainedEncoding.size retained + 1 +
          (2 * natBitEncoding.size index + 1 +
            entryEncoding.size entry) ≤
        5 * (inputSize + 1) := by
    omega
  simpa only [entryInputEncoding,
    prodBitEncoding_size, inputSize] using hgoal

/-- Every index/entry pair in the explicit indexed row has size at most
`3(X+1)`, where `X` is the complete original input length. -/
theorem indexedEntrySize_le
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (retained : Retained)
    (entries : List Entry)
    {indexedEntry : ℕ × Entry}
    (hindexed :
      indexedEntry ∈ indexedEntries entries) :
    (indexedEntryEncoding entryEncoding).size indexedEntry ≤
      3 *
        ((inputEncoding retainedEncoding
            entryEncoding).size
          (retained, entries) + 1) := by
  rcases indexedEntry with ⟨index, entry⟩
  simp only [indexedEntries, indexedEntriesFrom,
    List.mem_map] at hindexed
  rcases hindexed with
    ⟨⟨sourceEntry, sourceIndex⟩, hzip, heq⟩
  have hsourceIndex : sourceIndex = index := by
    simpa using congrArg Prod.fst heq
  have hsourceEntry : sourceEntry = entry := by
    simpa using congrArg Prod.snd heq
  subst index
  subst entry
  have hzipFacts := List.mem_zipIdx hzip
  have hindex : sourceIndex < entries.length := by
    simpa using hzipFacts.2.1
  have hentry : sourceEntry ∈ entries := by
    rw [hzipFacts.2.2]
    exact List.getElem_mem (by omega)
  have hentrySize :=
    entrySize_le_inputSize retainedEncoding
      entryEncoding retained hentry
  have hindexSize :=
    indexSize_le_inputSize retainedEncoding
      entryEncoding retained entries hindex
  let inputSize :=
    (inputEncoding retainedEncoding
      entryEncoding).size (retained, entries)
  change entryEncoding.size sourceEntry ≤ inputSize at hentrySize
  change natBitEncoding.size sourceIndex ≤ inputSize at hindexSize
  have hgoal :
      2 * natBitEncoding.size sourceIndex + 1 +
          entryEncoding.size sourceEntry ≤
        3 * (inputSize + 1) := by
    omega
  simpa only [indexedEntryEncoding,
    prodBitEncoding_size, inputSize] using hgoal

/-- Adding all physical indices increases the complete retained-row
encoding by at most a fixed quadratic. -/
theorem indexRow_size_le
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (retained : Retained)
    (entries : List Entry) :
    (TM2RetainedWordRow.inputEncoding retainedEncoding
        (indexedEntryEncoding entryEncoding)).size
        (indexRow (retained, entries)) ≤
      12 *
        ((inputEncoding retainedEncoding
            entryEncoding).size
          (retained, entries) + 1) ^ 2 := by
  let inputSize :=
    (inputEncoding retainedEncoding
      entryEncoding).size (retained, entries)
  let base := inputSize + 1
  have hretained :=
    retainedSize_le_inputSize retainedEncoding
      entryEncoding retained entries
  have hlength :=
    TM2RetainedWordRow.rowLength_le_inputSize
      retainedEncoding entryEncoding retained entries
  have helements :
      ∀ value ∈ indexedEntries entries,
        (indexedEntryEncoding entryEncoding).size value ≤
          3 * base := by
    intro value hvalue
    simpa [inputSize, base] using
      indexedEntrySize_le retainedEncoding entryEncoding
        retained entries hvalue
  have hlist :=
    listBitEncoding_size_le
      (indexedEntryEncoding entryEncoding)
      (indexedEntries entries) (3 * base) helements
  have hindexedLength :
      (indexedEntries entries).length =
        entries.length :=
    indexedEntries_length entries
  rw [hindexedLength] at hlist
  change retainedEncoding.size retained ≤ inputSize at hretained
  change entries.length ≤ inputSize at hlength
  have hbase : 1 ≤ base := by
    simp [base]
  have hlist' :
      (listBitEncoding
          (indexedEntryEncoding entryEncoding)).size
          (indexedEntries entries) ≤
        2 * (inputSize * (3 * base + 1) + 1) := by
    exact hlist.trans
      (Nat.mul_le_mul_left 2
        (Nat.add_le_add_right
          (Nat.mul_le_mul_right (3 * base + 1)
            hlength)
          1))
  have hcoarse :
      2 * retainedEncoding.size retained + 1 +
          (listBitEncoding
            (indexedEntryEncoding entryEncoding)).size
            (indexedEntries entries) ≤
        (2 * inputSize + 1) +
          2 * (inputSize * (3 * base + 1) + 1) :=
    Nat.add_le_add
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 hretained) 1)
      hlist'
  have hinputBase : inputSize ≤ base := by
    simp [base]
  have hfactor :
      3 * base + 1 ≤ 4 * base := by
    omega
  have hproduct :
      inputSize * (3 * base + 1) ≤
        4 * base ^ 2 := by
    calc
      inputSize * (3 * base + 1) ≤
          base * (4 * base) :=
        Nat.mul_le_mul hinputBase hfactor
      _ = 4 * base ^ 2 := by
        simp [pow_two]
        ac_rfl
  have hlinear :
      2 * inputSize + 1 ≤ 2 * base := by
    simp only [base]
    omega
  have hbaseSquare : base ≤ base ^ 2 := by
    calc
      base = base * 1 := by simp
      _ ≤ base * base :=
        Nat.mul_le_mul_left base hbase
      _ = base ^ 2 := by simp [pow_two]
  have htail :
      2 * base + 2 ≤ 4 * base ^ 2 := by
    have htwo : 2 ≤ 2 * base := by
      simpa using Nat.mul_le_mul_left 2 hbase
    calc
      2 * base + 2 ≤ 4 * base := by omega
      _ ≤ 4 * (base ^ 2) :=
        Nat.mul_le_mul_left 4 hbaseSquare
      _ = 4 * base ^ 2 := by rfl
  have hnumeric :
      (2 * inputSize + 1) +
          2 * (inputSize * (3 * base + 1) + 1) ≤
        12 * base ^ 2 := by
    calc
      (2 * inputSize + 1) +
            2 * (inputSize * (3 * base + 1) + 1) ≤
          2 * base +
            2 * (4 * base ^ 2 + 1) :=
        Nat.add_le_add hlinear
          (Nat.mul_le_mul_left 2
            (Nat.add_le_add_right hproduct 1))
      _ = 8 * base ^ 2 + (2 * base + 2) := by
        omega
      _ ≤ 8 * base ^ 2 + 4 * base ^ 2 :=
        Nat.add_le_add_left htail _
      _ = 12 * base ^ 2 := by omega
  have hgoal :
      2 * retainedEncoding.size retained + 1 +
          (listBitEncoding
            (indexedEntryEncoding entryEncoding)).size
            (indexedEntries entries) ≤
        12 * base ^ 2 :=
    hcoarse.trans hnumeric
  simpa only [indexRow,
    TM2RetainedWordRow.inputEncoding,
    prodBitEncoding_size, inputSize, base] using hgoal

/-- The explicit indexing pass has quadratic representation growth. -/
theorem indexRow_polynomialOutputSize
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry) :
    PolynomialOutputSize
      (inputEncoding retainedEncoding entryEncoding)
      (TM2RetainedWordRow.inputEncoding retainedEncoding
        (indexedEntryEncoding entryEncoding))
      indexRow :=
  ⟨12, 2, fun words => by
    rcases words with ⟨retained, entries⟩
    exact
      indexRow_size_le retainedEncoding entryEncoding
        retained entries⟩

/-- A polynomial output bound for the indexed client lifts to the complete
order-preserving indexed row map. -/
theorem mapWords_polynomialOutputSize
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (resultEncoding : BitEncoding Result)
    (transform : Retained × (ℕ × Entry) → Result)
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding transform) :
    PolynomialOutputSize
      (inputEncoding retainedEncoding entryEncoding)
      (outputEncoding resultEncoding)
      (mapWords transform) := by
  have hindexed :=
    TM2RetainedWordRow.mapWords_polynomialOutputSize
      retainedEncoding
      (indexedEntryEncoding entryEncoding)
      resultEncoding transform htransform
  change
    PolynomialOutputSize
      (inputEncoding retainedEncoding entryEncoding)
      (outputEncoding resultEncoding)
      (fun words =>
        TM2RetainedWordRow.mapWords transform
          (indexRow words))
  exact
    hindexed.comp
      (indexRow_polynomialOutputSize
        retainedEncoding entryEncoding)

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
