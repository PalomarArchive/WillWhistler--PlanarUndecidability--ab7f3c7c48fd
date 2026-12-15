module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Run

/-!
# Polynomial bounds for the indexed retained-row host

Let `X` be the complete public input length.  Every client invocation has
length at most `5(X+1)`: the retained payload, current entry, and canonical
binary physical index are all bounded by the physically stored input.  With
`Q` an explicit client-output majorant, one row entry fits

```text
clientTime(5(X+1)) + 2 Q(5(X+1)) + 16(X+1).
```

There is exactly one such phase per physical frame, hence at most `X`
phases.  Initial parsing and final destruction of the retained word and
counter fit another `6(X+1)`.  This module records the resulting composed
polynomial without using any decoded numeric field as a loop bound.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow

noncomputable section

variable {Retained Entry Result : Type}
variable {retainedEncoding : BitEncoding Retained}
variable {entryEncoding : BitEncoding Entry}
variable {resultEncoding : BitEncoding Result}
variable {transform :
  Retained × (ℕ × Entry) → Result}

variable (witness :
  EntryWitness retainedEncoding entryEncoding
    resultEncoding transform)

/-- Common affine envelope for every indexed client input word. -/
noncomputable def clientInputPolynomial :
    Polynomial ℕ :=
  Polynomial.C 5 * (Polynomial.X + 1)

@[simp]
theorem clientInputPolynomial_eval
    (inputSize : ℕ) :
    clientInputPolynomial.eval inputSize =
      5 * (inputSize + 1) := by
  simp [clientInputPolynomial]

/-- Concrete polynomial used by the reverse-emitting indexed host. -/
noncomputable def reverseTimePolynomial
    (outputBound : Polynomial ℕ) :
    Polynomial ℕ :=
  Polynomial.X *
      (witness.time.comp clientInputPolynomial +
        Polynomial.C 2 *
          outputBound.comp clientInputPolynomial +
        Polynomial.C 16 *
          (Polynomial.X + 1)) +
    Polynomial.C 6 *
      (Polynomial.X + 1)

@[simp]
theorem reverseTimePolynomial_eval
    (outputBound : Polynomial ℕ)
    (inputSize : ℕ) :
    (reverseTimePolynomial witness outputBound).eval
        inputSize =
      inputSize *
          (witness.time.eval (5 * (inputSize + 1)) +
            2 * outputBound.eval (5 * (inputSize + 1)) +
            16 * (inputSize + 1)) +
        6 * (inputSize + 1) := by
  simp [reverseTimePolynomial]

/-! ## Uniform one-call bounds -/

/-- The client's declared time for an occurring indexed entry is bounded
by its time polynomial at the common affine envelope. -/
theorem clientTime_le_inputSize
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    {index : ℕ}
    (hentry : entry ∈ entries)
    (hindex : index < entries.length) :
    clientTime witness retained index entry ≤
      witness.time.eval
        (5 *
          ((inputEncoding retainedEncoding
              entryEncoding).size
            (retained, entries) + 1)) := by
  have hcall :=
    entryInputSize_le retainedEncoding entryEncoding
      retained hentry hindex
  have hmono :=
    polynomial_eval_mono witness.time hcall
  simpa [clientTime, BitEncoding.size] using hmono

/-- An explicit client-output polynomial is evaluated at the same common
affine envelope. -/
theorem clientOutputLength_le_inputSize
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ words,
        resultEncoding.size
            (transform words) ≤
          outputBound.eval
            ((entryInputEncoding retainedEncoding
                entryEncoding).size words))
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    {index : ℕ}
    (hentry : entry ∈ entries)
    (hindex : index < entries.length) :
    resultEncoding.size
        (transform (retained, (index, entry))) ≤
      outputBound.eval
        (5 *
          ((inputEncoding retainedEncoding
              entryEncoding).size
            (retained, entries) + 1)) := by
  have hcall :=
    entryInputSize_le retainedEncoding entryEncoding
      retained hentry hindex
  have hmono :=
    polynomial_eval_mono outputBound hcall
  exact
    (houtput (retained, (index, entry))).trans hmono

/-- Canonical counter increment is linear in the complete public input. -/
theorem incrementTime_encodeNat_le_inputSize
    (retained : Retained)
    (entries : List Entry)
    {index : ℕ}
    (hindex : index < entries.length) :
    incrementTime (natBitEncoding.encode index) ≤
      2 *
        ((inputEncoding retainedEncoding
            entryEncoding).size
          (retained, entries) + 1) := by
  let inputSize :=
    (inputEncoding retainedEncoding
      entryEncoding).size (retained, entries)
  have hphysical :=
    incrementTime_le (natBitEncoding.encode index)
  have hindexSize :=
    indexSize_le_inputSize retainedEncoding
      entryEncoding retained entries hindex
  change
    (natBitEncoding.encode index).length ≤
      inputSize at hindexSize
  change
    incrementTime (natBitEncoding.encode index) ≤
      2 * (inputSize + 1)
  exact hphysical.trans (by omega)

/-- One complete entry phase fits the uniform public-input envelope. -/
theorem entryTime_le_inputSize
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ words,
        resultEncoding.size
            (transform words) ≤
          outputBound.eval
            ((entryInputEncoding retainedEncoding
                entryEncoding).size words))
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    {index : ℕ}
    (hentry : entry ∈ entries)
    (hindex : index < entries.length) :
    entryTime witness retained index entry ≤
      witness.time.eval
          (5 *
            ((inputEncoding retainedEncoding
                entryEncoding).size
              (retained, entries) + 1)) +
        2 * outputBound.eval
          (5 *
            ((inputEncoding retainedEncoding
                entryEncoding).size
              (retained, entries) + 1)) +
        16 *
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
  have hclient :=
    clientTime_le_inputSize
      (retainedEncoding := retainedEncoding)
      (entryEncoding := entryEncoding)
      witness retained hentry hindex
  have hresult :=
    clientOutputLength_le_inputSize
      (retainedEncoding := retainedEncoding)
      (entryEncoding := entryEncoding)
      (resultEncoding := resultEncoding)
      outputBound houtput retained hentry hindex
  have hincrement :=
    incrementTime_encodeNat_le_inputSize
      (retainedEncoding := retainedEncoding)
      (entryEncoding := entryEncoding)
      retained entries hindex
  change retainedEncoding.size retained ≤ inputSize at hretained
  change entryEncoding.size entry ≤ inputSize at hentrySize
  change natBitEncoding.size index ≤ inputSize at hindexSize
  have hentryBits := hentrySize
  change
    (entryEncoding.encode entry).length ≤ inputSize
      at hentryBits
  change
    clientTime witness retained index entry ≤
      witness.time.eval (5 * (inputSize + 1)) at hclient
  change
    resultEncoding.size
        (transform (retained, (index, entry))) ≤
      outputBound.eval (5 * (inputSize + 1)) at hresult
  change
    incrementTime (natBitEncoding.encode index) ≤
      2 * (inputSize + 1) at hincrement
  change
    entryTime witness retained index entry ≤
      witness.time.eval (5 * (inputSize + 1)) +
        2 * outputBound.eval (5 * (inputSize + 1)) +
        16 * (inputSize + 1)
  unfold entryTime
  rw [TM2FramedList.payloadFrame_length]
  omega

/-! ## Physical row aggregation -/

/-- Auxiliary aggregation over a physical suffix.  `remaining` is tracked
only through membership in and an index interval within `allEntries`. -/
theorem rowScanTime_le_aux
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ words,
        resultEncoding.size
            (transform words) ≤
          outputBound.eval
            ((entryInputEncoding retainedEncoding
                entryEncoding).size words))
    (retained : Retained)
    (allEntries : List Entry)
    (offset : ℕ)
    (remaining : List Entry)
    (hmem :
      ∀ entry ∈ remaining, entry ∈ allEntries)
    (hrange :
      offset + remaining.length ≤ allEntries.length) :
    rowScanTime witness retained offset remaining ≤
      remaining.length *
        (witness.time.eval
            (5 *
              ((inputEncoding retainedEncoding
                  entryEncoding).size
                (retained, allEntries) + 1)) +
          2 * outputBound.eval
            (5 *
              ((inputEncoding retainedEncoding
                  entryEncoding).size
                (retained, allEntries) + 1)) +
          16 *
            ((inputEncoding retainedEncoding
                entryEncoding).size
              (retained, allEntries) + 1)) := by
  let bound :=
    witness.time.eval
        (5 *
          ((inputEncoding retainedEncoding
              entryEncoding).size
            (retained, allEntries) + 1)) +
      2 * outputBound.eval
        (5 *
          ((inputEncoding retainedEncoding
              entryEncoding).size
            (retained, allEntries) + 1)) +
      16 *
        ((inputEncoding retainedEncoding
            entryEncoding).size
          (retained, allEntries) + 1)
  induction remaining generalizing offset with
  | nil =>
      simp [rowScanTime]
  | cons entry remaining induction =>
      have hentry : entry ∈ allEntries :=
        hmem entry (by simp)
      have hindex : offset < allEntries.length := by
        simp only [List.length_cons] at hrange
        omega
      have hhead :=
        entryTime_le_inputSize witness
          outputBound houtput retained hentry hindex
      change
        entryTime witness retained offset entry ≤ bound
          at hhead
      have htailMem :
          ∀ value ∈ remaining, value ∈ allEntries := by
        intro value hvalue
        exact hmem value (by simp [hvalue])
      have htailRange :
          (offset + 1) + remaining.length ≤
            allEntries.length := by
        simp only [List.length_cons] at hrange
        omega
      have htail :=
        induction (offset + 1) htailMem htailRange
      change
        rowScanTime witness retained (offset + 1)
            remaining ≤
          remaining.length * bound at htail
      simp only [rowScanTime, List.length_cons]
      calc
        rowScanTime witness retained (offset + 1)
              remaining +
            entryTime witness retained offset entry
            ≤ remaining.length * bound + bound :=
          Nat.add_le_add htail hhead
        _ = (remaining.length + 1) * bound := by
          rw [Nat.add_mul, one_mul]
        _ = remaining.length.succ * bound := by
          rfl

/-- The complete zero-based recursive row scan is polynomial in the single
public input length. -/
theorem rowScanTime_le
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ words,
        resultEncoding.size
            (transform words) ≤
          outputBound.eval
            ((entryInputEncoding retainedEncoding
                entryEncoding).size words))
    (retained : Retained)
    (entries : List Entry) :
    rowScanTime witness retained 0 entries ≤
      (inputEncoding retainedEncoding
        entryEncoding).size (retained, entries) *
        (witness.time.eval
            (5 *
              ((inputEncoding retainedEncoding
                  entryEncoding).size
                (retained, entries) + 1)) +
          2 * outputBound.eval
            (5 *
              ((inputEncoding retainedEncoding
                  entryEncoding).size
                (retained, entries) + 1)) +
          16 *
            ((inputEncoding retainedEncoding
                entryEncoding).size
              (retained, entries) + 1)) := by
  let bound :=
    witness.time.eval
        (5 *
          ((inputEncoding retainedEncoding
              entryEncoding).size
            (retained, entries) + 1)) +
      2 * outputBound.eval
        (5 *
          ((inputEncoding retainedEncoding
              entryEncoding).size
            (retained, entries) + 1)) +
      16 *
        ((inputEncoding retainedEncoding
            entryEncoding).size
          (retained, entries) + 1)
  have hscan :=
    rowScanTime_le_aux witness outputBound houtput
      retained entries 0 entries
      (fun _ hentry => hentry)
      (by simp)
  change
    rowScanTime witness retained 0 entries ≤
      entries.length * bound at hscan
  have hlength :=
    TM2RetainedWordRow.rowLength_le_inputSize
      retainedEncoding entryEncoding retained entries
  exact hscan.trans
    (Nat.mul_le_mul_right bound hlength)

/-! ## Whole-machine and representation bounds -/

/-- The complete reverse-emitting host fits its declared polynomial. -/
theorem reverseRowTime_le
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ words,
        resultEncoding.size
            (transform words) ≤
          outputBound.eval
            ((entryInputEncoding retainedEncoding
                entryEncoding).size words))
    (retained : Retained)
    (entries : List Entry) :
    reverseRowTime witness retained entries ≤
      (reverseTimePolynomial witness outputBound).eval
        ((inputEncoding retainedEncoding
            entryEncoding).size
          (retained, entries)) := by
  let inputSize :=
    (inputEncoding retainedEncoding
      entryEncoding).size (retained, entries)
  have hscan :=
    rowScanTime_le witness outputBound houtput
      retained entries
  have hretained :=
    retainedSize_le_inputSize retainedEncoding
      entryEncoding retained entries
  have hlength :=
    TM2RetainedWordRow.rowLength_le_inputSize
      retainedEncoding entryEncoding retained entries
  have hcounter :
      natBitEncoding.size entries.length ≤ inputSize := by
    have hbinary : natBitEncoding.size entries.length ≤
        entries.length := by
      rw [natBitEncoding_size_eq_natSize]
      exact natSize_le_self entries.length
    exact hbinary.trans hlength
  change
    rowScanTime witness retained 0 entries ≤
      inputSize *
        (witness.time.eval (5 * (inputSize + 1)) +
          2 * outputBound.eval (5 * (inputSize + 1)) +
          16 * (inputSize + 1)) at hscan
  change retainedEncoding.size retained ≤ inputSize at hretained
  change
    reverseRowTime witness retained entries ≤
      (reverseTimePolynomial
        witness outputBound).eval inputSize
  rw [reverseTimePolynomial_eval]
  unfold reverseRowTime
  omega

/-- Reversal preserves the indexed semantic map's representation bound. -/
theorem reverseMapWords_polynomialOutputSize
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding transform) :
    PolynomialOutputSize
      (inputEncoding retainedEncoding entryEncoding)
      (outputEncoding resultEncoding)
      (reverseMapWords transform) := by
  apply
    (mapWords_polynomialOutputSize
      retainedEncoding entryEncoding
      resultEncoding transform htransform).monoOutput
  intro words
  simpa [reverseMapWords, outputEncoding] using
    (le_of_eq
      (listBitEncoding_size_reverse
        resultEncoding
        (mapWords transform words)))

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
