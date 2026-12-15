module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow.Run

/-!
# Polynomial bounds for the generic retained-value row host

The generic client supplies its own time polynomial.  This module accepts
one explicit polynomial majorant for client output length and derives a
single polynomial for the complete reverse-emitting host:

```text
X · (clientTime(X) + 2 outputBound(X) + 9(X+1)) + 5(X+1).
```

Every invocation word, row frame, and iteration count is bounded by the
physical public input length `X`.  No decoded numeric field controls the
loop.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2RetainedWordRow

noncomputable section

variable {Retained Entry Result : Type}
variable {retainedEncoding : BitEncoding Retained}
variable {entryEncoding : BitEncoding Entry}
variable {resultEncoding : BitEncoding Result}
variable {transform :
  Retained × Entry → Result}

variable (witness :
  EntryWitness retainedEncoding entryEncoding
    resultEncoding transform)

/-- Concrete polynomial used by the reverse-emitting generic host. -/
noncomputable def reverseTimePolynomial
    (outputBound : Polynomial ℕ) :
    Polynomial ℕ :=
  Polynomial.X *
      (witness.time +
        Polynomial.C 2 * outputBound +
        Polynomial.C 9 *
          (Polynomial.X + 1)) +
    Polynomial.C 5 *
      (Polynomial.X + 1)

@[simp]
theorem reverseTimePolynomial_eval
    (outputBound : Polynomial ℕ)
    (inputSize : ℕ) :
    (reverseTimePolynomial witness outputBound).eval
        inputSize =
      inputSize *
          (witness.time.eval inputSize +
            2 * outputBound.eval inputSize +
            9 * (inputSize + 1)) +
        5 * (inputSize + 1) := by
  simp [reverseTimePolynomial]

/-- The retained value’s encoded word is physically bounded by the complete
row input. -/
theorem retainedLength_le_inputSize
    (retained : Retained)
    (entries : List Entry) :
    retainedEncoding.size retained ≤
      (inputEncoding retainedEncoding
        entryEncoding).size
        (retained, entries) := by
  simp [inputEncoding, prodBitEncoding_size]
  omega

/-- Every occurring encoded entry is physically bounded by the complete row
input. -/
theorem entryLength_le_inputSize
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    (hentry : entry ∈ entries) :
    entryEncoding.size entry ≤
      (inputEncoding retainedEncoding
        entryEncoding).size
        (retained, entries) := by
  have helement :
      entryEncoding.size entry ≤
        (listBitEncoding entryEncoding).size
          entries := by
    exact
      elementSize_le_listBitEncodingSize
        entryEncoding hentry
  have htotal :
      (listBitEncoding entryEncoding).size
          entries ≤
        (inputEncoding retainedEncoding
          entryEncoding).size
          (retained, entries) := by
    simp [inputEncoding, prodBitEncoding_size]
  exact helement.trans htotal

/-- The client's time on any occurring entry is bounded by evaluation at
the complete public input length. -/
theorem clientTime_le_inputSize
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    (hentry : entry ∈ entries) :
    clientTime witness retained entry ≤
      witness.time.eval
        ((inputEncoding retainedEncoding
            entryEncoding).size
          (retained, entries)) := by
  have hpair :=
    entryPairSize_le_inputSize
      retainedEncoding entryEncoding
      retained hentry
  have hmono :=
    polynomial_eval_mono witness.time hpair
  simpa [clientTime, BitEncoding.size] using hmono

/-- An explicit client-output polynomial may likewise be evaluated at the
complete row input length. -/
theorem clientOutputLength_le_inputSize
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ words,
        resultEncoding.size
            (transform words) ≤
          outputBound.eval
            ((entryInputEncoding retainedEncoding
                entryEncoding).size
              words))
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    (hentry : entry ∈ entries) :
    resultEncoding.size
        (transform (retained, entry)) ≤
      outputBound.eval
        ((inputEncoding retainedEncoding
            entryEncoding).size
          (retained, entries)) := by
  have hpair :=
    entryPairSize_le_inputSize
      retainedEncoding entryEncoding
      retained hentry
  have hmono :=
    polynomial_eval_mono outputBound hpair
  have hraw :=
    houtput (retained, entry)
  exact hraw.trans hmono

/-- One complete entry phase fits the uniform public-input bound used by
the row aggregation. -/
theorem entryTime_le_inputSize
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ words,
        resultEncoding.size
            (transform words) ≤
          outputBound.eval
            ((entryInputEncoding retainedEncoding
                entryEncoding).size
              words))
    (retained : Retained)
    {entry : Entry}
    {entries : List Entry}
    (hentry : entry ∈ entries) :
    entryTime witness retained entry ≤
      witness.time.eval
          ((inputEncoding retainedEncoding
              entryEncoding).size
            (retained, entries)) +
        2 * outputBound.eval
          ((inputEncoding retainedEncoding
              entryEncoding).size
            (retained, entries)) +
        9 *
          ((inputEncoding retainedEncoding
              entryEncoding).size
            (retained, entries) + 1) := by
  have hretained :=
    retainedLength_le_inputSize
      (retainedEncoding := retainedEncoding)
      (entryEncoding := entryEncoding)
      retained entries
  have hentryLength :=
    entryLength_le_inputSize
      (retainedEncoding := retainedEncoding)
      (entryEncoding := entryEncoding)
      retained hentry
  have hclient :=
    clientTime_le_inputSize
      (retainedEncoding := retainedEncoding)
      (entryEncoding := entryEncoding)
      witness retained hentry
  have hresult :=
    clientOutputLength_le_inputSize
      (retainedEncoding := retainedEncoding)
      (entryEncoding := entryEncoding)
      (resultEncoding := resultEncoding)
      outputBound houtput retained hentry
  simp only [BitEncoding.size] at hretained hentryLength hclient hresult
  simp only [entryTime,
    TM2FramedList.payloadFrame_length,
    BitEncoding.size]
  omega

/-- Parameterised aggregation of a uniform entry bound. -/
theorem rowScanTime_le_of_entryBound
    (retained : Retained)
    (entries : List Entry)
    (bound : ℕ)
    (hbound :
      ∀ entry ∈ entries,
        entryTime witness retained entry ≤ bound) :
    rowScanTime witness retained entries ≤
      entries.length * bound := by
  induction entries with
  | nil =>
      simp [rowScanTime]
  | cons entry entries induction =>
      have hhead :=
        hbound entry (by simp)
      have htail :=
        induction (fun value hvalue =>
          hbound value (by simp [hvalue]))
      simp only [rowScanTime, List.length_cons]
      calc
        rowScanTime witness retained entries +
              entryTime witness retained entry
            ≤ entries.length * bound + bound :=
          Nat.add_le_add htail hhead
        _ = (entries.length + 1) * bound := by
          rw [Nat.add_mul, one_mul]
        _ = entries.length.succ * bound := by
          rfl

/-- The complete recursive row scan is polynomial in the single public
input length. -/
theorem rowScanTime_le
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ words,
        resultEncoding.size
            (transform words) ≤
          outputBound.eval
            ((entryInputEncoding retainedEncoding
                entryEncoding).size
              words))
    (retained : Retained)
    (entries : List Entry) :
    rowScanTime witness retained entries ≤
      (inputEncoding retainedEncoding
        entryEncoding).size
          (retained, entries) *
        (witness.time.eval
            ((inputEncoding retainedEncoding
                entryEncoding).size
              (retained, entries)) +
          2 * outputBound.eval
            ((inputEncoding retainedEncoding
                entryEncoding).size
              (retained, entries)) +
          9 *
            ((inputEncoding retainedEncoding
                entryEncoding).size
              (retained, entries) + 1)) := by
  let inputSize :=
    (inputEncoding retainedEncoding
      entryEncoding).size
      (retained, entries)
  let perEntry :=
    witness.time.eval inputSize +
      2 * outputBound.eval inputSize +
      9 * (inputSize + 1)
  have hscan :=
    rowScanTime_le_of_entryBound witness
      retained entries perEntry
      (fun _ hentry => by
        simpa [inputSize, perEntry] using
          entryTime_le_inputSize witness
            outputBound houtput retained hentry)
  have hlength :=
    rowLength_le_inputSize
      retainedEncoding entryEncoding
      retained entries
  change entries.length ≤ inputSize at hlength
  exact hscan.trans
    (Nat.mul_le_mul_right perEntry hlength)

/-- The complete reverse-emitting host fits its declared polynomial. -/
theorem reverseRowTime_le
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ words,
        resultEncoding.size
            (transform words) ≤
          outputBound.eval
            ((entryInputEncoding retainedEncoding
                entryEncoding).size
              words))
    (retained : Retained)
    (entries : List Entry) :
    reverseRowTime witness retained entries ≤
      (reverseTimePolynomial witness outputBound).eval
        ((inputEncoding retainedEncoding
            entryEncoding).size
          (retained, entries)) := by
  let inputSize :=
    (inputEncoding retainedEncoding
      entryEncoding).size
      (retained, entries)
  have hscan :=
    rowScanTime_le witness outputBound houtput
      retained entries
  have hretained :=
    retainedLength_le_inputSize
      (retainedEncoding := retainedEncoding)
      (entryEncoding := entryEncoding)
      retained entries
  change
    rowScanTime witness retained entries ≤
      inputSize *
        (witness.time.eval inputSize +
          2 * outputBound.eval inputSize +
          9 * (inputSize + 1)) at hscan
  change retainedEncoding.size retained ≤ inputSize at hretained
  change
    reverseRowTime witness retained entries ≤
      (reverseTimePolynomial
        witness outputBound).eval inputSize
  rw [reverseTimePolynomial_eval]
  unfold reverseRowTime
  omega

/-- Reversal does not alter the generic first phase's representation-size
bound. -/
theorem reverseMapWords_polynomialOutputSize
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

end Undec.Core.Holant.Complexity.TM2RetainedWordRow
