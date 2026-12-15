module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Run

/-!
# Bit-complexity bounds for raw boundary reversal

This module is deliberately separate from the exact run.  It relates every
word handed to an imported branch, every produced row, and the final output
to the length of the one public record encoding.  The final theorem bounds
the exact transition count by a concrete polynomial built from the two
imported witness polynomials plus one quadratic host allowance.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing

noncomputable section

/-! ## Fixed-layout subword bounds -/

/-- The sum of all eight physical fixed-field frames is bounded by the
complete public input length. -/
theorem fixedFrames_length_le_size
    (record : RecordWords) :
    (RecordWords.fieldFrame [record.flagCount]).length +
      (RecordWords.fieldFrame [record.vertexCount]).length +
      (RecordWords.fieldFrame [record.boundaryCount]).length +
      (RecordWords.fieldFrame [record.circles]).length +
      (RecordWords.fieldFrame record.attach).length +
      (RecordWords.fieldFrame record.pairing).length +
      (RecordWords.fieldFrame record.arity).length +
      (RecordWords.fieldFrame record.boundaryFlag).length ≤
        RecordWords.bitEncoding.size record := by
  simpa only [RecordWords.fixedPrefix,
    List.length_append] using
    RecordWords.fixedPrefix_length_le_size record

theorem flagCountRowSize_le
    (record : RecordWords) :
    RecordWords.rowEncoding.size [record.flagCount] + 1 ≤
      RecordWords.bitEncoding.size record := by
  have h := fixedFrames_length_le_size record
  simp only [RecordWords.fieldFrame_length] at h
  omega

theorem vertexCountRowSize_le
    (record : RecordWords) :
    RecordWords.rowEncoding.size [record.vertexCount] + 1 ≤
      RecordWords.bitEncoding.size record := by
  have h := fixedFrames_length_le_size record
  simp only [RecordWords.fieldFrame_length] at h
  omega

theorem circlesRowSize_le
    (record : RecordWords) :
    RecordWords.rowEncoding.size [record.circles] + 1 ≤
      RecordWords.bitEncoding.size record := by
  have h := fixedFrames_length_le_size record
  simp only [RecordWords.fieldFrame_length] at h
  omega

theorem attachmentRowSize_le
    (record : RecordWords) :
    RecordWords.rowEncoding.size record.attach + 1 ≤
      RecordWords.bitEncoding.size record := by
  have h := fixedFrames_length_le_size record
  simp only [RecordWords.fieldFrame_length] at h
  omega

theorem pairingRowSize_le
    (record : RecordWords) :
    RecordWords.rowEncoding.size record.pairing + 1 ≤
      RecordWords.bitEncoding.size record := by
  have h := fixedFrames_length_le_size record
  simp only [RecordWords.fieldFrame_length] at h
  omega

theorem arityRowSize_le
    (record : RecordWords) :
    RecordWords.rowEncoding.size record.arity + 1 ≤
      RecordWords.bitEncoding.size record := by
  have h := fixedFrames_length_le_size record
  simp only [RecordWords.fieldFrame_length] at h
  omega

theorem boundaryFlagRowSize_le
    (record : RecordWords) :
    RecordWords.rowEncoding.size record.boundaryFlag + 1 ≤
      RecordWords.bitEncoding.size record := by
  have h := fixedFrames_length_le_size record
  simp only [RecordWords.fieldFrame_length] at h
  omega

/-- The exact singleton-boundary scanner cost fits inside its physical
field, hence inside the public input. -/
theorem boundaryScanTime_le
    (record : RecordWords) :
    2 * record.boundaryCount.length + 5 ≤
      RecordWords.bitEncoding.size record := by
  have h := fixedFrames_length_le_size record
  simp only [RecordWords.fieldFrame_length,
    listBitEncoding_size,
    listEncodingTokenCount,
    bitstringEncoding_size] at h
  omega

/-- The arbitrary encoded port suffix is a literal public-input suffix. -/
theorem tailLength_add_one_le
    (record : RecordWords) :
    ((listBitEncoding RecordWords.rowEncoding).encode
        record.portFlag).length + 1 ≤
      RecordWords.bitEncoding.size record + 1 := by
  exact Nat.add_le_add_right
    (RecordWords.tail_length_le_size record) 1

/-! ## Imported-branch input and output bounds -/

/-- The product word supplied to the attachment branch is assembled from
two fixed fields and is no longer than the complete public record. -/
theorem attachmentInputSize_le
    (record : RecordWords) :
    TM2BinaryAttachmentRow.inputEncoding.size
        (record.boundaryCount, record.attach) ≤
      RecordWords.bitEncoding.size record := by
  have h := fixedFrames_length_le_size record
  simp only [RecordWords.fieldFrame_length] at h
  have hboundary :
      record.boundaryCount.length ≤
        RecordWords.rowEncoding.size
          [record.boundaryCount] :=
    (elementSize_le_listBitEncodingSize
      bitstringEncoding
      (by simp :
        record.boundaryCount ∈
          [record.boundaryCount]))
  change
    (prodBitEncoding bitstringEncoding
      (listBitEncoding bitstringEncoding)).size
        (record.boundaryCount, record.attach) ≤
      RecordWords.bitEncoding.size record
  rw [prodBitEncoding_size]
  simp only [bitstringEncoding_size]
  have hrow :
      (listBitEncoding bitstringEncoding).size
          record.attach =
        RecordWords.rowEncoding.size record.attach :=
    rfl
  rw [hrow]
  omega

/-- Order restoration does not change the attachment-row encoded size. -/
theorem reflectAttachmentRowWords_size_eq_reverseMapped
    (words : List Bool × List (List Bool)) :
    TM2BinaryAttachmentRow.outputEncoding.size
        (TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
          words) =
      TM2BinaryAttachmentRow.outputEncoding.size
        (TM2BinaryAttachmentRow.reverseMappedRowWords
          words) := by
  simpa [TM2BinaryAttachmentRow.outputEncoding,
    TM2BinaryAttachmentRowMap.reflectAttachmentRowWords,
    TM2BinaryAttachmentRow.reverseMappedRowWords] using
    (listBitEncoding_size_reverse bitstringEncoding
      (TM2BinaryAttachmentRow.reverseMappedRowWords
        words))

/-- The completed order-preserving attachment result inherits the explicit
quadratic size bound of the first row phase. -/
theorem reflectAttachmentRowWords_size_le
    (boundary : List Bool)
    (row : List (List Bool)) :
    TM2BinaryAttachmentRow.outputEncoding.size
        (TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
          (boundary, row)) ≤
      2 *
        (TM2BinaryAttachmentRow.inputEncoding.size
          (boundary, row) + 1) ^ 2 := by
  rw [reflectAttachmentRowWords_size_eq_reverseMapped]
  exact
    TM2BinaryAttachmentRow.reverseMappedRowWords_size_le
      boundary row

/-- Attachment result bits are quadratically bounded by the complete public
record length. -/
theorem attachmentResultBits_length_le
    (record : RecordWords) :
    (attachmentResultBits
        (record.boundaryCount, record.attach)).length ≤
      2 * (RecordWords.bitEncoding.size record + 1) ^ 2 := by
  have hresult :=
    reflectAttachmentRowWords_size_le
      record.boundaryCount record.attach
  have hinput := attachmentInputSize_le record
  have hpow :=
    Nat.pow_le_pow_left
      (Nat.add_le_add_right hinput 1) 2
  exact hresult.trans
    (Nat.mul_le_mul_left 2 hpow)

/-- Semantic list reversal preserves the exact encoded boundary-row
length. -/
theorem boundaryResultBits_length_eq
    (row : List (List Bool)) :
    (boundaryResultBits row).length =
      RecordWords.rowEncoding.size row := by
  change
    RecordWords.rowEncoding.size row.reverse =
      RecordWords.rowEncoding.size row
  exact listBitEncoding_size_reverse
    bitstringEncoding row

/-! ## Whole-output size -/

/-- Raw boundary reversal has an explicit quadratic encoded-output bound.
All unchanged material contributes at most the original record length; the
new attachment frame contributes at most six quadratic units. -/
theorem reverseBoundary_size_le
    (record : RecordWords) :
    RecordWords.bitEncoding.size record.reverseBoundary ≤
      14 * (RecordWords.bitEncoding.size record + 1) ^ 2 := by
  let inputSize := RecordWords.bitEncoding.size record
  let square := (inputSize + 1) ^ 2
  change
    RecordWords.bitEncoding.size record.reverseBoundary ≤
      14 * square
  have hresult :=
    attachmentResultBits_length_le record
  have hframe :
      (RecordWords.fieldFrame
        (TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
          (record.boundaryCount, record.attach))).length ≤
        6 * square := by
    rw [RecordWords.fieldFrame_length]
    change
      2 *
          ((attachmentResultBits
              (record.boundaryCount, record.attach)).length + 1) ≤
        6 * square
    change
      (attachmentResultBits
          (record.boundaryCount, record.attach)).length ≤
        2 * square at hresult
    have hsquare : 1 ≤ square := by
      exact Nat.one_le_pow 2 (inputSize + 1)
        (by omega)
    omega
  have hboundaryFrame :
      (RecordWords.fieldFrame
          record.boundaryFlag.reverse).length =
      (RecordWords.fieldFrame
          record.boundaryFlag).length := by
    rw [RecordWords.fieldFrame_length,
      RecordWords.fieldFrame_length,
      listBitEncoding_size_reverse]
  have hfixed := fixedFrames_length_le_size record
  have htail := RecordWords.tail_length_le_size record
  change
    (RecordWords.fieldFrame [record.flagCount]).length +
        (RecordWords.fieldFrame [record.vertexCount]).length +
        (RecordWords.fieldFrame [record.boundaryCount]).length +
        (RecordWords.fieldFrame [record.circles]).length +
        (RecordWords.fieldFrame record.attach).length +
        (RecordWords.fieldFrame record.pairing).length +
        (RecordWords.fieldFrame record.arity).length +
        (RecordWords.fieldFrame record.boundaryFlag).length ≤
      inputSize at hfixed
  have hlinear : inputSize ≤ square := by
    calc
      inputSize ≤ inputSize + 1 := by omega
      _ = (inputSize + 1) * 1 := by simp
      _ ≤ (inputSize + 1) * (inputSize + 1) :=
        Nat.mul_le_mul_left (inputSize + 1)
          (by omega)
      _ = square := by
        simp [square, pow_two]
  change
    ((listBitEncoding RecordWords.rowEncoding).encode
        record.portFlag).length ≤ inputSize at htail
  rw [BitEncoding.size,
    RecordWords.reverseBoundary_encode_eq_fixedPrefix_append_tail,
    RecordWords.reverseBoundary_fixedPrefix]
  simp only [List.length_append]
  rw [hboundaryFrame]
  omega

/-! ## Polynomial transition bound -/

/-- Public polynomial for the fixed-record host: the two imported time
polynomials, evaluated at the whole record length, plus a quadratic
allowance for all routing and output work. -/
noncomputable def timePolynomial : Polynomial ℕ :=
  attachmentWitness.time +
    boundaryWitness.time +
    monomialMajorant 64 2

@[simp]
theorem timePolynomial_eval (inputSize : ℕ) :
    timePolynomial.eval inputSize =
      attachmentWitness.time.eval inputSize +
        boundaryWitness.time.eval inputSize +
        64 * (inputSize + 1) ^ 2 := by
  simp [timePolynomial]

/-- The exact transition count from `Run.lean` is bounded by the public
polynomial in the complete encoded input length. -/
theorem recordTime_le (record : RecordWords) :
    recordTime record ≤
      timePolynomial.eval
        (RecordWords.bitEncoding.size record) := by
  rw [timePolynomial_eval]
  let inputSize := RecordWords.bitEncoding.size record
  let square := (inputSize + 1) ^ 2
  have hflag := flagCountRowSize_le record
  have hvertex := vertexCountRowSize_le record
  have hboundary := boundaryScanTime_le record
  have hcircles := circlesRowSize_le record
  have hattachRow := attachmentRowSize_le record
  have hpairing := pairingRowSize_le record
  have harity := arityRowSize_le record
  have hboundaryRow := boundaryFlagRowSize_le record
  have hattachmentInput := attachmentInputSize_le record
  have hattachmentResult :=
    attachmentResultBits_length_le record
  have htail := tailLength_add_one_le record
  have houtput := reverseBoundary_size_le record
  have hattachmentTime' :
      attachmentWitness.time.eval
          (TM2BinaryAttachmentRow.inputEncoding.encode
            (record.boundaryCount, record.attach)).length ≤
        attachmentWitness.time.eval inputSize := by
    apply polynomial_eval_mono attachmentWitness.time
    change
      TM2BinaryAttachmentRow.inputEncoding.size
          (record.boundaryCount, record.attach) ≤
        inputSize
    simpa only [inputSize] using hattachmentInput
  have hboundaryTime :=
    polynomial_eval_mono boundaryWitness.time
      (show
        (RecordWords.rowEncoding.encode
          record.boundaryFlag).length ≤ inputSize by
        change
          RecordWords.rowEncoding.size
              record.boundaryFlag ≤ inputSize
        change
          RecordWords.rowEncoding.size
              record.boundaryFlag + 1 ≤ inputSize
            at hboundaryRow
        omega)
  have hboundaryTime' :
      boundaryWitness.time.eval
          (RecordWords.rowEncoding.encode
            record.boundaryFlag).length ≤
        boundaryWitness.time.eval inputSize :=
    hboundaryTime
  have hboundaryLength :
      record.boundaryCount.reverse.length + 1 ≤
        inputSize + 1 := by
    rw [List.length_reverse]
    change
      2 * record.boundaryCount.length + 5 ≤
        inputSize at hboundary
    omega
  have hsquare : 1 ≤ square := by
    exact Nat.one_le_pow 2 (inputSize + 1)
      (by omega)
  have hlinear : inputSize + 1 ≤ square := by
    calc
      inputSize + 1 =
          (inputSize + 1) * 1 := by simp
      _ ≤ (inputSize + 1) * (inputSize + 1) :=
        Nat.mul_le_mul_left (inputSize + 1)
          (by omega)
      _ = square := by
        simp [square, pow_two]
  have hattachEncoded :
      (RecordWords.rowEncoding.encode
          record.attach).length + 1 ≤ inputSize := by
    change
      RecordWords.rowEncoding.size record.attach + 1 ≤
        inputSize
    simpa only [inputSize] using hattachRow
  have hboundaryEncoded :
      (RecordWords.rowEncoding.encode
          record.boundaryFlag).length + 1 ≤ inputSize := by
    change
      RecordWords.rowEncoding.size
          record.boundaryFlag + 1 ≤
        inputSize
    simpa only [inputSize] using hboundaryRow
  have hstored :
      ((((listBitEncoding RecordWords.rowEncoding).encode
              record.portFlag).reverse ++
            (RecordWords.fixedPrefix
              record.reverseBoundary).reverse).length + 1) ≤
        14 * square + 1 := by
    rw [List.length_append,
      List.length_reverse, List.length_reverse]
    have hencoded :
        (RecordWords.fixedPrefix
            record.reverseBoundary).length +
            ((listBitEncoding RecordWords.rowEncoding).encode
              record.portFlag).length ≤
          14 * square := by
      change
        (RecordWords.bitEncoding.encode
          record.reverseBoundary).length ≤
            14 * (RecordWords.bitEncoding.size record + 1) ^ 2
        at houtput
      rw [RecordWords.reverseBoundary_encode_eq_fixedPrefix_append_tail,
        List.length_append] at houtput
      change
        (RecordWords.fixedPrefix
            record.reverseBoundary).length +
            ((listBitEncoding RecordWords.rowEncoding).encode
              record.portFlag).length ≤
          14 * square at houtput
      exact houtput
    omega
  change
    recordTime record ≤
      attachmentWitness.time.eval inputSize +
        boundaryWitness.time.eval inputSize +
        64 * square
  unfold recordTime fixedFieldsTime
    attachmentFieldTime boundaryFieldTime
  rw [boundaryResultBits_length_eq]
  change
    RecordWords.rowEncoding.size [record.flagCount] + 1 ≤
      inputSize at hflag
  change
    RecordWords.rowEncoding.size [record.vertexCount] + 1 ≤
      inputSize at hvertex
  change
    2 * record.boundaryCount.length + 5 ≤
      inputSize at hboundary
  change
    RecordWords.rowEncoding.size [record.circles] + 1 ≤
      inputSize at hcircles
  change
    RecordWords.rowEncoding.size record.attach + 1 ≤
      inputSize at hattachRow
  change
    RecordWords.rowEncoding.size record.pairing + 1 ≤
      inputSize at hpairing
  change
    RecordWords.rowEncoding.size record.arity + 1 ≤
      inputSize at harity
  change
    RecordWords.rowEncoding.size record.boundaryFlag + 1 ≤
      inputSize at hboundaryRow
  change
    (attachmentResultBits
        (record.boundaryCount, record.attach)).length ≤
      2 * square at hattachmentResult
  change
    ((listBitEncoding RecordWords.rowEncoding).encode
        record.portFlag).length + 1 ≤
      inputSize + 1 at htail
  omega

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
