module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Run

/-!
# Polynomial bit bound for the disjoint-union router

This module is the asymptotic layer for the exact run in `Run.lean`.
It first proves that every source field is a physical subword of the
public pair input.  It then constructs one polynomial envelope for all
six client inputs, including the append calls whose second operands are
outputs of earlier clients.

No transition equation is introduced here.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-! ## Physical source-field bounds -/

/-- The sum of the eight fixed frames fits inside one complete component
encoding. -/
theorem fixedFrames_length_le_componentSize
    (record : RecordWords) :
    (RecordWords.fieldFrame [record.flagCount]).length +
      (RecordWords.fieldFrame [record.vertexCount]).length +
      (RecordWords.fieldFrame [record.boundaryCount]).length +
      (RecordWords.fieldFrame [record.circles]).length +
      (RecordWords.fieldFrame record.attach).length +
      (RecordWords.fieldFrame record.pairing).length +
      (RecordWords.fieldFrame record.arity).length +
      (RecordWords.fieldFrame record.boundaryFlag).length ≤
        TM2BinaryShapeRecord.RecordWords.bitEncoding.size
          record := by
  simpa only [
    TM2BinaryShapeRecord.RecordWords.fixedPrefix,
    List.length_append] using
      (TM2BinaryShapeRecord.RecordWords.fixedPrefix_length_le_size
        record)

/-- Every retained scalar payload fits inside its complete component. -/
theorem scalarWord_length_le_componentSize
    (record : RecordWords)
    (field : ScalarField) :
    (FirstStorage.scalarWord record field).length ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size
        record := by
  have h := fixedFrames_length_le_componentSize record
  simp only [
    TM2BinaryShapeRecord.RecordWords.fieldFrame_length,
    listBitEncoding_size, listEncodingTokenCount,
    bitstringEncoding_size] at h
  cases field <;>
    simp [FirstStorage.scalarWord] <;>
    omega

/-- Every fixed-row encoding fits inside its complete component. -/
theorem rowSize_add_one_le_componentSize
    (record : RecordWords)
    (field : RowField) :
    RecordWords.rowEncoding.size
          (FirstStorage.row record field) + 1 ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size
        record := by
  have h := fixedFrames_length_le_componentSize record
  simp only [
    TM2BinaryShapeRecord.RecordWords.fieldFrame_length] at h
  cases field with
  | attach =>
      change
        TM2BinaryShapeRecord.RecordWords.rowEncoding.size
              record.attach + 1 ≤
          TM2BinaryShapeRecord.RecordWords.bitEncoding.size
            record
      omega
  | pairing =>
      change
        TM2BinaryShapeRecord.RecordWords.rowEncoding.size
              record.pairing + 1 ≤
          TM2BinaryShapeRecord.RecordWords.bitEncoding.size
            record
      omega
  | arity =>
      change
        TM2BinaryShapeRecord.RecordWords.rowEncoding.size
              record.arity + 1 ≤
          TM2BinaryShapeRecord.RecordWords.bitEncoding.size
            record
      omega
  | boundaryFlag =>
      change
        TM2BinaryShapeRecord.RecordWords.rowEncoding.size
              record.boundaryFlag + 1 ≤
          TM2BinaryShapeRecord.RecordWords.bitEncoding.size
            record
      omega

/-- The complete nested port-table encoding is a literal component
suffix. -/
theorem tailSize_le_componentSize
    (record : RecordWords) :
    (RecordWords.tailEncoding record).length ≤
      TM2BinaryShapeRecord.RecordWords.bitEncoding.size
        record := by
  exact
    TM2BinaryShapeRecord.RecordWords.tail_length_le_size
      record

/-- A first-component scalar word is bounded by the public pair length. -/
theorem firstScalarWord_length_le_inputSize
    (first second : RecordWords)
    (field : ScalarField) :
    (FirstStorage.scalarWord first field).length ≤
      inputEncoding.size (first, second) :=
  (scalarWord_length_le_componentSize first field).trans
    (by
      simpa [RecordWords.componentWord,
        BitEncoding.size] using
        (RecordWords.firstComponent_length_le_inputSize
          first second))

/-- A second-component scalar word is bounded by the public pair length. -/
theorem secondScalarWord_length_le_inputSize
    (first second : RecordWords)
    (field : ScalarField) :
    (FirstStorage.scalarWord second field).length ≤
      inputEncoding.size (first, second) :=
  (scalarWord_length_le_componentSize second field).trans
    (by
      simpa [RecordWords.componentWord,
        BitEncoding.size] using
        (RecordWords.secondComponent_length_le_inputSize
          first second))

/-- A first-component fixed row is bounded by the public pair length. -/
theorem firstRowSize_add_one_le_inputSize
    (first second : RecordWords)
    (field : RowField) :
    RecordWords.rowEncoding.size
          (FirstStorage.row first field) + 1 ≤
      inputEncoding.size (first, second) :=
  (rowSize_add_one_le_componentSize first field).trans
    (by
      simpa [RecordWords.componentWord,
        BitEncoding.size] using
        (RecordWords.firstComponent_length_le_inputSize
          first second))

/-- A second-component fixed row is bounded by the public pair length. -/
theorem secondRowSize_add_one_le_inputSize
    (first second : RecordWords)
    (field : RowField) :
    RecordWords.rowEncoding.size
          (FirstStorage.row second field) + 1 ≤
      inputEncoding.size (first, second) :=
  (rowSize_add_one_le_componentSize second field).trans
    (by
      simpa [RecordWords.componentWord,
        BitEncoding.size] using
        (RecordWords.secondComponent_length_le_inputSize
          first second))

/-- The retained first port table is bounded by the public pair length. -/
theorem firstTailSize_le_inputSize
    (first second : RecordWords) :
    (RecordWords.tailEncoding first).length ≤
      inputEncoding.size (first, second) :=
  (tailSize_le_componentSize first).trans
    (by
      simpa [RecordWords.componentWord,
        BitEncoding.size] using
        (RecordWords.firstComponent_length_le_inputSize
          first second))

/-- The second port table is bounded by the public pair length. -/
theorem secondTailSize_le_inputSize
    (first second : RecordWords) :
    (RecordWords.tailEncoding second).length ≤
      inputEncoding.size (first, second) :=
  (tailSize_le_componentSize second).trans
    (by
      simpa [RecordWords.componentWord,
        BitEncoding.size] using
        (RecordWords.secondComponent_length_le_inputSize
          first second))

/-! ## Polynomial envelopes for client inputs -/

/-- A generous affine envelope for every client input constructed only
from source-record fields. -/
noncomputable def sourceInputPolynomial : Polynomial ℕ :=
  monomialMajorant 8 1

@[simp]
theorem sourceInputPolynomial_eval
    (inputSize : ℕ) :
    sourceInputPolynomial.eval inputSize =
      8 * (inputSize + 1) := by
  simp [sourceInputPolynomial]

/-- Chosen concrete polynomial majorant for shifted attachment rows. -/
noncomputable def attachmentResultPolynomial :
    Polynomial ℕ :=
  Classical.choose
    (PolynomialOutputSize.exists_polynomial_majorant
      TM2BinaryAttachmentShiftRow.shiftRowWords_polynomialOutputSize)

/-- Chosen concrete polynomial majorant for shifted flat rows. -/
noncomputable def rowOffsetResultPolynomial :
    Polynomial ℕ :=
  Classical.choose
    (PolynomialOutputSize.exists_polynomial_majorant
      TM2BinaryAdditionRow.addOffsetWords_polynomialOutputSize)

/-- Chosen concrete polynomial majorant for shifted port tables. -/
noncomputable def tableOffsetResultPolynomial :
    Polynomial ℕ :=
  Classical.choose
    (PolynomialOutputSize.exists_polynomial_majorant
      TM2BinaryAdditionTable.addOffsetTableWords_polynomialOutputSize)

theorem attachmentResultPolynomial_spec
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    TM2BinaryAttachmentShiftRow.outputEncoding.size
          (TM2BinaryAttachmentShiftRow.shiftRowWords words) ≤
      attachmentResultPolynomial.eval
        (TM2BinaryAttachmentShiftRow.inputEncoding.size
          words) := by
  exact
    Classical.choose_spec
      (PolynomialOutputSize.exists_polynomial_majorant
        TM2BinaryAttachmentShiftRow.shiftRowWords_polynomialOutputSize)
      words

theorem rowOffsetResultPolynomial_spec
    (words : List Bool × List (List Bool)) :
    (TM2RetainedWordRow.outputEncoding
          bitstringEncoding).size
          (TM2BinaryAdditionRow.addOffsetWords words) ≤
      rowOffsetResultPolynomial.eval
        ((TM2RetainedWordRow.inputEncoding
            bitstringEncoding bitstringEncoding).size
          words) := by
  exact
    Classical.choose_spec
      (PolynomialOutputSize.exists_polynomial_majorant
        TM2BinaryAdditionRow.addOffsetWords_polynomialOutputSize)
      words

theorem tableOffsetResultPolynomial_spec
    (words :
      List Bool × List (List (List Bool))) :
    TM2BinaryAdditionTable.outputEncoding.size
          (TM2BinaryAdditionTable.addOffsetTableWords words) ≤
      tableOffsetResultPolynomial.eval
        (TM2BinaryAdditionTable.inputEncoding.size words) := by
  exact
    Classical.choose_spec
      (PolynomialOutputSize.exists_polynomial_majorant
        TM2BinaryAdditionTable.addOffsetTableWords_polynomialOutputSize)
      words

/-- Sum of all three possible transformed-row/table output envelopes. -/
noncomputable def transformedResultPolynomial :
    Polynomial ℕ :=
  attachmentResultPolynomial.comp sourceInputPolynomial +
    rowOffsetResultPolynomial.comp sourceInputPolynomial +
    tableOffsetResultPolynomial.comp sourceInputPolynomial

@[simp]
theorem transformedResultPolynomial_eval
    (inputSize : ℕ) :
    transformedResultPolynomial.eval inputSize =
      attachmentResultPolynomial.eval
          (sourceInputPolynomial.eval inputSize) +
        rowOffsetResultPolynomial.eval
          (sourceInputPolynomial.eval inputSize) +
        tableOffsetResultPolynomial.eval
          (sourceInputPolynomial.eval inputSize) := by
  simp [transformedResultPolynomial]

/-- One common polynomial envelope for every one of the six embedded
client input words, including inputs assembled from transformed results. -/
noncomputable def clientInputPolynomial :
    Polynomial ℕ :=
  sourceInputPolynomial + transformedResultPolynomial

@[simp]
theorem clientInputPolynomial_eval
    (inputSize : ℕ) :
    clientInputPolynomial.eval inputSize =
      sourceInputPolynomial.eval inputSize +
        transformedResultPolynomial.eval inputSize := by
  simp [clientInputPolynomial]

/-! ## Actual client-call input bounds -/

/-- Every scalar-addition call is below the affine source envelope. -/
theorem scalarInputBits_length_le_source
    (first second : RecordWords)
    (field : ScalarField) :
    (scalarInputBits
      (FirstStorage.scalarWord first field,
        FirstStorage.scalarWord second field)).length ≤
      sourceInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hfirst :=
    firstScalarWord_length_le_inputSize
      first second field
  have hsecond :=
    secondScalarWord_length_le_inputSize
      first second field
  rw [scalarInputBits_pair, List.length_append,
    productFirstFrame_length,
    sourceInputPolynomial_eval]
  omega

/-- The attachment-shift call built from source fields is below the affine
source envelope. -/
theorem attachmentInputBits_length_le_source
    (first second : RecordWords) :
    (attachmentShiftInputBits
      ((first.vertexCount, first.boundaryCount),
        second.attach)).length ≤
      sourceInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hvertex :=
    firstScalarWord_length_le_inputSize
      first second .vertexCount
  have hboundary :=
    firstScalarWord_length_le_inputSize
      first second .boundaryCount
  have hrow :=
    secondRowSize_add_one_le_inputSize
      first second .attach
  change
    first.vertexCount.length ≤
      inputEncoding.size (first, second) at hvertex
  change
    first.boundaryCount.length ≤
      inputEncoding.size (first, second) at hboundary
  change
    (RecordWords.rowEncoding.encode second.attach).length + 1 ≤
      inputEncoding.size (first, second) at hrow
  rw [attachmentShiftInputBits_pair,
    List.length_append,
    productFirstFrame_length,
    List.length_append,
    productFirstFrame_length,
    sourceInputPolynomial_eval]
  omega

/-- Either flat row-offset call built from a source row is below the
affine source envelope. -/
theorem rowOffsetInputBits_length_le_source
    (first second : RecordWords)
    (field : OffsetRowField) :
    (rowOffsetInputBits
      (first.flagCount,
        FirstStorage.row second
          (offsetRowTarget field))).length ≤
      sourceInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hoffset :=
    firstScalarWord_length_le_inputSize
      first second .flagCount
  have hrow :=
    secondRowSize_add_one_le_inputSize
      first second (offsetRowTarget field)
  change
    first.flagCount.length ≤
      inputEncoding.size (first, second) at hoffset
  change
    (RecordWords.rowEncoding.encode
      (FirstStorage.row second
        (offsetRowTarget field))).length + 1 ≤
      inputEncoding.size (first, second) at hrow
  rw [rowOffsetInputBits_pair,
    List.length_append, productFirstFrame_length,
    sourceInputPolynomial_eval]
  omega

/-- The nested table-offset call built from the second port suffix is below
the affine source envelope. -/
theorem tableOffsetInputBits_length_le_source
    (first second : RecordWords) :
    (tableOffsetInputBits
      (first.flagCount, second.portFlag)).length ≤
      sourceInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hoffset :=
    firstScalarWord_length_le_inputSize
      first second .flagCount
  have htable := secondTailSize_le_inputSize first second
  change
    first.flagCount.length ≤
      inputEncoding.size (first, second) at hoffset
  change
    ((listBitEncoding RecordWords.rowEncoding).encode
      second.portFlag).length ≤
      inputEncoding.size (first, second) at htable
  rw [tableOffsetInputBits_pair,
    List.length_append, productFirstFrame_length,
    sourceInputPolynomial_eval]
  omega

/-- The direct arity-row append call is already below the affine source
envelope. -/
theorem arityAppendInputBits_length_le_source
    (first second : RecordWords) :
    (rowAppendInputBits
      (first.arity, second.arity)).length ≤
      sourceInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hfirst :=
    firstRowSize_add_one_le_inputSize
      first second .arity
  have hsecond :=
    secondRowSize_add_one_le_inputSize
      first second .arity
  change
    (RecordWords.rowEncoding.encode first.arity).length + 1 ≤
      inputEncoding.size (first, second) at hfirst
  change
    (RecordWords.rowEncoding.encode second.arity).length + 1 ≤
      inputEncoding.size (first, second) at hsecond
  rw [rowAppendInputBits_pair,
    List.length_append, productFirstFrame_length,
    sourceInputPolynomial_eval]
  omega

/-! ## Transformed-result bounds -/

theorem attachmentResultSize_le
    (first second : RecordWords) :
    RecordWords.rowEncoding.size
          (TM2BinaryAttachmentShiftRow.shiftRowWords
            ((first.vertexCount, first.boundaryCount),
              second.attach)) ≤
      attachmentResultPolynomial.eval
        (sourceInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  have hresult :=
    attachmentResultPolynomial_spec
      ((first.vertexCount, first.boundaryCount),
        second.attach)
  exact hresult.trans
    (polynomial_eval_mono
      attachmentResultPolynomial
      (by
        simpa only [attachmentShiftInputBits,
          BitEncoding.size] using
          attachmentInputBits_length_le_source
            first second))

theorem rowOffsetResultSize_le
    (first second : RecordWords)
    (field : OffsetRowField) :
    RecordWords.rowEncoding.size
          (TM2BinaryAdditionRow.addOffsetWords
            (first.flagCount,
              FirstStorage.row second
                (offsetRowTarget field))) ≤
      rowOffsetResultPolynomial.eval
        (sourceInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  have hresult :=
    rowOffsetResultPolynomial_spec
      (first.flagCount,
        FirstStorage.row second
          (offsetRowTarget field))
  exact hresult.trans
    (polynomial_eval_mono
      rowOffsetResultPolynomial
      (by
        simpa only [rowOffsetInputBits,
          BitEncoding.size] using
          rowOffsetInputBits_length_le_source
            first second field))

theorem tableOffsetResultSize_le
    (first second : RecordWords) :
    (listBitEncoding RecordWords.rowEncoding).size
          (TM2BinaryAdditionTable.addOffsetTableWords
            (first.flagCount, second.portFlag)) ≤
      tableOffsetResultPolynomial.eval
        (sourceInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  have hresult :=
    tableOffsetResultPolynomial_spec
      (first.flagCount, second.portFlag)
  exact hresult.trans
    (polynomial_eval_mono
      tableOffsetResultPolynomial
      (by
        simpa only [tableOffsetInputBits,
          BitEncoding.size] using
          tableOffsetInputBits_length_le_source
            first second))

/-! ## Append-call input bounds -/

/-- Appending the retained attachment row to the shifted row fits the
common client-input envelope. -/
theorem attachmentAppendInputBits_length_le_client
    (first second : RecordWords) :
    (rowAppendInputBits
      (first.attach,
        TM2BinaryAttachmentShiftRow.shiftRowWords
          ((first.vertexCount, first.boundaryCount),
            second.attach))).length ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hfirst :=
    firstRowSize_add_one_le_inputSize
      first second .attach
  have hresult := attachmentResultSize_le first second
  change
    (RecordWords.rowEncoding.encode first.attach).length + 1 ≤
      inputEncoding.size (first, second) at hfirst
  change
    (RecordWords.rowEncoding.encode
      (TM2BinaryAttachmentShiftRow.shiftRowWords
        ((first.vertexCount, first.boundaryCount),
          second.attach))).length ≤
      attachmentResultPolynomial.eval
        (sourceInputPolynomial.eval
          (inputEncoding.size (first, second))) at hresult
  rw [sourceInputPolynomial_eval] at hresult
  rw [rowAppendInputBits_pair,
    List.length_append, productFirstFrame_length,
    clientInputPolynomial_eval,
    transformedResultPolynomial_eval,
    sourceInputPolynomial_eval]
  omega

/-- Appending either retained offset row to its shifted second row fits the
common client-input envelope. -/
theorem offsetRowAppendInputBits_length_le_client
    (first second : RecordWords)
    (field : OffsetRowField) :
    (rowAppendInputBits
      (FirstStorage.row first
          (offsetRowTarget field),
        TM2BinaryAdditionRow.addOffsetWords
          (first.flagCount,
            FirstStorage.row second
              (offsetRowTarget field)))).length ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hfirst :=
    firstRowSize_add_one_le_inputSize
      first second (offsetRowTarget field)
  have hresult :=
    rowOffsetResultSize_le first second field
  change
    (RecordWords.rowEncoding.encode
      (FirstStorage.row first
        (offsetRowTarget field))).length + 1 ≤
      inputEncoding.size (first, second) at hfirst
  change
    (RecordWords.rowEncoding.encode
      (TM2BinaryAdditionRow.addOffsetWords
        (first.flagCount,
          FirstStorage.row second
            (offsetRowTarget field)))).length ≤
      rowOffsetResultPolynomial.eval
        (sourceInputPolynomial.eval
          (inputEncoding.size (first, second))) at hresult
  rw [sourceInputPolynomial_eval] at hresult
  rw [rowAppendInputBits_pair,
    List.length_append, productFirstFrame_length,
    clientInputPolynomial_eval,
    transformedResultPolynomial_eval,
    sourceInputPolynomial_eval]
  omega

/-- The direct arity append is below the common envelope. -/
theorem arityAppendInputBits_length_le_client
    (first second : RecordWords) :
    (rowAppendInputBits
      (first.arity, second.arity)).length ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hsource :=
    arityAppendInputBits_length_le_source first second
  rw [clientInputPolynomial_eval]
  omega

/-- Appending the retained first port table to the shifted second table
fits the common client-input envelope. -/
theorem tableAppendInputBits_length_le_client
    (first second : RecordWords) :
    (tableAppendInputBits
      (first.portFlag,
        TM2BinaryAdditionTable.addOffsetTableWords
          (first.flagCount, second.portFlag))).length ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hfirst := firstTailSize_le_inputSize first second
  have hresult := tableOffsetResultSize_le first second
  change
    ((listBitEncoding RecordWords.rowEncoding).encode
      first.portFlag).length ≤
      inputEncoding.size (first, second) at hfirst
  change
    ((listBitEncoding RecordWords.rowEncoding).encode
      (TM2BinaryAdditionTable.addOffsetTableWords
        (first.flagCount, second.portFlag))).length ≤
      tableOffsetResultPolynomial.eval
        (sourceInputPolynomial.eval
          (inputEncoding.size (first, second))) at hresult
  rw [sourceInputPolynomial_eval] at hresult
  rw [tableAppendInputBits_pair,
    List.length_append, productFirstFrame_length,
    clientInputPolynomial_eval,
    transformedResultPolynomial_eval,
    sourceInputPolynomial_eval]
  omega

/-! ## Result and final-output bounds under the common envelope -/

theorem sourceInputPolynomial_le_client
    (inputSize : ℕ) :
    sourceInputPolynomial.eval inputSize ≤
      clientInputPolynomial.eval inputSize := by
  rw [clientInputPolynomial_eval]
  omega

theorem inputSize_le_client
    (first second : RecordWords) :
    inputEncoding.size (first, second) ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hsource :=
    sourceInputPolynomial_le_client
      (inputEncoding.size (first, second))
  rw [sourceInputPolynomial_eval] at hsource
  omega

/-- Every scalar result word fits the common client envelope. -/
theorem scalarResult_length_le_client
    (first second : RecordWords)
    (field : ScalarField) :
    (scalarSumWord first second field).length ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have hresult :=
    TM2BinaryAddition.sumWords_size_le false
      (FirstStorage.scalarWord first field)
      (FirstStorage.scalarWord second field)
  have hfirst :=
    firstScalarWord_length_le_inputSize
      first second field
  have hsecond :=
    secondScalarWord_length_le_inputSize
      first second field
  have hsource :=
    sourceInputPolynomial_le_client
      (inputEncoding.size (first, second))
  simp only [bitstringEncoding_size,
    prodBitEncoding_size] at hresult
  rw [sourceInputPolynomial_eval] at hsource
  unfold scalarSumWord
  omega

theorem attachmentResultSize_le_client
    (first second : RecordWords) :
    RecordWords.rowEncoding.size
          (TM2BinaryAttachmentShiftRow.shiftRowWords
            ((first.vertexCount, first.boundaryCount),
              second.attach)) ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have h := attachmentResultSize_le first second
  rw [clientInputPolynomial_eval,
    transformedResultPolynomial_eval]
  omega

theorem rowOffsetResultSize_le_client
    (first second : RecordWords)
    (field : OffsetRowField) :
    RecordWords.rowEncoding.size
          (TM2BinaryAdditionRow.addOffsetWords
            (first.flagCount,
              FirstStorage.row second
                (offsetRowTarget field))) ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have h := rowOffsetResultSize_le first second field
  rw [clientInputPolynomial_eval,
    transformedResultPolynomial_eval]
  omega

theorem tableOffsetResultSize_le_client
    (first second : RecordWords) :
    (listBitEncoding RecordWords.rowEncoding).size
          (TM2BinaryAdditionTable.addOffsetTableWords
            (first.flagCount, second.portFlag)) ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have h := tableOffsetResultSize_le first second
  rw [clientInputPolynomial_eval,
    transformedResultPolynomial_eval]
  omega

theorem attachmentOutputRowSize_le_client
    (first second : RecordWords) :
    RecordWords.rowEncoding.size
          (attachmentOutputRow first second) ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have happend :=
    TM2FramedListAppend.append_size_le_inputSize
      bitstringEncoding first.attach
      (TM2BinaryAttachmentShiftRow.shiftRowWords
        ((first.vertexCount, first.boundaryCount),
          second.attach))
  have hinput :=
    attachmentAppendInputBits_length_le_client
      first second
  change
    RecordWords.rowEncoding.size
        (attachmentOutputRow first second) ≤
      (TM2FramedListAppend.inputEncoding
        bitstringEncoding).size
        (first.attach,
          TM2BinaryAttachmentShiftRow.shiftRowWords
            ((first.vertexCount, first.boundaryCount),
              second.attach)) at happend
  change
    (TM2FramedListAppend.inputEncoding
      bitstringEncoding).size
        (first.attach,
          TM2BinaryAttachmentShiftRow.shiftRowWords
            ((first.vertexCount, first.boundaryCount),
              second.attach)) ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) at hinput
  exact happend.trans hinput

theorem offsetRowOutputSize_le_client
    (first second : RecordWords)
    (field : OffsetRowField) :
    RecordWords.rowEncoding.size
          (FirstStorage.row first
              (offsetRowTarget field) ++
            TM2BinaryAdditionRow.addOffsetWords
              (first.flagCount,
                FirstStorage.row second
                  (offsetRowTarget field))) ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have happend :=
    TM2FramedListAppend.append_size_le_inputSize
      bitstringEncoding
      (FirstStorage.row first
        (offsetRowTarget field))
      (TM2BinaryAdditionRow.addOffsetWords
        (first.flagCount,
          FirstStorage.row second
            (offsetRowTarget field)))
  have hinput :=
    offsetRowAppendInputBits_length_le_client
      first second field
  exact happend.trans
    (by
      simpa only [rowAppendInputBits,
        BitEncoding.size] using hinput)

theorem arityOutputRowSize_le_client
    (first second : RecordWords) :
    RecordWords.rowEncoding.size
          (arityOutputRow first second) ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have happend :=
    TM2FramedListAppend.append_size_le_inputSize
      bitstringEncoding first.arity second.arity
  have hinput :=
    arityAppendInputBits_length_le_client
      first second
  change
    RecordWords.rowEncoding.size
        (arityOutputRow first second) ≤
      (TM2FramedListAppend.inputEncoding
        bitstringEncoding).size
        (first.arity, second.arity) at happend
  exact happend.trans
    (by
      simpa only [rowAppendInputBits,
        BitEncoding.size] using hinput)

theorem tableOutputSize_le_client
    (first second : RecordWords) :
    (listBitEncoding RecordWords.rowEncoding).size
          (portOutputTable first second) ≤
      clientInputPolynomial.eval
        (inputEncoding.size (first, second)) := by
  have happend :=
    TM2FramedListAppend.append_size_le_inputSize
      RecordWords.rowEncoding first.portFlag
      (TM2BinaryAdditionTable.addOffsetTableWords
        (first.flagCount, second.portFlag))
  have hinput :=
    tableAppendInputBits_length_le_client
      first second
  change
    (listBitEncoding RecordWords.rowEncoding).size
        (portOutputTable first second) ≤
      (TM2FramedListAppend.inputEncoding
        RecordWords.rowEncoding).size
        (first.portFlag,
          TM2BinaryAdditionTable.addOffsetTableWords
            (first.flagCount, second.portFlag)) at happend
  exact happend.trans
    (by
      simpa only [tableAppendInputBits,
        BitEncoding.size] using hinput)

theorem scalarFrame_length_le
    (word : List Bool)
    (bound : ℕ)
    (hword : word.length ≤ bound) :
    (RecordWords.fieldFrame [word]).length ≤
      10 * (bound + 1) := by
  rw [
    TM2BinaryShapeRecord.RecordWords.fieldFrame_length]
  simp only [listBitEncoding_size,
    listEncodingTokenCount, bitstringEncoding_size]
  omega

theorem rowFrame_length_le
    (row : List (List Bool))
    (bound : ℕ)
    (hrow :
      RecordWords.rowEncoding.size row ≤ bound) :
    (RecordWords.fieldFrame row).length ≤
      2 * (bound + 1) := by
  change
    TM2BinaryShapeRecord.RecordWords.rowEncoding.size
        row ≤ bound at hrow
  rw [
    TM2BinaryShapeRecord.RecordWords.fieldFrame_length]
  omega

/-- The exact halted output has a linear bound in the common client
envelope. -/
theorem outputWord_length_le
    (first second : RecordWords) :
    (outputWord first second).length ≤
      64 *
        (clientInputPolynomial.eval
          (inputEncoding.size (first, second)) + 1) := by
  let bound :=
    clientInputPolynomial.eval
      (inputEncoding.size (first, second))
  have hflag :=
    scalarResult_length_le_client
      first second .flagCount
  have hvertex :=
    scalarResult_length_le_client
      first second .vertexCount
  have hboundary :=
    scalarResult_length_le_client
      first second .boundaryCount
  have hcircles :=
    scalarResult_length_le_client
      first second .circles
  have hattach :=
    attachmentOutputRowSize_le_client
      first second
  have hpairing :=
    offsetRowOutputSize_le_client
      first second .pairing
  have harity :=
    arityOutputRowSize_le_client
      first second
  have hboundaryFlag :=
    offsetRowOutputSize_le_client
      first second .boundaryFlag
  have hport := tableOutputSize_le_client first second
  have hflagFrame :=
    scalarFrame_length_le
      (scalarSumWord first second .flagCount)
      bound (by simpa [bound] using hflag)
  have hvertexFrame :=
    scalarFrame_length_le
      (scalarSumWord first second .vertexCount)
      bound (by simpa [bound] using hvertex)
  have hboundaryFrame :=
    scalarFrame_length_le
      (scalarSumWord first second .boundaryCount)
      bound (by simpa [bound] using hboundary)
  have hcirclesFrame :=
    scalarFrame_length_le
      (scalarSumWord first second .circles)
      bound (by simpa [bound] using hcircles)
  have hattachFrame :=
    rowFrame_length_le
      (attachmentOutputRow first second)
      bound (by simpa [bound] using hattach)
  have hpairingFrame :=
    rowFrame_length_le
      (pairingOutputRow first second)
      bound (by
        simpa [bound, pairingOutputRow,
          FirstStorage.row, offsetRowTarget] using hpairing)
  have harityFrame :=
    rowFrame_length_le
      (arityOutputRow first second)
      bound (by simpa [bound] using harity)
  have hboundaryFlagFrame :=
    rowFrame_length_le
      (boundaryFlagOutputRow first second)
      bound (by
        simpa [bound, boundaryFlagOutputRow,
          FirstStorage.row, offsetRowTarget] using
            hboundaryFlag)
  change
    (portOutputTail first second).length ≤ bound at hport
  change
    (outputWord first second).length ≤
      64 * (bound + 1)
  unfold outputWord fixedPrefixOutput
    scalarSumPrefix scalarSumFrame
    fixedRowOutputPrefix
  simp only [List.length_append]
  omega

/-! ## Imported-client time bounds -/

theorem scalarClientTime_le
    (first second : RecordWords)
    (field : ScalarField) :
    scalarWitness.time.eval
          (scalarInputBits
            (FirstStorage.scalarWord first field,
              FirstStorage.scalarWord second field)).length ≤
      scalarWitness.time.eval
        (clientInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  apply polynomial_eval_mono scalarWitness.time
  exact
    (scalarInputBits_length_le_source
      first second field).trans
      (sourceInputPolynomial_le_client
        (inputEncoding.size (first, second)))

theorem attachmentClientTime_le
    (first second : RecordWords) :
    attachmentShiftWitness.time.eval
          (attachmentShiftInputBits
            ((first.vertexCount, first.boundaryCount),
              second.attach)).length ≤
      attachmentShiftWitness.time.eval
        (clientInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  apply polynomial_eval_mono attachmentShiftWitness.time
  exact
    (attachmentInputBits_length_le_source
      first second).trans
      (sourceInputPolynomial_le_client
        (inputEncoding.size (first, second)))

theorem rowOffsetClientTime_le
    (first second : RecordWords)
    (field : OffsetRowField) :
    rowOffsetWitness.time.eval
          (rowOffsetInputBits
            (first.flagCount,
              FirstStorage.row second
                (offsetRowTarget field))).length ≤
      rowOffsetWitness.time.eval
        (clientInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  apply polynomial_eval_mono rowOffsetWitness.time
  exact
    (rowOffsetInputBits_length_le_source
      first second field).trans
      (sourceInputPolynomial_le_client
        (inputEncoding.size (first, second)))

theorem tableOffsetClientTime_le
    (first second : RecordWords) :
    tableOffsetWitness.time.eval
          (tableOffsetInputBits
            (first.flagCount, second.portFlag)).length ≤
      tableOffsetWitness.time.eval
        (clientInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  apply polynomial_eval_mono tableOffsetWitness.time
  exact
    (tableOffsetInputBits_length_le_source
      first second).trans
      (sourceInputPolynomial_le_client
        (inputEncoding.size (first, second)))

theorem attachmentAppendClientTime_le
    (first second : RecordWords) :
    rowAppendWitness.time.eval
          (rowAppendInputBits
            (first.attach,
              TM2BinaryAttachmentShiftRow.shiftRowWords
                ((first.vertexCount,
                    first.boundaryCount),
                  second.attach))).length ≤
      rowAppendWitness.time.eval
        (clientInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  exact polynomial_eval_mono rowAppendWitness.time
    (attachmentAppendInputBits_length_le_client
      first second)

theorem offsetRowAppendClientTime_le
    (first second : RecordWords)
    (field : OffsetRowField) :
    rowAppendWitness.time.eval
          (rowAppendInputBits
            (FirstStorage.row first
                (offsetRowTarget field),
              TM2BinaryAdditionRow.addOffsetWords
                (first.flagCount,
                  FirstStorage.row second
                    (offsetRowTarget field)))).length ≤
      rowAppendWitness.time.eval
        (clientInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  exact polynomial_eval_mono rowAppendWitness.time
    (offsetRowAppendInputBits_length_le_client
      first second field)

theorem arityAppendClientTime_le
    (first second : RecordWords) :
    rowAppendWitness.time.eval
          (rowAppendInputBits
            (first.arity, second.arity)).length ≤
      rowAppendWitness.time.eval
        (clientInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  exact polynomial_eval_mono rowAppendWitness.time
    (arityAppendInputBits_length_le_client
      first second)

theorem tableAppendClientTime_le
    (first second : RecordWords) :
    tableAppendWitness.time.eval
          (tableAppendInputBits
            (first.portFlag,
              TM2BinaryAdditionTable.addOffsetTableWords
                (first.flagCount,
                  second.portFlag))).length ≤
      tableAppendWitness.time.eval
        (clientInputPolynomial.eval
          (inputEncoding.size (first, second))) := by
  exact polynomial_eval_mono tableAppendWitness.time
    (tableAppendInputBits_length_le_client
      first second)

/-! ## Public time polynomial -/

/-- The six imported time polynomials, evaluated at their common input
envelope, plus a linear allowance for all host routing, framing, cleanup,
and final output reversal. -/
noncomputable def timePolynomial : Polynomial ℕ :=
  Polynomial.C 4 *
      scalarWitness.time.comp clientInputPolynomial +
    attachmentShiftWitness.time.comp clientInputPolynomial +
    Polynomial.C 2 *
      rowOffsetWitness.time.comp clientInputPolynomial +
    tableOffsetWitness.time.comp clientInputPolynomial +
    Polynomial.C 4 *
      rowAppendWitness.time.comp clientInputPolynomial +
    tableAppendWitness.time.comp clientInputPolynomial +
    Polynomial.C 1024 *
      (clientInputPolynomial + 1)

@[simp]
theorem timePolynomial_eval
    (inputSize : ℕ) :
    timePolynomial.eval inputSize =
      4 * scalarWitness.time.eval
          (clientInputPolynomial.eval inputSize) +
        attachmentShiftWitness.time.eval
          (clientInputPolynomial.eval inputSize) +
        2 * rowOffsetWitness.time.eval
          (clientInputPolynomial.eval inputSize) +
        tableOffsetWitness.time.eval
          (clientInputPolynomial.eval inputSize) +
        4 * rowAppendWitness.time.eval
          (clientInputPolynomial.eval inputSize) +
        tableAppendWitness.time.eval
          (clientInputPolynomial.eval inputSize) +
        1024 *
          (clientInputPolynomial.eval inputSize + 1) := by
  simp [timePolynomial]

/-- The exact transition count from `Run.lean` is bounded by the displayed
public polynomial in the complete encoded pair length. -/
theorem runTime_le
    (first second : RecordWords) :
    runTime first second ≤
      timePolynomial.eval
        (inputEncoding.size (first, second)) := by
  let inputSize :=
    inputEncoding.size (first, second)
  let clientSize :=
    clientInputPolynomial.eval inputSize

  have hInput := inputSize_le_client first second
  change inputSize ≤ clientSize at hInput

  have hComponent :=
    RecordWords.firstComponent_length_le_inputSize
      first second
  change
    (RecordWords.componentWord first).length ≤
      inputSize at hComponent

  have hFirstFlag :=
    firstScalarWord_length_le_inputSize
      first second .flagCount
  have hFirstVertex :=
    firstScalarWord_length_le_inputSize
      first second .vertexCount
  have hFirstBoundary :=
    firstScalarWord_length_le_inputSize
      first second .boundaryCount
  have hFirstCircles :=
    firstScalarWord_length_le_inputSize
      first second .circles
  change first.flagCount.length ≤ inputSize at hFirstFlag
  change first.vertexCount.length ≤ inputSize at hFirstVertex
  change
    first.boundaryCount.length ≤ inputSize at hFirstBoundary
  change first.circles.length ≤ inputSize at hFirstCircles

  have hSecondFlag :=
    secondScalarWord_length_le_inputSize
      first second .flagCount
  have hSecondVertex :=
    secondScalarWord_length_le_inputSize
      first second .vertexCount
  have hSecondBoundary :=
    secondScalarWord_length_le_inputSize
      first second .boundaryCount
  have hSecondCircles :=
    secondScalarWord_length_le_inputSize
      first second .circles
  change second.flagCount.length ≤ inputSize at hSecondFlag
  change second.vertexCount.length ≤ inputSize at hSecondVertex
  change
    second.boundaryCount.length ≤ inputSize at hSecondBoundary
  change second.circles.length ≤ inputSize at hSecondCircles

  have hFirstAttach :=
    firstRowSize_add_one_le_inputSize
      first second .attach
  have hFirstPairing :=
    firstRowSize_add_one_le_inputSize
      first second .pairing
  have hFirstArity :=
    firstRowSize_add_one_le_inputSize
      first second .arity
  have hFirstBoundaryFlag :=
    firstRowSize_add_one_le_inputSize
      first second .boundaryFlag
  change
    RecordWords.rowEncoding.size first.attach + 1 ≤
      inputSize at hFirstAttach
  change
    RecordWords.rowEncoding.size first.pairing + 1 ≤
      inputSize at hFirstPairing
  change
    RecordWords.rowEncoding.size first.arity + 1 ≤
      inputSize at hFirstArity
  change
    RecordWords.rowEncoding.size first.boundaryFlag + 1 ≤
      inputSize at hFirstBoundaryFlag

  have hSecondAttach :=
    secondRowSize_add_one_le_inputSize
      first second .attach
  have hSecondPairing :=
    secondRowSize_add_one_le_inputSize
      first second .pairing
  have hSecondArity :=
    secondRowSize_add_one_le_inputSize
      first second .arity
  have hSecondBoundaryFlag :=
    secondRowSize_add_one_le_inputSize
      first second .boundaryFlag
  change
    RecordWords.rowEncoding.size second.attach + 1 ≤
      inputSize at hSecondAttach
  change
    RecordWords.rowEncoding.size second.pairing + 1 ≤
      inputSize at hSecondPairing
  change
    RecordWords.rowEncoding.size second.arity + 1 ≤
      inputSize at hSecondArity
  change
    RecordWords.rowEncoding.size second.boundaryFlag + 1 ≤
      inputSize at hSecondBoundaryFlag

  have hFirstTail :=
    firstTailSize_le_inputSize first second
  have hSecondTail :=
    secondTailSize_le_inputSize first second
  change
    (RecordWords.tailEncoding first).length ≤
      inputSize at hFirstTail
  change
    (RecordWords.tailEncoding second).length ≤
      inputSize at hSecondTail

  have hFlagResult :=
    scalarResult_length_le_client
      first second .flagCount
  have hVertexResult :=
    scalarResult_length_le_client
      first second .vertexCount
  have hBoundaryResult :=
    scalarResult_length_le_client
      first second .boundaryCount
  have hCirclesResult :=
    scalarResult_length_le_client
      first second .circles
  change
    (TM2BinaryAddition.sumWords false
      (first.flagCount, second.flagCount)).length ≤
        clientSize at hFlagResult
  change
    (TM2BinaryAddition.sumWords false
      (first.vertexCount, second.vertexCount)).length ≤
        clientSize at hVertexResult
  change
    (TM2BinaryAddition.sumWords false
      (first.boundaryCount,
        second.boundaryCount)).length ≤
        clientSize at hBoundaryResult
  change
    (TM2BinaryAddition.sumWords false
      (first.circles, second.circles)).length ≤
        clientSize at hCirclesResult

  have hAttachmentShift :=
    attachmentResultSize_le_client first second
  have hPairingShift :=
    rowOffsetResultSize_le_client
      first second .pairing
  have hBoundaryFlagShift :=
    rowOffsetResultSize_le_client
      first second .boundaryFlag
  have hTableShift :=
    tableOffsetResultSize_le_client first second
  change
    RecordWords.rowEncoding.size
      (TM2BinaryAttachmentShiftRow.shiftRowWords
        ((first.vertexCount, first.boundaryCount),
          second.attach)) ≤ clientSize at hAttachmentShift
  change
    RecordWords.rowEncoding.size
      (TM2BinaryAdditionRow.addOffsetWords
        (first.flagCount, second.pairing)) ≤
          clientSize at hPairingShift
  change
    RecordWords.rowEncoding.size
      (TM2BinaryAdditionRow.addOffsetWords
        (first.flagCount, second.boundaryFlag)) ≤
          clientSize at hBoundaryFlagShift
  change
    (listBitEncoding RecordWords.rowEncoding).size
      (TM2BinaryAdditionTable.addOffsetTableWords
        (first.flagCount, second.portFlag)) ≤
          clientSize at hTableShift

  have hAttachmentOutput :=
    attachmentOutputRowSize_le_client first second
  have hPairingOutput :=
    offsetRowOutputSize_le_client
      first second .pairing
  have hArityOutput :=
    arityOutputRowSize_le_client first second
  have hBoundaryFlagOutput :=
    offsetRowOutputSize_le_client
      first second .boundaryFlag
  have hTableOutput :=
    tableOutputSize_le_client first second
  change
    RecordWords.rowEncoding.size
      (first.attach ++
        TM2BinaryAttachmentShiftRow.shiftRowWords
          ((first.vertexCount, first.boundaryCount),
            second.attach)) ≤ clientSize at hAttachmentOutput
  change
    RecordWords.rowEncoding.size
      (first.pairing ++
        TM2BinaryAdditionRow.addOffsetWords
          (first.flagCount, second.pairing)) ≤
            clientSize at hPairingOutput
  change
    RecordWords.rowEncoding.size
      (first.arity ++ second.arity) ≤
        clientSize at hArityOutput
  change
    RecordWords.rowEncoding.size
      (first.boundaryFlag ++
        TM2BinaryAdditionRow.addOffsetWords
          (first.flagCount, second.boundaryFlag)) ≤
            clientSize at hBoundaryFlagOutput
  change
    (listBitEncoding RecordWords.rowEncoding).size
      (first.portFlag ++
        TM2BinaryAdditionTable.addOffsetTableWords
          (first.flagCount, second.portFlag)) ≤
            clientSize at hTableOutput

  have hOutput := outputWord_length_le first second
  change
    (outputWord first second).length ≤
      64 * (clientSize + 1) at hOutput

  have hScalarFlag :=
    scalarClientTime_le first second .flagCount
  have hScalarVertex :=
    scalarClientTime_le first second .vertexCount
  have hScalarBoundary :=
    scalarClientTime_le first second .boundaryCount
  have hScalarCircles :=
    scalarClientTime_le first second .circles
  change
    scalarWitness.time.eval
        (scalarInputBits
          (first.flagCount, second.flagCount)).length ≤
      scalarWitness.time.eval clientSize at hScalarFlag
  change
    scalarWitness.time.eval
        (scalarInputBits
          (first.vertexCount, second.vertexCount)).length ≤
      scalarWitness.time.eval clientSize at hScalarVertex
  change
    scalarWitness.time.eval
        (scalarInputBits
          (first.boundaryCount,
            second.boundaryCount)).length ≤
      scalarWitness.time.eval clientSize at hScalarBoundary
  change
    scalarWitness.time.eval
        (scalarInputBits
          (first.circles, second.circles)).length ≤
      scalarWitness.time.eval clientSize at hScalarCircles

  have hAttachmentTime :=
    attachmentClientTime_le first second
  have hPairingOffsetTime :=
    rowOffsetClientTime_le first second .pairing
  have hBoundaryOffsetTime :=
    rowOffsetClientTime_le first second .boundaryFlag
  have hTableOffsetTime :=
    tableOffsetClientTime_le first second
  change
    attachmentShiftWitness.time.eval
        (attachmentShiftInputBits
          ((first.vertexCount, first.boundaryCount),
            second.attach)).length ≤
      attachmentShiftWitness.time.eval
        clientSize at hAttachmentTime
  change
    rowOffsetWitness.time.eval
        (rowOffsetInputBits
          (first.flagCount, second.pairing)).length ≤
      rowOffsetWitness.time.eval
        clientSize at hPairingOffsetTime
  change
    rowOffsetWitness.time.eval
        (rowOffsetInputBits
          (first.flagCount, second.boundaryFlag)).length ≤
      rowOffsetWitness.time.eval
        clientSize at hBoundaryOffsetTime
  change
    tableOffsetWitness.time.eval
        (tableOffsetInputBits
          (first.flagCount, second.portFlag)).length ≤
      tableOffsetWitness.time.eval
        clientSize at hTableOffsetTime

  have hAttachmentAppendTime :=
    attachmentAppendClientTime_le first second
  have hPairingAppendTime :=
    offsetRowAppendClientTime_le
      first second .pairing
  have hArityAppendTime :=
    arityAppendClientTime_le first second
  have hBoundaryAppendTime :=
    offsetRowAppendClientTime_le
      first second .boundaryFlag
  have hTableAppendTime :=
    tableAppendClientTime_le first second
  change
    rowAppendWitness.time.eval
        (rowAppendInputBits
          (first.attach,
            TM2BinaryAttachmentShiftRow.shiftRowWords
              ((first.vertexCount,
                  first.boundaryCount),
                second.attach))).length ≤
      rowAppendWitness.time.eval
        clientSize at hAttachmentAppendTime
  change
    rowAppendWitness.time.eval
        (rowAppendInputBits
          (first.pairing,
            TM2BinaryAdditionRow.addOffsetWords
              (first.flagCount, second.pairing))).length ≤
      rowAppendWitness.time.eval
        clientSize at hPairingAppendTime
  change
    rowAppendWitness.time.eval
        (rowAppendInputBits
          (first.arity, second.arity)).length ≤
      rowAppendWitness.time.eval
        clientSize at hArityAppendTime
  change
    rowAppendWitness.time.eval
        (rowAppendInputBits
          (first.boundaryFlag,
            TM2BinaryAdditionRow.addOffsetWords
              (first.flagCount,
                second.boundaryFlag))).length ≤
      rowAppendWitness.time.eval
        clientSize at hBoundaryAppendTime
  change
    tableAppendWitness.time.eval
        (tableAppendInputBits
          (first.portFlag,
            TM2BinaryAdditionTable.addOffsetTableWords
              (first.flagCount,
                second.portFlag))).length ≤
      tableAppendWitness.time.eval
        clientSize at hTableAppendTime

  rw [timePolynomial_eval]
  change
    runTime first second ≤
      4 * scalarWitness.time.eval clientSize +
        attachmentShiftWitness.time.eval clientSize +
        2 * rowOffsetWitness.time.eval clientSize +
        tableOffsetWitness.time.eval clientSize +
        4 * rowAppendWitness.time.eval clientSize +
        tableAppendWitness.time.eval clientSize +
        1024 * (clientSize + 1)
  unfold runTime fixedPrefixTime prefixTime
    publicFirstTime firstRetentionTime
    firstScalarSequenceTime firstRowSequenceTime
    scalarSequenceTime scalarFieldTime
    fixedRowSequenceTime attachmentFieldTime
    attachmentShiftRoundTripTime
    offsetRowFieldTime rowOffsetRoundTripTime
    arityFieldTime rowAppendRoundTripTime
    portFieldTime tableOffsetRoundTripTime
    tableAppendRoundTripTime finishTime
    scalarCleanupTime listCleanupTime
  simp only [List.length_reverse,
    BitEncoding.size] at *
  simp only [FirstStorage.listWord,
    FirstStorage.row, offsetRowTarget,
    RecordWords.tailEncoding] at *
  omega

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
