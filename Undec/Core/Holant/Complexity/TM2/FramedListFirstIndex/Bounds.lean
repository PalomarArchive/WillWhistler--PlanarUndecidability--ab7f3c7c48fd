module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.FramedListFirstIndex.Run
import Mathlib.Tactic.Ring

/-!
# Bit bounds for framed-list first index

The exact run is bounded only through physical encoded lengths.  A failed
comparison is linear in the current element, the retained target, and the
already moved target prefix.  A counter increment is linear in its
canonical binary word.  Since the outer recursion advances by one physical
frame, the complete run admits an explicit quadratic majorant in the
public product length.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListFirstIndex

/-- Failed comparison is linear in all three physical word fragments. -/
theorem comparisonFailureTime_le
    (elements targets : List Bool)
    (restored : ℕ) :
    comparisonFailureTime elements targets restored ≤
      3 * elements.length +
        3 * targets.length + restored + 4 := by
  induction elements generalizing targets restored with
  | nil =>
      cases targets with
      | nil =>
          simp [comparisonFailureTime]
      | cons target targets =>
          simp [comparisonFailureTime]
          omega
  | cons element elements induction =>
      cases targets with
      | nil =>
          simp [comparisonFailureTime]
          omega
      | cons target targets =>
          have tailBound :=
            induction targets (restored + 1)
          simp only [comparisonFailureTime,
            List.length_cons] at tailBound ⊢
          omega

/-- One physical frame-capture phase has exactly its encoded frame
length. -/
theorem frameScanTime_eq_elementLength
    (value : List Bool) :
    frameScanTime value =
      (framedListElement bitstringEncoding value).length := by
  simp [frameScanTime, framedListElement]

/-- Canonical increment is bounded linearly in the represented count. -/
theorem incrementTime_encodeNat_le
    (count : ℕ) :
    incrementTime (natBitEncoding.encode count) ≤
      2 * count + 2 := by
  have physical :=
    incrementTime_le
      (natBitEncoding.encode count)
  have binarySize :
      (natBitEncoding.encode count).length ≤ count := by
    change natBitEncoding.size count ≤ count
    rw [natBitEncoding_size_eq_natSize]
    exact natSize_le_self count
  exact physical.trans (by omega)

/-- Recursive scan time is bounded by three passes over the complete list
word plus one uniform comparison-and-increment allowance per physical
frame. -/
theorem firstIndexScanTime_le
    (target : List Bool)
    (values : List (List Bool))
    (offset : ℕ) :
    firstIndexScanTime target offset values ≤
      3 * (listBitEncoding bitstringEncoding).size values +
        target.length +
          values.length *
            (3 * target.length +
              2 * (offset + values.length) + 2) := by
  induction values generalizing offset with
  | nil =>
      simp [firstIndexScanTime,
        listBitEncoding_size,
        listEncodingTokenCount]
      omega
  | cons value values induction =>
      have sizeEq :
          (listBitEncoding bitstringEncoding).size
              (value :: values) =
            frameScanTime value +
              (listBitEncoding bitstringEncoding).size values := by
        simp [BitEncoding.size,
          listBitEncoding_encode_cons,
          frameScanTime_eq_elementLength]
      by_cases hequal : value = target
      · rw [firstIndexScanTime, ite_eq_left hequal, sizeEq]
        have physical :
            frameScanTime value +
                  (3 * value.length + 2 +
                    (listBitEncoding bitstringEncoding).size values +
                      1) ≤
                3 *
                    (frameScanTime value +
                      (listBitEncoding bitstringEncoding).size values) +
                  target.length := by
          simp [frameScanTime]
          omega
        exact physical.trans
          (Nat.le_add_right
            (3 *
                (frameScanTime value +
                  (listBitEncoding bitstringEncoding).size values) +
              target.length)
            ((value :: values).length *
              (3 * target.length +
                2 * (offset + (value :: values).length) + 2)))
      · have tailBound :=
          induction (offset + 1)
        have offsetIdentity :
            offset + 1 + values.length =
              offset + (value :: values).length := by
          simp only [List.length_cons]
          omega
        rw [offsetIdentity] at tailBound
        have comparisonBound :
            comparisonFailureTime
                value.reverse target.reverse 0 ≤
              2 * frameScanTime value +
                3 * target.length := by
          have rawBound :=
            comparisonFailureTime_le
              value.reverse target.reverse 0
          simp only [List.length_reverse,
            Nat.add_zero] at rawBound
          exact rawBound.trans (by
            simp [frameScanTime]
            omega)
        have incrementBound :=
          incrementTime_encodeNat_le offset
        have allowance :
            3 * target.length + 2 * offset + 2 ≤
              3 * target.length +
                2 * (offset + (value :: values).length) + 2 := by
          omega
        rw [firstIndexScanTime, ite_eq_right hequal, sizeEq]
        calc
          frameScanTime value +
                (comparisonFailureTime
                    value.reverse target.reverse 0 +
                  incrementTime (natBitEncoding.encode offset) +
                    firstIndexScanTime target (offset + 1) values)
              ≤
            frameScanTime value +
                ((2 * frameScanTime value +
                    3 * target.length) +
                  (2 * offset + 2) +
                    (3 *
                        (listBitEncoding bitstringEncoding).size values +
                      target.length +
                        values.length *
                          (3 * target.length +
                            2 *
                              (offset +
                                (value :: values).length) +
                            2))) := by
              omega
          _ ≤
            3 *
                  (frameScanTime value +
                    (listBitEncoding bitstringEncoding).size values) +
              target.length +
                (value :: values).length *
                  (3 * target.length +
                    2 * (offset + (value :: values).length) + 2) := by
              simp only [List.length_cons, Nat.succ_mul]
              omega

/-- Complete exact runtime fits a concrete quadratic in the complete
public product length. -/
theorem firstIndexTime_le
    (target : List Bool)
    (values : List (List Bool)) :
    firstIndexTime target values ≤
      5 * inputEncoding.size (target, values) +
        inputEncoding.size (target, values) *
          (5 * inputEncoding.size (target, values) + 2) := by
  let targetSize := target.length
  let listSize :=
    (listBitEncoding bitstringEncoding).size values
  let inputSize :=
    inputEncoding.size (target, values)
  have inputSizeEq :
      inputSize = 2 * targetSize + 1 + listSize := by
    simp [inputSize, targetSize, listSize]
  have targetLe : targetSize ≤ inputSize := by
    rw [inputSizeEq]
    omega
  have listLe : listSize ≤ inputSize := by
    rw [inputSizeEq]
    omega
  have lengthLe : values.length ≤ inputSize :=
    (length_le_listBitEncodingSize
      bitstringEncoding values).trans listLe
  have factorLe :
      3 * targetSize + 2 * values.length + 2 ≤
        5 * inputSize + 2 := by
    omega
  have productLe :
      values.length *
            (3 * targetSize + 2 * values.length + 2) ≤
        inputSize * (5 * inputSize + 2) :=
    Nat.mul_le_mul lengthLe factorLe
  have scanBound :=
    firstIndexScanTime_le target values 0
  change
    firstIndexScanTime target 0 values ≤
      3 * listSize + targetSize +
        values.length *
          (3 * targetSize + 2 * (0 + values.length) + 2)
      at scanBound
  simp only [zero_add] at scanBound
  have scanLe :
      firstIndexScanTime target 0 values ≤
        4 * inputSize +
          inputSize * (5 * inputSize + 2) := by
    calc
      firstIndexScanTime target 0 values
          ≤
        3 * listSize + targetSize +
          values.length *
            (3 * targetSize + 2 * values.length + 2) :=
        scanBound
      _ ≤
        4 * inputSize +
          inputSize * (5 * inputSize + 2) := by
        omega
  change
    2 * targetSize + 1 +
          firstIndexScanTime target 0 values ≤
      5 * inputSize +
        inputSize * (5 * inputSize + 2)
  have parseLe : 2 * targetSize + 1 ≤ inputSize := by
    rw [inputSizeEq]
    omega
  calc
    2 * targetSize + 1 +
          firstIndexScanTime target 0 values
        ≤
      inputSize +
        (4 * inputSize +
          inputSize * (5 * inputSize + 2)) :=
      Nat.add_le_add parseLe scanLe
    _ =
      5 * inputSize +
        inputSize * (5 * inputSize + 2) := by
      ring

/-- Concrete quadratic time polynomial for raw-word first occurrence. -/
noncomputable def firstIndexTimePolynomial :
    Polynomial ℕ :=
  5 * Polynomial.X +
    Polynomial.X * (5 * Polynomial.X + 2)

@[simp]
theorem firstIndexTimePolynomial_eval
    (inputSize : ℕ) :
    firstIndexTimePolynomial.eval inputSize =
      5 * inputSize +
        inputSize * (5 * inputSize + 2) := by
  simp [firstIndexTimePolynomial]

/-- `List.idxOf` never exceeds the physical number of list elements. -/
theorem idxOf_le_length
    (target : List Bool)
    (values : List (List Bool)) :
    values.idxOf target ≤ values.length := by
  induction values with
  | nil =>
      simp
  | cons value values induction =>
      by_cases hequal : value = target
      · rw [List.idxOf_cons_eq values hequal]
        simp
      · rw [List.idxOf_cons_ne values hequal]
        simp only [List.length_cons]
        omega

/-- The canonical binary result is no longer than the complete public
input word. -/
theorem firstIndex_size_le
    (target : List Bool)
    (values : List (List Bool)) :
    outputEncoding.size
        (firstIndexWords (target, values)) ≤
      inputEncoding.size (target, values) := by
  have binarySize :
      outputEncoding.size
          (firstIndexWords (target, values)) ≤
        values.idxOf target := by
    change
      natBitEncoding.size (values.idxOf target) ≤
        values.idxOf target
    rw [natBitEncoding_size_eq_natSize]
    exact natSize_le_self (values.idxOf target)
  have listBound :
      values.idxOf target ≤
        (listBitEncoding bitstringEncoding).size values :=
    (idxOf_le_length target values).trans
      (length_le_listBitEncodingSize
        bitstringEncoding values)
  have listInput :
      (listBitEncoding bitstringEncoding).size values ≤
        inputEncoding.size (target, values) := by
    simp [inputEncoding]
  exact binarySize.trans (listBound.trans listInput)

/-- Raw-word first occurrence has polynomial encoded-output growth. -/
theorem firstIndex_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding outputEncoding firstIndexWords := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨target, values⟩
  have bound :=
    firstIndex_size_le target values
  simpa using bound.trans
    (Nat.le_add_right
      (inputEncoding.size (target, values)) 1)

end Undec.Core.Holant.Complexity.TM2FramedListFirstIndex
