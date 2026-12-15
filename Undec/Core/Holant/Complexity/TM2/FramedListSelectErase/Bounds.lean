module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase.Run
import Mathlib.Tactic.Ring

/-!
# Bit bounds for framed-list select/erase

All bounds in this module are expressed in physical encoded lengths.  The
scan visits at most one iteration per list frame; each retained frame makes
one predecessor call whose cost is linear in the original binary index
word.  This yields a concrete quadratic majorant.

The output-size proof separately records that erasure cannot enlarge a
framed list and that any selected payload already occurs inside the input
list encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

/-- Consuming one semantic frame takes exactly its physical bit length. -/
theorem frameScanTime_eq_elementLength
    {α : Type*}
    (encoding : BitEncoding α)
    (value : α) :
    frameScanTime (encoding.encode value) =
      (framedListElement encoding value).length := by
  simp [frameScanTime, framedListElement]

/-- The stored body is no longer than its complete list encoding. -/
theorem framedListBody_length_le_size
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α) :
    (framedListBody encoding values).length ≤
      (listBitEncoding encoding).size values := by
  simp [BitEncoding.size,
    listBitEncoding_encode_eq_body]

/-- The physical scan is bounded by the complete list word plus one
uniform predecessor allowance per physical element frame. -/
theorem scanTime_le
    {α : Type*}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) :
    scanTime encoding index values ≤
      (listBitEncoding encoding).size values +
        values.length *
          (2 * natBitEncoding.size index + 4) + 1 := by
  induction values generalizing index with
  | nil =>
      simp [scanTime, listBitEncoding_size,
        listEncodingTokenCount]
  | cons value values induction =>
      cases index with
      | zero =>
          have sizeEq :
              (listBitEncoding encoding).size
                  (value :: values) =
                frameScanTime (encoding.encode value) +
                  (listBitEncoding encoding).size values := by
            simp [BitEncoding.size,
              listBitEncoding_encode_cons,
              frameScanTime_eq_elementLength]
          rw [scanTime, sizeEq]
          calc
            1 + frameScanTime (encoding.encode value) +
                  (listBitEncoding encoding).size values =
                frameScanTime (encoding.encode value) +
                  (listBitEncoding encoding).size values + 1 := by
              omega
            _ ≤
                (frameScanTime (encoding.encode value) +
                    (listBitEncoding encoding).size values) +
                  (value :: values).length *
                    (2 * natBitEncoding.size 0 + 4) + 1 :=
              Nat.add_le_add_right
                (Nat.le_add_right _ _) 1
      | succ index =>
          have sizeMono :
              natBitEncoding.size index ≤
                natBitEncoding.size (index + 1) :=
            natBitEncoding_size_mono (Nat.le_succ index)
          have factorMono :
              2 * natBitEncoding.size index + 4 ≤
                2 * natBitEncoding.size (index + 1) + 4 := by
            omega
          have productMono :
              values.length *
                    (2 * natBitEncoding.size index + 4) ≤
                values.length *
                    (2 * natBitEncoding.size (index + 1) + 4) :=
            Nat.mul_le_mul_left values.length factorMono
          have tailBound :
              scanTime encoding index values ≤
                (listBitEncoding encoding).size values +
                  values.length *
                    (2 * natBitEncoding.size (index + 1) + 4) +
                      1 :=
            (induction index).trans
              (Nat.add_le_add_right
                (Nat.add_le_add_left productMono
                  ((listBitEncoding encoding).size values))
                1)
          have decrementBound :
              decrementTime
                    (natBitEncoding.encode (index + 1)) ≤
                2 * natBitEncoding.size (index + 1) + 3 := by
            simpa [BitEncoding.size] using
              (decrementTime_le
                (natBitEncoding.encode (index + 1)))
          have sizeEq :
              (listBitEncoding encoding).size
                  (value :: values) =
                frameScanTime (encoding.encode value) +
                  (listBitEncoding encoding).size values := by
            simp [BitEncoding.size,
              listBitEncoding_encode_cons,
              frameScanTime_eq_elementLength]
          rw [scanTime, sizeEq]
          calc
            1 + frameScanTime (encoding.encode value) +
                    decrementTime
                      (natBitEncoding.encode (index + 1)) +
                  scanTime encoding index values
                ≤
              1 + frameScanTime (encoding.encode value) +
                    (2 * natBitEncoding.size (index + 1) + 3) +
                  ((listBitEncoding encoding).size values +
                    values.length *
                      (2 * natBitEncoding.size (index + 1) + 4) +
                        1) := by
                omega
            _ =
              frameScanTime (encoding.encode value) +
                    (listBitEncoding encoding).size values +
                  (value :: values).length *
                    (2 * natBitEncoding.size (index + 1) + 4) +
                  1 := by
                simp only [List.length_cons]
                ring

/-- The optional selected word is bounded by one more than the complete
input list word. -/
theorem selectedOption_size_le
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α)
    (index : ℕ) :
    (optionBitEncoding encoding).size values[index]? ≤
      (listBitEncoding encoding).size values + 1 := by
  by_cases hindex : index < values.length
  · rw [List.getElem?_eq_getElem hindex,
      optionBitEncoding_size_some]
    exact Nat.add_le_add_right
      (elementSize_le_listBitEncodingSize encoding
        (List.getElem_mem hindex)) 1
  · rw [List.getElem?_eq_none
      (Nat.le_of_not_gt hindex),
      optionBitEncoding_size_none]
    omega

/-- Final index cleanup and output emission are linear in words already
bounded by the public input components. -/
theorem finishTime_le
    {α : Type*}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) :
    finishTime encoding index values ≤
      natBitEncoding.size index +
        2 * (listBitEncoding encoding).size values + 5 := by
  by_cases hindex : index < values.length
  · rw [finishTime, ite_eq_left hindex]
    have selectedBound :=
      selectedOption_size_le encoding values index
    have erasedBodyBound :
        (framedListBody encoding
            (values.eraseIdx index)).length ≤
          (listBitEncoding encoding).size values := by
      exact
        (framedListBody_length_eraseIdx_le
          encoding values index).trans
            (framedListBody_length_le_size encoding values)
    omega
  · rw [finishTime, ite_eq_right hindex]
    have residualBound :
        natBitEncoding.size (index - values.length) ≤
          natBitEncoding.size index :=
      natBitEncoding_size_mono (Nat.sub_le index values.length)
    have bodyBound :=
      framedListBody_length_le_size encoding values
    omega

/-- The exact full run fits a quadratic in the complete public product
length. -/
theorem selectEraseTime_le
    {α : Type*}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) :
    selectEraseTime encoding index values ≤
      7 * (inputEncoding encoding).size (index, values) +
        (inputEncoding encoding).size (index, values) *
          (2 * (inputEncoding encoding).size (index, values) + 4) +
        8 := by
  let indexSize := natBitEncoding.size index
  let listSize := (listBitEncoding encoding).size values
  let inputSize :=
    (inputEncoding encoding).size (index, values)
  have inputSizeEq :
      inputSize = 2 * indexSize + 1 + listSize := by
    simp [inputSize, indexSize, listSize]
  have indexLe : indexSize ≤ inputSize := by
    rw [inputSizeEq]
    omega
  have listLe : listSize ≤ inputSize := by
    rw [inputSizeEq]
    omega
  have lengthLe : values.length ≤ inputSize :=
    (length_le_listBitEncodingSize encoding values).trans listLe
  have factorLe :
      2 * indexSize + 4 ≤ 2 * inputSize + 4 := by
    omega
  have productLe :
      values.length * (2 * indexSize + 4) ≤
        inputSize * (2 * inputSize + 4) :=
    Nat.mul_le_mul lengthLe factorLe
  have scanBound :=
    scanTime_le encoding index values
  have finishBound :=
    finishTime_le encoding index values
  change
    scanTime encoding index values ≤
      listSize +
        values.length * (2 * indexSize + 4) + 1 at scanBound
  change
    finishTime encoding index values ≤
      indexSize + 2 * listSize + 5 at finishBound
  change
    3 * indexSize + 2 +
          scanTime encoding index values +
        finishTime encoding index values ≤
      7 * inputSize +
        inputSize * (2 * inputSize + 4) + 8
  omega

/-- Concrete quadratic time polynomial for bounded framed-list
selection/erasure. -/
noncomputable def selectEraseTimePolynomial :
    Polynomial ℕ :=
  7 * Polynomial.X +
    Polynomial.X * (2 * Polynomial.X + 4) + 8

@[simp]
theorem selectEraseTimePolynomial_eval
    (inputSize : ℕ) :
    selectEraseTimePolynomial.eval inputSize =
      7 * inputSize +
        inputSize * (2 * inputSize + 4) + 8 := by
  simp [selectEraseTimePolynomial]

/-- The encoded output grows at most affinely in the public product input
length. -/
theorem selectErase_size_le
    {α : Type*}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) :
    (outputEncoding encoding).size
        (selectEraseValues (index, values)) ≤
      3 * (inputEncoding encoding).size (index, values) + 3 := by
  have selectedBound :=
    selectedOption_size_le encoding values index
  have erasedBound :=
    listBitEncoding_size_eraseIdx_le encoding values index
  have listInput :
      (listBitEncoding encoding).size values ≤
        (inputEncoding encoding).size (index, values) := by
    simp only [inputEncoding, prodBitEncoding_size]
    omega
  simp only [outputEncoding, selectEraseValues,
    prodBitEncoding_size]
  omega

/-- Bounded framed-list selection/erasure has polynomial encoded-output
growth independently of the element encoding. -/
theorem selectErase_polynomialOutputSize
    {α : Type*}
    (encoding : BitEncoding α) :
    PolynomialOutputSize
      (inputEncoding encoding)
      (outputEncoding encoding)
      selectEraseValues := by
  refine ⟨3, 1, ?_⟩
  rintro ⟨index, values⟩
  have bound :=
    selectErase_size_le encoding index values
  simpa [Nat.mul_add] using bound

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
