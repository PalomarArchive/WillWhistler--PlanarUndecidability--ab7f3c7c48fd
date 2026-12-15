module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.FramedListLength.Scan
import Mathlib.Tactic.Ring

/-!
# Bit bounds for framed-list length

The exact run is bounded from physical data only.  A counter increment is
linear in the current binary word and hence at most linear in the number
of already scanned frames.  The outer scan has one iteration per physical
element frame, yielding the explicit quadratic majorant

```text
X + X(2X+2).
```

The binary output length is at most the represented list length, which is
itself bounded by the complete framed input length.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListLength

/-- Canonical successor cost is bounded by twice the represented natural
plus two.  This intentionally weak bound avoids using a decoded value as
an execution counter: it is only an arithmetic majorant of the already
proved physical-word run. -/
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
  exact physical.trans
    (by omega)

/-- Recursive scan time from an arbitrary offset is bounded by the
physical list length plus a uniform allowance for every physical frame. -/
theorem listLengthTime_le
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α)
    (offset : ℕ) :
    listLengthTime encoding offset values ≤
      (inputEncoding encoding).size values +
        values.length *
          (2 * (offset + values.length) + 2) := by
  induction values generalizing offset with
  | nil =>
      simp [listLengthTime, inputEncoding,
        BitEncoding.size,
        listBitEncoding_encode_nil]
  | cons value values induction =>
      have tailBound :=
        induction (offset + 1)
      have incrementBound :=
        incrementTime_encodeNat_le offset
      have offsetIdentity :
          2 * (offset + 1 + values.length) + 2 =
            2 * (offset + (value :: values).length) + 2 := by
        simp only [List.length_cons]
        omega
      rw [offsetIdentity] at tailBound
      have uniformIncrement :
          incrementTime
              (natBitEncoding.encode offset) ≤
            2 * (offset +
                (value :: values).length) + 2 := by
        simp only [List.length_cons]
        omega
      have inputSize :
          (inputEncoding encoding).size
              (value :: values) =
            (framedListElement
                encoding value).length +
              (inputEncoding encoding).size values := by
        simp [inputEncoding, BitEncoding.size,
          listBitEncoding_encode_cons]
      have elementIdentity :
          elementTime
              (encoding.encode value) offset =
            (framedListElement
                encoding value).length +
              incrementTime
                (natBitEncoding.encode offset) := by
        simp [elementTime, framedListElement]
      rw [listLengthTime, elementIdentity]
      calc
        (framedListElement encoding value).length +
                incrementTime
                    (natBitEncoding.encode offset) +
              listLengthTime encoding (offset + 1) values
            ≤
          (framedListElement encoding value).length +
                (2 * (offset +
                    (value :: values).length) + 2) +
              ((inputEncoding encoding).size values +
                values.length *
                  (2 * (offset +
                    (value :: values).length) + 2)) :=
          Nat.add_le_add
            (Nat.add_le_add_left uniformIncrement _)
            tailBound
        _ =
          (inputEncoding encoding).size
                (value :: values) +
              (value :: values).length *
                (2 * (offset +
                  (value :: values).length) + 2) := by
          rw [inputSize]
          simp only [List.length_cons]
          ring

/-- The complete zero-offset run fits a polynomial expressed solely in
the complete framed input length. -/
theorem lengthTime_le
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α) :
    listLengthTime encoding 0 values ≤
      (inputEncoding encoding).size values +
        (inputEncoding encoding).size values *
          (2 * (inputEncoding encoding).size values +
            2) := by
  let inputSize :=
    (inputEncoding encoding).size values
  have scanBound :=
    listLengthTime_le encoding values 0
  have frameCount :
      values.length ≤ inputSize := by
    exact
      length_le_listBitEncodingSize
        encoding values
  have perFrame :
      2 * values.length + 2 ≤
        2 * inputSize + 2 := by
    omega
  have productBound :
      values.length * (2 * values.length + 2) ≤
        inputSize * (2 * inputSize + 2) :=
    Nat.mul_le_mul frameCount perFrame
  change
    listLengthTime encoding 0 values ≤
      inputSize + inputSize * (2 * inputSize + 2)
  exact scanBound.trans
    (by
      change
        inputSize +
              values.length *
                (2 * (0 + values.length) + 2) ≤
          inputSize +
            inputSize * (2 * inputSize + 2)
      simpa using
        Nat.add_le_add_left productBound inputSize)

/-- Concrete time polynomial for physical framed-list length. -/
noncomputable def lengthTimePolynomial :
    Polynomial ℕ :=
  Polynomial.X +
    Polynomial.X *
      (2 * Polynomial.X + 2)

@[simp]
theorem lengthTimePolynomial_eval
    (inputSize : ℕ) :
    lengthTimePolynomial.eval inputSize =
      inputSize +
        inputSize * (2 * inputSize + 2) := by
  simp [lengthTimePolynomial]

/-- The canonical binary count is no longer than the complete framed
input. -/
theorem length_size_le_inputSize
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α) :
    outputEncoding.size (lengthValues values) ≤
      (inputEncoding encoding).size values := by
  have binarySize :
      outputEncoding.size (lengthValues values) ≤
        values.length := by
    change
      natBitEncoding.size values.length ≤
        values.length
    rw [natBitEncoding_size_eq_natSize]
    exact natSize_le_self values.length
  exact binarySize.trans
    (length_le_listBitEncodingSize
      encoding values)

/-- Physical framed-list length has polynomial encoded-output growth. -/
theorem length_polynomialOutputSize
    {α : Type*}
    (encoding : BitEncoding α) :
    PolynomialOutputSize
      (inputEncoding encoding)
      outputEncoding
      lengthValues := by
  refine ⟨1, 1, ?_⟩
  intro values
  have bound :=
    length_size_le_inputSize encoding values
  simpa using bound.trans
    (Nat.le_add_right
      ((inputEncoding encoding).size values) 1)

end Undec.Core.Holant.Complexity.TM2FramedListLength
