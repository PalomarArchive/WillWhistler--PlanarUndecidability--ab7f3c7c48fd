module

public import Undec.Core.Holant.Statement.FieldListProductProgram
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Mathlib.Tactic

/-!
# Unary exponentiation in a fixed presented field

One physical unit marker pays for each multiplication factor. A
standard retained-word row writes the base value once per marker; the
already costed fixed-field list-product machine multiplies that row.
The complete repeated row and every prefix power have explicit
source-paid bit-size bounds.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

private theorem listEncodingTokenCount_replicate_field
    (value : P.K) (count : ℕ) :
    listEncodingTokenCount P.bitEncoding (List.replicate count value) =
      1 + count * (P.bitEncoding.size value + 1) := by
  induction count with
  | zero => simp [listEncodingTokenCount]
  | succ count ih =>
      simp only [List.replicate_succ, listEncodingTokenCount, ih,
        Nat.succ_mul]
      omega

/-- The repeated field row has a bilinear exact size formula. Both
factors are bounded by the encoded base and the marker-list size. -/
theorem Presentation.fieldPowerRepeatedRow_size
    (value : P.K) (markers : List Unit) :
    (listBitEncoding P.bitEncoding).size
        (List.replicate markers.length value) =
      2 * (1 + markers.length *
        (P.bitEncoding.size value + 1)) := by
  rw [listBitEncoding_size,
    listEncodingTokenCount_replicate_field]

/-- The field power's output size is polynomial in the source-paid
marker count and the base's encoded length. -/
theorem Presentation.fieldPowerMarkers_size_le
    (value : P.K) (markers : List Unit) :
    P.bitEncoding.size (value ^ markers.length) ≤
      P.variableProductCost *
        (1 + markers.length * (P.bitEncoding.size value + 1)) := by
  have h := P.variableListProduct_size_le
    (List.replicate markers.length value)
  simpa only [List.prod_replicate,
    listEncodingTokenCount_replicate_field] using h

/-- Every prefix accumulator of unary exponentiation fits the same
source-paid bound as the complete power. -/
theorem Presentation.fieldPowerPrefix_size_le
    (value : P.K) (markers : List Unit)
    (count : ℕ) (hcount : count ≤ markers.length) :
    P.bitEncoding.size (value ^ count) ≤
      P.variableProductCost *
        (1 + markers.length * (P.bitEncoding.size value + 1)) := by
  have h := P.fieldPowerMarkers_size_le value
    (List.replicate count ())
  simp only [List.length_replicate] at h
  apply h.trans
  gcongr

/-- Standard TM2 program for a field power with a unary marker-list
exponent. The base value is retained while the row machine reads each
marker, then the exact field-list product program multiplies the row. -/
noncomputable def Presentation.fieldPowerMarkersProgram :
    Program (P.K × List Unit) P.K
      (prodBitEncoding P.bitEncoding
        (listBitEncoding unitBitEncoding))
      P.bitEncoding :=
  P.fieldListProduct.comp
    (retainedWordRow
      (projectFirst P.bitEncoding unitBitEncoding))

@[simp] theorem Presentation.fieldPowerMarkersProgram_run
    (value : P.K) (markers : List Unit) :
    P.fieldPowerMarkersProgram.run (value, markers) =
      value ^ markers.length := by
  simp [Presentation.fieldPowerMarkersProgram,
    List.prod_replicate]

end Undec.Core.Holant.Statement
