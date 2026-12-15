module

public import Undec.Core.Holant.Statement.FieldVectorRowUpdateProgram
public import Undec.Core.Holant.Statement.FieldInverseProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# One indexed exact pivot cancellation over a fixed presentation

A supplied numeric pivot index selects the target and source field
entries, divides them, and applies the variable-length row update.
The total machine uses zero defaults for out-of-range indices and
short source rows. Its semantic and input-paid bit-cost claims follow
from standard TM2 structured composition. Pivot search and iteration
over an arbitrary row list are later steps.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Cancel one supplied numeric pivot by exact fixed-field division
and a variable-length row update. -/
noncomputable def Presentation.fieldPivotCancelProgram :
    Program (ℕ × (List P.K × List P.K)) (List P.K)
      (prodBitEncoding natBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (listBitEncoding P.bitEncoding)))
      (listBitEncoding P.bitEncoding) := by
  let E := P.bitEncoding
  let L := listBitEncoding E
  let Rows := prodBitEncoding L L
  let Input := prodBitEncoding natBitEncoding Rows
  let index : Program (ℕ × (List P.K × List P.K)) ℕ
      Input natBitEncoding :=
    projectFirst natBitEncoding Rows
  let rows : Program (ℕ × (List P.K × List P.K))
      (List P.K × List P.K) Input Rows :=
    projectSecond natBitEncoding Rows
  let target : Program (ℕ × (List P.K × List P.K))
      (List P.K) Input L :=
    (projectFirst L L).comp rows
  let source : Program (ℕ × (List P.K × List P.K))
      (List P.K) Input L :=
    (projectSecond L L).comp rows
  let targetPivot : Program (ℕ × (List P.K × List P.K))
      P.K Input E :=
    (selectFramedListGetD E 0).comp (index.fanout target)
  let sourcePivot : Program (ℕ × (List P.K × List P.K))
      P.K Input E :=
    (selectFramedListGetD E 0).comp (index.fanout source)
  let coefficient := P.divisionProgram.comp
    (targetPivot.fanout sourcePivot)
  exact (P.fieldVectorRowUpdateProgram.comp
    (coefficient.fanout rows)).transport
      (fun input =>
        input.2.1.mapIdx fun i value =>
          value -
            (input.2.1[input.1]?.getD 0 /
              input.2.2[input.1]?.getD 0) *
              input.2.2[i]?.getD 0)
      (by intro input; rfl)

@[simp] theorem Presentation.fieldPivotCancelProgram_run
    (pivot : ℕ) (target source : List P.K) :
    P.fieldPivotCancelProgram.run (pivot, (target, source)) =
      target.mapIdx fun i value =>
        value -
          (target[pivot]?.getD 0 /
            source[pivot]?.getD 0) *
            source[i]?.getD 0 := rfl

theorem Presentation.fieldPivotCancelProgram_length
    (pivot : ℕ) (target source : List P.K) :
    (P.fieldPivotCancelProgram.run
      (pivot, (target, source))).length = target.length := by
  rw [P.fieldPivotCancelProgram_run]
  simp

theorem Presentation.fieldPivotCancelProgram_run_zip
    (pivot : ℕ) (target source : List P.K)
    (hlength : target.length = source.length) :
    P.fieldPivotCancelProgram.run (pivot, (target, source)) =
      (target.zip source).map fun pair =>
        pair.1 -
          (target[pivot]?.getD 0 /
            source[pivot]?.getD 0) * pair.2 := by
  rw [P.fieldPivotCancelProgram_run]
  apply List.ext_getElem
  · simp [List.length_zip, hlength]
  · intro index htarget hzip
    rw [List.getElem_mapIdx, List.getElem_map,
      List.getElem_zip]
    have htarget' : index < target.length := by
      simpa using htarget
    have hsource : index < source.length := by
      simpa only [← hlength] using htarget'
    simp [List.getElem?_eq_getElem hsource]

/-- The full encoded output row has a polynomial size bound in the
complete encoded numeric-pivot and two-row input. -/
theorem Presentation.fieldPivotCancel_inputPaidSize :
    ∃ constant exponent : ℕ,
      ∀ input : ℕ × (List P.K × List P.K),
        (listBitEncoding P.bitEncoding).size
            (P.fieldPivotCancelProgram.run input) ≤
          constant *
            ((prodBitEncoding natBitEncoding
              (prodBitEncoding (listBitEncoding P.bitEncoding)
                (listBitEncoding P.bitEncoding))).size input + 1) ^
              exponent :=
  P.fieldPivotCancelProgram.outputSize

end Undec.Core.Holant.Statement
