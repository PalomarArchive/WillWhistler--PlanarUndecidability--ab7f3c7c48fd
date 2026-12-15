module

public import Undec.Core.Holant.Statement.FieldArithmeticProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListZipDefault
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# One variable-length exact field-vector row update

For a fixed exact presentation, the program maps a scalar `c`, a
target vector `v`, and a source row `r` to `v - c • r`. The target
list supplies the physical positions. A missing source entry is zero,
making the program total on arbitrary framed inputs; equal-length
vectors have the usual coordinatewise row-operation semantics.

The program composes fixed-presentation field multiplication and
subtraction with the certified framed-list zip and retained-word map.
Its `Program` record contains a standard TM2 polynomial-time witness
and a polynomial bound in the complete encoded input word.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- One exact coordinate update, with the scalar supplied as an
encoded retained word. -/
noncomputable def Presentation.fieldRowUpdateEntryProgram :
    Program (P.K × (P.K × P.K)) P.K
      (prodBitEncoding P.bitEncoding
        (prodBitEncoding P.bitEncoding P.bitEncoding))
      P.bitEncoding := by
  let E := P.bitEncoding
  let Pair := prodBitEncoding E E
  let Input := prodBitEncoding E Pair
  let scalar : Program (P.K × (P.K × P.K)) P.K Input E :=
    projectFirst E Pair
  let entry : Program (P.K × (P.K × P.K)) (P.K × P.K) Input Pair :=
    projectSecond E Pair
  let target : Program (P.K × (P.K × P.K)) P.K Input E :=
    (projectFirst E E).comp entry
  let source : Program (P.K × (P.K × P.K)) P.K Input E :=
    (projectSecond E E).comp entry
  let scaled := P.multiplicationProgram.comp
    (scalar.fanout source)
  exact (P.subtractionProgram.comp
    (target.fanout scaled)).transport
      (fun input => input.2.1 - input.1 * input.2.2)
      (by intro input; rfl)

@[simp] theorem Presentation.fieldRowUpdateEntryProgram_run
    (scalar target source : P.K) :
    P.fieldRowUpdateEntryProgram.run
        (scalar, (target, source)) =
      target - scalar * source := rfl

/-- A complete variable-length row update. Its result has exactly
the target vector's length, even on a malformed shorter source row. -/
noncomputable def Presentation.fieldVectorRowUpdateProgram :
    Program (P.K × (List P.K × List P.K)) (List P.K)
      (prodBitEncoding P.bitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (listBitEncoding P.bitEncoding)))
      (listBitEncoding P.bitEncoding) := by
  let E := P.bitEncoding
  let L := listBitEncoding E
  let Rows := prodBitEncoding L L
  let Pair := prodBitEncoding E E
  let Input := prodBitEncoding E Rows
  let scalar : Program (P.K × (List P.K × List P.K)) P.K Input E :=
    projectFirst E Rows
  let rows : Program (P.K × (List P.K × List P.K))
      (List P.K × List P.K) Input Rows :=
    projectSecond E Rows
  let paired :=
    (zipFramedListsWithDefault E E 0).comp rows
  exact ((retainedWordRow P.fieldRowUpdateEntryProgram).comp
    (scalar.fanout paired)).transport
      (fun input => input.2.1.mapIdx fun index value =>
        value - input.1 * input.2.2[index]?.getD 0)
      (by
        intro input
        rcases input with ⟨c, v, r⟩
        simp [paired, scalar, rows,
          List.mapIdx_eq_ofFn]
        funext index
        exact P.fieldRowUpdateEntryProgram_run
          c v[index.val] (r[index.val]?.getD 0))

@[simp] theorem Presentation.fieldVectorRowUpdateProgram_run
    (scalar : P.K) (target source : List P.K) :
    P.fieldVectorRowUpdateProgram.run
        (scalar, (target, source)) =
      target.mapIdx fun index value =>
        value - scalar * source[index]?.getD 0 := rfl

theorem Presentation.fieldVectorRowUpdateProgram_length
    (scalar : P.K) (target source : List P.K) :
    (P.fieldVectorRowUpdateProgram.run
      (scalar, (target, source))).length = target.length := by
  rw [P.fieldVectorRowUpdateProgram_run]
  simp

/-- Equal physical lengths give the usual coordinatewise Gaussian
row operation, with no default entries. -/
theorem Presentation.fieldVectorRowUpdateProgram_run_zip
    (scalar : P.K) (target source : List P.K)
    (hlength : target.length = source.length) :
    P.fieldVectorRowUpdateProgram.run (scalar, (target, source)) =
      (target.zip source).map fun pair => pair.1 - scalar * pair.2 := by
  rw [P.fieldVectorRowUpdateProgram_run]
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

/-- Explicit output-bit certificate in the complete physical input
word, inherited from the composed standard TM2 program. -/
theorem Presentation.fieldVectorRowUpdate_inputPaidSize :
    ∃ constant exponent : ℕ,
      ∀ input : P.K × (List P.K × List P.K),
        (listBitEncoding P.bitEncoding).size
            (P.fieldVectorRowUpdateProgram.run input) ≤
          constant *
            ((prodBitEncoding P.bitEncoding
              (prodBitEncoding (listBitEncoding P.bitEncoding)
                (listBitEncoding P.bitEncoding))).size input + 1) ^
              exponent :=
  P.fieldVectorRowUpdateProgram.outputSize

end Undec.Core.Holant.Statement
