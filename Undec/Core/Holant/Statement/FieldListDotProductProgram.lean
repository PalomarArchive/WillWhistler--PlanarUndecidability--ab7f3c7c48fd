module

public import Undec.Core.Holant.Statement.FieldListSumProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListZipDefault
public import Undec.Core.Holant.Complexity.Structured.FramedListMap

/-!
# Polynomial-time dot products over a presented field

The first list controls the length and order. A missing second entry
contributes zero, so the program is total on arbitrary framed inputs.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Pair corresponding entries, multiply them, then sum the products. -/
noncomputable def Presentation.fieldListDotProductProgram :
    Program (List P.K × List P.K) P.K
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding))
      P.bitEncoding :=
  P.fieldListSum.comp
    ((mapFramedList P.multiplicationProgram).comp
      (zipFramedListsWithDefault
        P.bitEncoding P.bitEncoding 0))

@[simp] theorem Presentation.fieldListDotProductProgram_run
    (first second : List P.K) :
    P.fieldListDotProductProgram.run (first, second) =
      (first.mapIdx fun index value =>
        value * second[index]?.getD 0).sum := by
  simp [Presentation.fieldListDotProductProgram,
    List.mapIdx_eq_ofFn, List.map_ofFn,
    Function.comp_def]

theorem Presentation.fieldListDotProductProgram_run_zip
    (first second : List P.K)
    (hlength : first.length = second.length) :
    P.fieldListDotProductProgram.run (first, second) =
      ((first.zip second).map fun pair => pair.1 * pair.2).sum := by
  unfold Presentation.fieldListDotProductProgram
  simp only [Program.comp_run, P.fieldListSum_run,
    mapFramedList_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    P.bitEncoding P.bitEncoding 0 first second hlength]
  rfl

/-- In machine order, the dot product is a finite sum of indexed
entries, with a zero default for a short second row. -/
theorem Presentation.fieldListDotProductProgram_run_fin
    (first second : List P.K) :
    P.fieldListDotProductProgram.run (first, second) =
      ∑ k : Fin first.length,
        first.get k * second[k.val]?.getD 0 := by
  rw [P.fieldListDotProductProgram_run]
  simp only [List.mapIdx_eq_ofFn, Fin.sum_ofFn]

theorem Presentation.fieldListDotProductProgram_run_range
    (first second : List P.K) :
    P.fieldListDotProductProgram.run (first, second) =
      ∑ k ∈ Finset.range first.length,
        first[k]?.getD 0 * second[k]?.getD 0 := by
  rw [P.fieldListDotProductProgram_run_fin]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp

end Undec.Core.Holant.Statement
