module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5DiagonalCoefficientProgram
public import Undec.Core.Holant.Statement.FieldFirstNonzeroIndexProgram
public import Undec.Core.Holant.Complexity.Structured.FramedList
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListSplitAt
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Canonical rational coefficient rows

An interpolation machine produces a padded ascending coefficient row.  This
module removes its trailing zeros with a standard polynomial-time TM2 program.
The zero polynomial is represented by the singleton row `[0]`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

set_option maxHeartbeats 1000000

open Polynomial
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.Potts

local notation "Q" => ratBitEncoding
local notation "RatRow" => listBitEncoding Q

/-- The canonical ascending rational coefficient row, including `[0]` for zero. -/
def rationalDiagonalCurveCoefficients (polynomial : Polynomial ℚ) : List ℚ :=
  List.ofFn (fun index : Fin (polynomial.natDegree + 1) =>
    polynomial.coeff index.val)

@[simp] theorem rationalDiagonalCurveCoefficients_getElem
    (polynomial : Polynomial ℚ) (index : ℕ)
    (hindex : index < polynomial.natDegree + 1) :
    (rationalDiagonalCurveCoefficients polynomial)[index]'(by
      simpa [rationalDiagonalCurveCoefficients] using hindex) =
      polynomial.coeff index := by
  simp only [rationalDiagonalCurveCoefficients, List.getElem_ofFn]

/-- First nonzero position in a reversed rational row.  The scalar adapter
provides the fixed rational presentation expected by the field scanner. -/
noncomputable def rationalFirstNonzeroFromRightProgram :
    Program (List ℚ) ℕ RatRow natBitEncoding := by
  classical
  exact rationalPottsPresentation.fieldFirstNonzeroIndexProgram.comp
    ((mapFramedList rationalPottsPresentation.rationalScalarProgram).comp
      (reverseFramedList Q))

private theorem rationalScalar_run_id (value : ℚ) :
    rationalPottsPresentation.rationalScalarProgram.run value = value := by
  change (algebraMap ℚ ℚ) value = value
  simp

@[simp] theorem rationalFirstNonzeroFromRightProgram_run
    (row : List ℚ) :
    rationalFirstNonzeroFromRightProgram.run row =
      (row.reverse.map fun value => if value = 0 then 0 else 1).idxOf 1 := by
  classical
  simp only [rationalFirstNonzeroFromRightProgram, Program.comp_run,
    mapFramedList_run, reverseFramedList_run,
    Presentation.fieldFirstNonzeroIndexProgram_run]
  have hscalar : rationalPottsPresentation.rationalScalarProgram.run =
      (id : ℚ → ℚ) := by
    funext value
    exact rationalScalar_run_id value
  rw [hscalar]
  dsimp only [rationalPottsPresentation]
  congr 1
  rw [List.map_id]
  simp [List.map_reverse]
  intro value _
  split_ifs <;> simp_all <;> first | rfl | assumption

/-- Trim a framed rational coefficient row in low-to-high order.  The
`subtractSucc`/successor combination computes `max 1 (length - trailingZeros)`;
appending one zero before `take` also handles the empty input row. -/
noncomputable def trimRationalTrailingZerosProgram :
    Program (List ℚ) (List ℚ) RatRow RatRow := by
  let length := lengthFramedList Q
  let first := rationalFirstNonzeroFromRightProgram
  let keep := successor.comp (subtractSucc.comp (length.fanout first))
  let zero : Program (List ℚ) (List ℚ) RatRow RatRow :=
    constant RatRow RatRow [0]
  let padded := (appendFramedList Q).comp
    ((Program.identity RatRow).fanout zero)
  exact (takeFramedList Q).comp (keep.fanout padded)

@[simp] theorem trimRationalTrailingZerosProgram_run
    (row : List ℚ) :
    trimRationalTrailingZerosProgram.run row =
      (row ++ [0]).take
        (row.length -
          ((row.reverse.map fun value => if value = 0 then 0 else 1).idxOf 1 + 1) + 1) := by
  simp [trimRationalTrailingZerosProgram]

private theorem firstNonzeroFromRight_append_zeros
    (initial : List ℚ) (top : ℚ) (htop : top ≠ 0) (zeros : ℕ) :
    (((initial ++ [top] ++ List.replicate zeros 0).reverse.map
      fun value : ℚ => if value = 0 then (0 : ℕ) else 1).idxOf 1) = zeros := by
  classical
  have hflags :
      (List.replicate zeros (0 : ℕ)).idxOf 1 = zeros := by
    rw [List.idxOf_of_notMem]
    · simp
    · simp
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.map_append]
  rw [List.idxOf_append_of_notMem]
  · simp [htop]
  · simp

private theorem trimRationalTrailingZerosProgram_append_zeros
    (initial : List ℚ) (top : ℚ) (htop : top ≠ 0) (zeros : ℕ) :
    trimRationalTrailingZerosProgram.run
        (initial ++ [top] ++ List.replicate zeros 0) =
      initial ++ [top] := by
  rw [trimRationalTrailingZerosProgram_run,
    firstNonzeroFromRight_append_zeros initial top htop zeros]
  simp only [List.length_append, List.length_singleton,
    List.length_replicate]
  have hcount :
      (initial.length + 1 + zeros) - (zeros + 1) + 1 =
        initial.length + 1 := by omega
  rw [hcount]
  simpa [List.append_assoc] using
    (List.take_append_length
      (l₁ := initial ++ [top])
      (l₂ := List.replicate zeros (0 : ℚ) ++ [0]))

private theorem trimRationalTrailingZerosProgram_all_zero (count : ℕ) :
    trimRationalTrailingZerosProgram.run
        (List.replicate count (0 : ℚ)) = [0] := by
  rw [trimRationalTrailingZerosProgram_run]
  have hflag :
      ((List.replicate count (0 : ℚ)).reverse.map
          fun value : ℚ => if value = 0 then (0 : ℕ) else 1).idxOf 1 =
        count := by
    simp [List.idxOf_of_notMem]
  rw [hflag]
  have hcount : count - (count + 1) + 1 = 1 := by omega
  simp only [List.length_replicate, hcount]
  cases count with
  | zero => simp
  | succ count => simp [List.replicate_succ]

private theorem paddedRationalCoefficientRow_eq_append
    (polynomial : Polynomial ℚ) (length : ℕ)
    (hdegree : polynomial.natDegree + 1 ≤ length) :
    List.ofFn (fun index : Fin length => polynomial.coeff index.val) =
      rationalDiagonalCurveCoefficients polynomial ++
        List.replicate (length - (polynomial.natDegree + 1)) 0 := by
  apply List.ext_getElem
  · simp [rationalDiagonalCurveCoefficients]
    omega
  · intro index hleft hright
    by_cases hindex : index < polynomial.natDegree + 1
    · rw [List.getElem_ofFn, List.getElem_append_left]
      · exact (rationalDiagonalCurveCoefficients_getElem
          polynomial index hindex).symm
    · have htop : polynomial.natDegree < index := by omega
      rw [List.getElem_ofFn,
        List.getElem_append_right (by
          simpa [rationalDiagonalCurveCoefficients] using
            Nat.le_of_not_gt hindex)]
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt htop]

private theorem rationalDiagonalCurveCoefficients_last
    (polynomial : Polynomial ℚ) :
    rationalDiagonalCurveCoefficients polynomial =
      List.ofFn (fun index : Fin polynomial.natDegree =>
        polynomial.coeff index.val) ++
        [polynomial.coeff polynomial.natDegree] := by
  unfold rationalDiagonalCurveCoefficients
  rw [List.ofFn_succ_last]
  rfl

/-- A standard TM2 trims every sufficiently long ascending coefficient
row to the unique canonical rational coefficient row. -/
theorem trimRationalTrailingZerosProgram_coefficients
    (polynomial : Polynomial ℚ) (length : ℕ)
    (hdegree : polynomial.natDegree + 1 ≤ length) :
    trimRationalTrailingZerosProgram.run
        (List.ofFn (fun index : Fin length =>
          polynomial.coeff index.val)) =
      rationalDiagonalCurveCoefficients polynomial := by
  rw [paddedRationalCoefficientRow_eq_append polynomial length hdegree]
  by_cases hzero : polynomial = 0
  · subst polynomial
    simp only [Polynomial.natDegree_zero,
      rationalDiagonalCurveCoefficients, Polynomial.coeff_zero]
    simp
  · rw [rationalDiagonalCurveCoefficients_last]
    exact trimRationalTrailingZerosProgram_append_zeros
      _ _ (by simpa only [Polynomial.coeff_natDegree] using
        (Polynomial.leadingCoeff_ne_zero.mpr hzero)) _

end Undec.Core.Holant.Problem
