module

public import Undec.Core.Holant.Problem.TutteDiagonalShiftFoldCorrect
public import Undec.Core.Holant.Problem.TutteDiagonalMonicDivisionSize
public import Undec.Core.Holant.Problem.TutteDiagonalCurveDivisionBridge
public import Mathlib.Tactic

/-!
# Source-paid bit bound for the physical Horner shift

One Horner step appends one coefficient and increases the uniform
power-of-two magnitude exponent by at most one. Every consumed input
coefficient is already paid for by its original frame. Thus all
intermediate vectors fit the cubic cap printed by the physical fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "I" => intBitEncoding
local notation "IL" => listBitEncoding I

/-- Each Horner step appends exactly one coefficient. -/
theorem diagonalShiftStep_length
    (coefficient : ℤ) (ascending : List ℤ) :
    (diagonalShiftStep coefficient ascending).length =
      ascending.length + 1 := by
  induction ascending generalizing coefficient with
  | nil => simp
  | cons first rest ih =>
      rw [diagonalShiftStep_cons]
      simp only [List.length_cons, ih]

/-- A local Horner step at most doubles a uniform coefficient
magnitude bound. -/
theorem diagonalShiftStep_coefficientsWithin
    (B : ℕ) (coefficient : ℤ) (ascending : List ℤ)
    (hcoefficient : coefficient.natAbs ≤ 2 ^ B)
    (hascending : coefficientsWithin B ascending) :
    coefficientsWithin (B + 1)
      (diagonalShiftStep coefficient ascending) := by
  induction ascending generalizing coefficient with
  | nil =>
      intro value hmem
      simp only [diagonalShiftStep_nil, List.mem_singleton] at hmem
      subst value
      exact hcoefficient.trans (by rw [pow_succ]; omega)
  | cons first rest ih =>
      have hfirst : first.natAbs ≤ 2 ^ B :=
        hascending first (by simp)
      have hrest : coefficientsWithin B rest := by
        intro value hvalue
        exact hascending value (by simp [hvalue])
      intro value hmem
      rw [diagonalShiftStep_cons] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · calc
          (first + coefficient).natAbs ≤
            first.natAbs + coefficient.natAbs :=
              Int.natAbs_add_le first coefficient
          _ ≤ 2 ^ B + 2 ^ B := Nat.add_le_add
            hfirst hcoefficient
          _ = 2 ^ (B + 1) := by rw [pow_succ]; omega
      · exact ih first hfirst hrest value hmem

/-- Any Horner prefix has one state coefficient per consumed input
coefficient and gains at most one magnitude exponent per step. -/
private theorem diagonalShiftFold_stateAfter_bound
    (initial consumed : List ℤ) (B : ℕ)
    (hinitial : coefficientsWithin B initial)
    (hconsumed : coefficientsWithin B consumed) :
    (stateAfter diagonalShiftFoldStepProgram.run
        initial consumed).length =
      initial.length + consumed.length ∧
    coefficientsWithin (B + consumed.length)
      (stateAfter diagonalShiftFoldStepProgram.run
        initial consumed) := by
  induction consumed generalizing initial B with
  | nil =>
      simp only [stateAfter_nil, List.length_nil, Nat.add_zero]
      exact ⟨trivial, hinitial⟩
  | cons coefficient rest ih =>
      have hcoefficient : coefficient.natAbs ≤ 2 ^ B :=
        hconsumed coefficient (by simp)
      have hrest : coefficientsWithin B rest := by
        intro value hvalue
        exact hconsumed value (by simp [hvalue])
      let next := diagonalShiftFoldStepProgram.run
        (initial, coefficient)
      have hnext : coefficientsWithin (B + 1) next := by
        simpa only [next, diagonalShiftFoldStepProgram_run] using
          diagonalShiftStep_coefficientsWithin B
            coefficient initial hcoefficient hinitial
      have hrest' : coefficientsWithin (B + 1) rest :=
        coefficientsWithin_mono B (B + 1) rest
          (by omega) hrest
      obtain ⟨hlength, hbound⟩ := ih next (B + 1)
        hnext hrest'
      have hnextLength : next.length = initial.length + 1 := by
        simpa only [next, diagonalShiftFoldStepProgram_run] using
          diagonalShiftStep_length coefficient initial
      change
        (stateAfter diagonalShiftFoldStepProgram.run
          next rest).length =
            initial.length + (coefficient :: rest).length ∧
        coefficientsWithin (B + (coefficient :: rest).length)
          (stateAfter diagonalShiftFoldStepProgram.run next rest)
      constructor
      · rw [hlength, hnextLength]
        simp only [List.length_cons]
        omega
      · simpa only [List.length_cons, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using hbound

/-- Every ordinary prefix state fits the cubic cap derived from the
complete encoded coefficient list. -/
theorem diagonalShiftFold_prefix_size_le_source
    (descending consumed remaining : List ℤ)
    (hsplit : descending = consumed ++ remaining) :
    (IL).size
      (stateAfter diagonalShiftFoldStepProgram.run [] consumed) ≤
      100 * ((IL).size descending + 1) ^ 3 := by
  let S := (IL).size descending
  let state := stateAfter diagonalShiftFoldStepProgram.run
    [] consumed
  have hentry : coefficientsWithin S consumed := by
    intro value hvalue
    exact coefficientsWithin_listBitSize descending value
      (by rw [hsplit]; simp [hvalue])
  obtain ⟨hlength, hbound⟩ :=
    diagonalShiftFold_stateAfter_bound [] consumed S
      (by simp [coefficientsWithin]) hentry
  have hconsumedLength : consumed.length ≤ S := by
    have htotal := length_le_listBitEncodingSize I descending
    have hprefix : consumed.length ≤ descending.length := by
      rw [hsplit]
      simp
    exact hprefix.trans htotal
  have hstateLength : state.length ≤ S := by
    change state.length = 0 + consumed.length at hlength
    omega
  have hstateSize := listBitEncoding_size_le I state
    (S + consumed.length + 2)
    (by
      intro value hvalue
      exact intSize_le_of_natAbs_le_pow
        (S + consumed.length) value (hbound value hvalue))
  change (IL).size state ≤
    2 * (state.length * (S + consumed.length + 3) + 1)
      at hstateSize
  have hfactor : S + consumed.length + 3 ≤ 2 * S + 3 := by
    omega
  have hproduct :
      state.length * (S + consumed.length + 3) ≤
        S * (2 * S + 3) :=
    Nat.mul_le_mul hstateLength hfactor
  change (IL).size state ≤ 100 * (S + 1) ^ 3
  have hpoly :
      2 * (S * (2 * S + 3) + 1) ≤
        100 * (S + 1) ^ 3 := by
    ring_nf
    omega
  omega

/-- The physical guard never resets: the costed standard-TM2
program computes the exact Horner fold for every signed vector. -/
theorem diagonalShiftFoldProgram_correct
    (descending : List ℤ) :
    diagonalShiftFoldProgram.run descending =
      stateAfter diagonalShiftFoldStepProgram.run [] descending := by
  apply diagonalShiftFoldProgram_run_of_prefixBound
  intro consumed remaining hsplit
  exact diagonalShiftFold_prefix_size_le_source
    descending consumed remaining hsplit

/-- Horner substitution preserves the number of physically framed
coefficient slots, including trailing zero slots. -/
theorem diagonalShiftFoldProgram_length
    (descending : List ℤ) :
    (diagonalShiftFoldProgram.run descending).length =
      descending.length := by
  rw [diagonalShiftFoldProgram_correct]
  have hbound :=
    (diagonalShiftFold_stateAfter_bound [] descending
      ((IL).size descending)
      (by simp [coefficientsWithin])
      (by
        intro value hvalue
        exact coefficientsWithin_listBitSize descending value
          hvalue)).1
  simpa using hbound

/-- A complete source-paid standard-TM2 computation of coefficient
substitution `p(X+1)`. -/
theorem diagonalShiftFoldProgram_polynomial_correct
    (descending : List ℤ) :
    ascendingPolynomial (diagonalShiftFoldProgram.run descending) =
      (descendingPolynomial descending).comp (X + C 1) := by
  rw [diagonalShiftFoldProgram_correct]
  exact diagonalShiftFoldStateAfter_zero_polynomial descending

/-- The same costed substitution theorem for a canonical curve
answer after reversing its low-to-high coefficient vector. -/
theorem diagonalShiftFoldProgram_curveCoefficients
    (polynomial : Polynomial ℤ) :
    ascendingPolynomial
      (diagonalShiftFoldProgram.run
        (diagonalCurveCoefficients polynomial).reverse) =
      polynomial.comp (X + C 1) := by
  rw [diagonalShiftFoldProgram_polynomial_correct,
    descendingPolynomial_reverse_eq_ascendingPolynomial,
    ascendingPolynomial_diagonalCurveCoefficients]

end Undec.Core.Holant.Problem
