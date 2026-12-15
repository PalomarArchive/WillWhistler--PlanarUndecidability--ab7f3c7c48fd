module

public import Undec.Core.Holant.Problem.TutteDiagonalColourRecoveryProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Mathlib.Tactic

/-!
# Reading full graphic rank from the first shifted digit

The first shifted digit of the public series curve is precisely
`X^(m-R)`, where `m` is the original edge count and `R` its full
graphic rank. The signed-vector row may be padded with zeros, so its
length is not the degree. A physical framed-list scanner locates the
first coefficient `1`, then canonical binary subtraction returns `R`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "I" => intBitEncoding
local notation "IL" => listBitEncoding I
local notation "Digits" => listBitEncoding IL
local notation "Input" => prodBitEncoding N Digits

/-- The row-zero selector, first-occurrence scanner and binary
subtraction are all standard-TM2 programs. It is total on every
framed integer matrix, including malformed ones. -/
noncomputable def diagonalFullRankProgram :
    Program (ℕ × List (List ℤ)) ℕ Input N := by
  let rows : Program _ (List (List ℤ)) Input Digits :=
    projectSecond N Digits
  let row : Program _ (List ℤ) Input IL :=
    (selectFramedListGetD IL []).comp
      ((constant Input N 0).fanout rows)
  let firstOne : Program _ ℕ Input N :=
    (firstIndexFramedList I).comp
      ((constant Input I 1).fanout row)
  let edgeCount : Program _ ℕ Input N :=
    projectFirst N Digits
  exact subtract.comp (edgeCount.fanout firstOne)

@[simp] theorem diagonalFullRankProgram_run
    (m : ℕ) (vectors : List (List ℤ)) :
    diagonalFullRankProgram.run (m, vectors) =
      m - ((vectors[0]?.getD []).idxOf (1 : ℤ)) := by
  simp [diagonalFullRankProgram]

/-- A first `1` at `n`, preceded entirely by zero coefficients, is
found at `n` by the physical first-occurrence scanner. -/
private theorem idxOf_one_eq_of_getD
    (values : List ℤ) (n : ℕ)
    (hfirst : values[n]?.getD 0 = 1)
    (hbefore : ∀ index < n, values[index]?.getD 0 = 0) :
    values.idxOf 1 = n := by
  induction values generalizing n with
  | nil => simp at hfirst
  | cons value rest ih =>
      cases n with
      | zero =>
          have hvalue : value = 1 := by simpa using hfirst
          subst value
          simp
      | succ n =>
          have hvalue : value = 0 := by
            simpa using hbefore 0 (by omega)
          have hrestFirst : rest[n]?.getD 0 = 1 := by
            simpa using hfirst
          have hrestBefore : ∀ index < n,
              rest[index]?.getD 0 = 0 := by
            intro index hindex
            simpa using hbefore (index + 1) (by omega)
          rw [List.idxOf_cons_ne rest (by omega : value ≠ (1 : ℤ))]
          exact congrArg Nat.succ (ih n hrestFirst hrestBefore)

/-- If a finite ascending coefficient vector is the monomial `X^n`,
its first coefficient `1` occurs exactly at index `n`, even if the
vector is padded with trailing zeroes. -/
private theorem idxOf_one_eq_of_monomial
    (values : List ℤ) (n : ℕ)
    (hpoly : ascendingPolynomial values = (X : Polynomial ℤ) ^ n) :
    values.idxOf 1 = n := by
  have hfirst : values[n]?.getD 0 = 1 := by
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff n) hpoly
    rw [ascendingPolynomial_coeff_getD] at hcoeff
    simpa using hcoeff
  have hbefore : ∀ index < n, values[index]?.getD 0 = 0 := by
    intro index hindex
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff index) hpoly
    rw [ascendingPolynomial_coeff_getD] at hcoeff
    simpa [Polynomial.coeff_X_pow, ne_of_lt hindex] using hcoeff
  exact idxOf_one_eq_of_getD values n hfirst hbefore

/-- The rank read by the physical scanner is the original full
graphic rank for every certified public plane-map source. -/
theorem planarPottsDiagonal_publicSeries_costedFullRank
    (input : PlanarPottsInput) :
    let curve := planarPottsDiagonalRankPolynomial
      (seriesSubdivideAllPlanarPottsInput input
        (input.val.dartCount + 1))
    let graph := planarPottsSortedOccurrenceGraph input
    let m := (planarPottsSortedEdgeRepresentatives input.val).length
    let vectors := diagonalRecoverShiftedDigitsProgram.run
      ((input.val.dartCount + 1,
        (diagonalCurveCoefficients curve).reverse), m + 1)
    diagonalFullRankProgram.run (m, vectors) =
      graph.graphicRank Finset.univ := by
  classical
  let curve := planarPottsDiagonalRankPolynomial
    (seriesSubdivideAllPlanarPottsInput input
      (input.val.dartCount + 1))
  let graph := planarPottsSortedOccurrenceGraph input
  let m := (planarPottsSortedEdgeRepresentatives input.val).length
  let R := graph.graphicRank Finset.univ
  let vectors := diagonalRecoverShiftedDigitsProgram.run
    ((input.val.dartCount + 1,
      (diagonalCurveCoefficients curve).reverse), m + 1)
  have hmonomial :=
    planarPottsDiagonal_publicSeries_firstShiftedVector_monomial input
  have hindex : ((vectors[0]?.getD []).idxOf (1 : ℤ)) = m - R := by
    exact idxOf_one_eq_of_monomial _ _ hmonomial
  have hfull : R ≤ m := by
    simpa [R, m, graph] using
      graph.graphicRank_le_selectedCard Finset.univ
  change diagonalFullRankProgram.run (m, vectors) = R
  rw [diagonalFullRankProgram_run, hindex]
  omega

end Undec.Core.Holant.Problem
