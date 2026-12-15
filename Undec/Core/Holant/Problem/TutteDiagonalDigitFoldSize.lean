module

public import Undec.Core.Holant.Problem.TutteDiagonalDigitFoldProgram
public import Undec.Core.Holant.Problem.TutteDiagonalMonicDivisionSize
public import Mathlib.Tactic

/-!
# Intermediate bit sizes for the outer digit fold

Every full division preserves the coefficient-list length bound and
adds at most that length to a power-of-two coefficient magnitude
exponent. The unary call count is part of the input, so these bounds
give a polynomial cap for every ordinary outer prefix state.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "I" => intBitEncoding
local notation "IL" => listBitEncoding I
local notation "Digits" => listBitEncoding IL
local notation "Packet" => prodBitEncoding N IL
local notation "StateEncoding" => prodBitEncoding Packet Digits
local notation "U" => unaryNatBitEncoding
local notation "Input" => prodBitEncoding Packet U

private def digitsWithin (B : ℕ) (digits : List (List ℤ)) : Prop :=
  ∀ digit ∈ digits, coefficientsWithin B digit

private theorem digitsWithin_mono
    (B C : ℕ) (digits : List (List ℤ))
    (hBC : B ≤ C) (h : digitsWithin B digits) :
    digitsWithin C digits := by
  intro digit hdigit
  exact coefficientsWithin_mono B C digit hBC (h digit hdigit)

/-- After any supplied number of ordinary calls, the current
quotient and every saved remainder still have no more coefficients
than the initial vector. Their magnitudes have gained at most one
initial-vector-length exponent per completed call. -/
private theorem diagonalMonicDigitFold_prefix_invariant
    (k : ℕ) (coefficients : List ℤ) (count steps : ℕ)
    (hsteps : steps ≤ count) :
    let S := (Input).size ((k, coefficients), count)
    let state := stateAfter diagonalMonicDigitFoldStepProgram.run
      ((k, coefficients), []) (List.replicate steps ())
    state.1.1 = k ∧
      state.1.2.length ≤ coefficients.length ∧
      state.2.length = steps ∧
      (∀ digit ∈ state.2, digit.length ≤ coefficients.length) ∧
      coefficientsWithin (S + steps * coefficients.length)
        state.1.2 ∧
      digitsWithin (S + steps * coefficients.length) state.2 := by
  induction steps with
  | zero =>
      have hsource : (Packet).size (k, coefficients) ≤
          (Input).size ((k, coefficients), count) := by
        simp only [prodBitEncoding_size]
        omega
      have hinitial : coefficientsWithin
          ((Input).size ((k, coefficients), count)) coefficients :=
        coefficientsWithin_mono _ _ _ hsource
          (coefficientsWithin_input k coefficients)
      simp only [List.replicate_zero, stateAfter_nil,
        Nat.zero_mul, Nat.add_zero, List.length_nil]
      exact ⟨trivial, Nat.le_refl _, trivial,
        by simp, hinitial, by simp [digitsWithin]⟩
  | succ steps ih =>
      have hprev : steps ≤ count := by omega
      have previous := ih hprev
      let S := (Input).size ((k, coefficients), count)
      let prior := stateAfter diagonalMonicDigitFoldStepProgram.run
        ((k, coefficients), []) (List.replicate steps ())
      change prior.1.1 = k ∧
        prior.1.2.length ≤ coefficients.length ∧
        prior.2.length = steps ∧
        (∀ digit ∈ prior.2, digit.length ≤ coefficients.length) ∧
        coefficientsWithin (S + steps * coefficients.length)
          prior.1.2 ∧
        digitsWithin (S + steps * coefficients.length)
          prior.2 at previous
      cases hprior : prior with
      | mk packet reversed =>
          cases packet with
          | mk degree current =>
              simp only [hprior] at previous
              obtain ⟨hdegree, hcurrentLength, hcount,
                hdigitLengths, hcurrent, hdigitBounds⟩ := previous
              subst degree
              let division := diagonalMonicDivideProgram.run (k, current)
              obtain ⟨hqLength, hrLength⟩ :=
                diagonalMonicDivideProgram_lengths_le k current
              obtain ⟨hqBound, hrBound⟩ :=
                diagonalMonicDivideProgram_coefficientsWithin
                  k (S + steps * coefficients.length) current
                    hcurrent
              have hnewExponent :
                  S + steps * coefficients.length + current.length ≤
                    S + (steps + 1) * coefficients.length := by
                rw [add_mul]
                omega
              have hqNew := coefficientsWithin_mono _ _
                division.1 hnewExponent hqBound
              have hrNew := coefficientsWithin_mono _ _
                division.2 hnewExponent hrBound
              have hmarkers :
                  List.replicate (steps + 1) () =
                    List.replicate steps () ++ [()] := by
                simpa using List.replicate_add steps 1 ()
              rw [hmarkers, stateAfter_append_singleton]
              change
                let state :=
                  diagonalMonicDigitFoldStepProgram.run (prior, ())
                state.1.1 = k ∧
                  state.1.2.length ≤ coefficients.length ∧
                  state.2.length = steps + 1 ∧
                  (∀ digit ∈ state.2,
                    digit.length ≤ coefficients.length) ∧
                  coefficientsWithin
                    (S + (steps + 1) * coefficients.length)
                    state.1.2 ∧
                  digitsWithin
                    (S + (steps + 1) * coefficients.length)
                    state.2
              rw [hprior]
              simp only [diagonalMonicDigitFoldStepProgram_run]
              refine ⟨trivial, hqLength.trans hcurrentLength,
                by simp [hcount], ?_, hqNew, ?_⟩
              · intro digit hdigit
                simp only [List.mem_cons] at hdigit
                rcases hdigit with rfl | hdigit
                · exact hrLength.trans hcurrentLength
                · exact hdigitLengths digit hdigit
              · intro digit hdigit
                simp only [List.mem_cons] at hdigit
                rcases hdigit with rfl | hdigit
                · exact hrNew
                · exact digitsWithin_mono _ _ reversed
                    (by rw [add_mul]; omega)
                    hdigitBounds digit hdigit

/-- Every ordinary prefix of the unary outer fold fits the explicit
sextic cap printed from its complete input packet. -/
theorem diagonalMonicDigitFold_prefix_size_le_source
    (k : ℕ) (coefficients : List ℤ) (count steps : ℕ)
    (hsteps : steps ≤ count) :
    (StateEncoding).size
      (stateAfter diagonalMonicDigitFoldStepProgram.run
        ((k, coefficients), []) (List.replicate steps ())) ≤
      1000 * ((Input).size ((k, coefficients), count) + 1) ^ 6 := by
  let S := (Input).size ((k, coefficients), count)
  let state := stateAfter diagonalMonicDigitFoldStepProgram.run
    ((k, coefficients), []) (List.replicate steps ())
  let B := S + steps * coefficients.length
  let T := (S + 1) ^ 2
  let A := 2 * (S * (T + 3) + 1)
  obtain ⟨hdegree, hcurrentLength, hdigitsLength,
    hdigitLengths, hcurrent, hdigits⟩ :=
    diagonalMonicDigitFold_prefix_invariant
      k coefficients count steps hsteps
  have hpacketBits : (Packet).size (k, coefficients) ≤ S := by
    simp only [S, prodBitEncoding_size]
    omega
  have hinitialLength : coefficients.length ≤ S := by
    have h := length_le_listBitEncodingSize I coefficients
    have hcoeffBits : (IL).size coefficients ≤
        (Packet).size (k, coefficients) := by
      simp only [prodBitEncoding_size]
      omega
    exact h.trans (hcoeffBits.trans hpacketBits)
  have hdegreeBits : (N).size k ≤ S := by
    have h : (N).size k ≤
        (Packet).size (k, coefficients) := by
      simpa only [prodBitEncoding_size] using
        (show (N).size k ≤
          2 * (N).size k + 1 + (IL).size coefficients by omega)
    exact h.trans hpacketBits
  have hcountBits : count ≤ S := by
    have h := value_le_unaryNatBitEncoding_size count
    have hpart : (U).size count ≤ S := by
      simp only [S, prodBitEncoding_size]
      omega
    exact h.trans hpart
  have hstepsBits : steps ≤ S := hsteps.trans hcountBits
  have hproduct : steps * coefficients.length ≤ S * S :=
    Nat.mul_le_mul hstepsBits hinitialLength
  have hB : B ≤ T := by
    dsimp [B, T]
    nlinarith
  have hcurrentSize : (IL).size state.1.2 ≤
      2 * (state.1.2.length * (B + 3) + 1) := by
    apply listBitEncoding_size_le I state.1.2 (B + 2)
    intro value hmem
    exact intSize_le_of_natAbs_le_pow B value
      (hcurrent value hmem)
  have hcurrentProduct :
      state.1.2.length * (B + 3) ≤ S * (T + 3) :=
    Nat.mul_le_mul (hcurrentLength.trans hinitialLength)
      (by omega)
  have hcurrentBound : (IL).size state.1.2 ≤ A := by
    dsimp [A]
    omega
  have hdigitSize : ∀ digit ∈ state.2, (IL).size digit ≤ A := by
    intro digit hdigit
    have hvector := listBitEncoding_size_le I digit (B + 2)
      (by
        intro value hvalue
        exact intSize_le_of_natAbs_le_pow B value
          (hdigits digit hdigit value hvalue))
    have hvectorProduct :
        digit.length * (B + 3) ≤ S * (T + 3) :=
      Nat.mul_le_mul
        ((hdigitLengths digit hdigit).trans hinitialLength)
        (by omega)
    change (IL).size digit ≤
      2 * (digit.length * (B + 3) + 1) at hvector
    dsimp [A]
    omega
  have hdigitsSize := listBitEncoding_size_le IL state.2 A
    hdigitSize
  have hdigitsBound : (Digits).size state.2 ≤
      2 * (S * (A + 1) + 1) := by
    change (Digits).size state.2 ≤
      2 * (state.2.length * (A + 1) + 1) at hdigitsSize
    have hlength : state.2.length ≤ S := by
      rw [hdigitsLength]
      exact hstepsBits
    have hprod := Nat.mul_le_mul_right (A + 1) hlength
    omega
  have hpoly :
      2 * (2 * S + 1 + A) + 1 +
          2 * (S * (A + 1) + 1) ≤
        1000 * (S + 1) ^ 6 := by
    dsimp [A, T]
    ring_nf
    omega
  change (StateEncoding).size state ≤ 1000 * (S + 1) ^ 6
  simp only [prodBitEncoding_size]
  rw [hdegree]
  omega

private theorem unitList_eq_replicate (values : List Unit) :
    values = List.replicate values.length () :=
  List.eq_replicate_length.mpr
    (by intro value _; cases value; rfl)

/-- The source-paid cap dominates every prefix of the actual unary
marker list, with no promise about the numerical curve coefficients. -/
theorem diagonalMonicDigitFold_allPrefixes_fit_sourceCap
    (k : ℕ) (coefficients : List ℤ) (count : ℕ) :
    ∀ consumed remaining : List Unit,
      List.replicate count () = consumed ++ remaining →
      (StateEncoding).size
        (stateAfter diagonalMonicDigitFoldStepProgram.run
          ((k, coefficients), []) consumed) ≤
        1000 * ((Input).size ((k, coefficients), count) + 1) ^ 6 := by
  intro consumed remaining hsplit
  have hcount : consumed.length ≤ count := by
    have hlen := congrArg List.length hsplit
    simp only [List.length_replicate, List.length_append] at hlen
    omega
  rw [unitList_eq_replicate consumed]
  exact diagonalMonicDigitFold_prefix_size_le_source
    k coefficients count consumed.length hcount

/-- The outer standard-TM2 program computes all requested monic
remainder vectors on every canonical input. -/
theorem diagonalMonicDigitFoldProgram_correct
    (k : ℕ) (coefficients : List ℤ) (count : ℕ) :
    diagonalMonicDigitFoldProgram.run
      ((k, coefficients), count) =
      diagonalMonicDigitSteps k count coefficients := by
  apply diagonalMonicDigitFoldProgram_correct_of_prefixBound
  exact diagonalMonicDigitFold_allPrefixes_fit_sourceCap
    k coefficients count

/-- The output of the costed outer fold is exactly the list of
mathlib monic remainders. -/
theorem diagonalMonicDigitFoldProgram_polynomial_correct
    (k : ℕ) (coefficients : List ℤ) (count : ℕ) :
    (diagonalMonicDigitFoldProgram.run
      ((k, coefficients), count)).1.map descendingPolynomial =
      Undec.Core.Holant.Core.monicPolynomialDigits
        (diagonalSeriesBase k) count
          (descendingPolynomial coefficients) := by
  rw [diagonalMonicDigitFoldProgram_correct]
  exact diagonalMonicDigitSteps_polynomial_correct
    k count coefficients

/-- The public series writer's entire rank-digit list is recovered
by one standard-TM2 outer fold from the canonical curve answer and
the source-paid unary number of digits. -/
theorem planarPottsDiagonal_publicSeries_costedDigits
    (input : PlanarPottsInput) :
    let curve := planarPottsDiagonalRankPolynomial
      (seriesSubdivideAllPlanarPottsInput input
        (input.val.dartCount + 1))
    let m := (planarPottsSortedEdgeRepresentatives input.val).length
    (diagonalMonicDigitFoldProgram.run
      ((input.val.dartCount + 1,
          (diagonalCurveCoefficients curve).reverse),
        m + 1)).1.map
          descendingPolynomial =
      tutteDiagonalRankDigitListFrom
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        0 ((planarPottsSortedEdgeRepresentatives input.val).length + 1) := by
  dsimp only
  rw [diagonalMonicDigitFoldProgram_polynomial_correct]
  rw [descendingPolynomial_reverse_eq_ascendingPolynomial,
    ascendingPolynomial_diagonalCurveCoefficients]
  exact planarPottsDiagonal_seriesOutput_recover_rankDigits
    input (input.val.dartCount + 1)
      (planarPottsSeriesPublicWord_digitGap input)

end Undec.Core.Holant.Problem
