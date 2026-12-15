module

public import Undec.Core.Holant.Problem.TutteDiagonalMonicDivisionProgram
public import Mathlib.Tactic

/-!
# Intermediate bit sizes in geometric-base division

The machine's cap must account for every intermediate signed coefficient,
not merely the oracle's final answer. Each local subtraction increases a
uniform power-of-two magnitude bound by at most one exponent. This file
turns that fact into the concrete prefix bound used by the physical fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open Undec.Core.Holant.Statement Undec.Core.Holant.Bridge

local notation "I" => intBitEncoding
local notation "IL" => listBitEncoding I
local notation "Packet" => prodBitEncoding natBitEncoding IL
local notation "StateEncoding" => prodBitEncoding Packet IL

theorem intSize_le_of_natAbs_le_pow
    (B : ℕ) (value : ℤ)
    (hvalue : value.natAbs ≤ 2 ^ B) :
    (I).size value ≤ B + 2 := by
  have hpow : value.natAbs < 2 ^ (B + 1) := by
    rw [pow_succ]
    have hpositive : 0 < 2 ^ B := pow_pos (by norm_num) _
    omega
  have hsize := Nat.size_le.mpr hpow
  cases value with
  | ofNat number =>
      have hlen : (Computability.encodeNat number).length =
          number.size := by
        simpa only [encodeNat_length] using
          encodeNat_length_eq_natSize number
      simp only [intBitEncoding_size_ofNat, hlen]
      simpa using hsize
  | negSucc number =>
      have hlen : (Computability.encodeNat number).length =
          number.size := by
        simpa only [encodeNat_length] using
          encodeNat_length_eq_natSize number
      have hmono : number.size ≤ (number + 1).size :=
        Nat.size_le_size (by omega)
      simp only [intBitEncoding_size_negSucc, hlen]
      simpa using hmono.trans hsize

theorem intNatAbs_le_pow_size (value : ℤ) :
    value.natAbs ≤ 2 ^ (I).size value := by
  cases value with
  | ofNat number =>
      have hlen : (Computability.encodeNat number).length =
          number.size := by
        simpa only [encodeNat_length] using
          encodeNat_length_eq_natSize number
      simp only [intBitEncoding_size_ofNat, hlen]
      change number ≤ 2 ^ (number.size + 1)
      have h := Nat.lt_size_self number
      rw [pow_succ]
      omega
  | negSucc number =>
      have hlen : (Computability.encodeNat number).length =
          number.size := by
        simpa only [encodeNat_length] using
          encodeNat_length_eq_natSize number
      simp only [Int.natAbs_negSucc, intBitEncoding_size_negSucc,
        hlen]
      have h := Nat.lt_size_self number
      rw [pow_succ]
      omega

theorem intEntry_size_le_list
    (value : ℤ) (values : List ℤ)
    (hmem : value ∈ values) :
    (I).size value ≤ (IL).size values := by
  induction values with
  | nil => simp at hmem
  | cons head tail ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · simp only [listBitEncoding_size,
          listEncodingTokenCount]
        omega
      · have h := ih htail
        simp only [listBitEncoding_size,
          listEncodingTokenCount] at h ⊢
        omega

/-- Uniform power-of-two magnitude bound on a signed coefficient vector. -/
def coefficientsWithin (B : ℕ) (values : List ℤ) : Prop :=
  ∀ value ∈ values, value.natAbs ≤ 2 ^ B

/-- Every coefficient magnitude is bounded by a power of two whose
exponent is the entire framed list's bit length. -/
theorem coefficientsWithin_listBitSize (values : List ℤ) :
    coefficientsWithin ((IL).size values) values := by
  intro value hmem
  exact (intNatAbs_le_pow_size value).trans
    (Nat.pow_le_pow_right (by omega)
      (intEntry_size_le_list value values hmem))

theorem coefficientsWithin_mono
    (B C : ℕ) (values : List ℤ)
    (hBC : B ≤ C) (h : coefficientsWithin B values) :
    coefficientsWithin C values := by
  intro value hmem
  exact (h value hmem).trans
    (Nat.pow_le_pow_right (by omega) hBC)

theorem coefficientsWithin_input
    (k : ℕ) (coefficients : List ℤ) :
    coefficientsWithin ((Packet).size (k, coefficients))
      coefficients := by
  intro value hmem
  have hentry := intEntry_size_le_list value coefficients hmem
  have hpacket : (IL).size coefficients ≤
      (Packet).size (k, coefficients) := by
    simp only [prodBitEncoding_size]
    omega
  exact (intNatAbs_le_pow_size value).trans
    (Nat.pow_le_pow_right (by omega) (hentry.trans hpacket))

/-- One local division step increases the uniform coefficient
magnitude exponent by at most one. -/
theorem diagonalMonicStep_coefficientsWithin
    (k B : ℕ) (lead : ℤ) (tail : List ℤ)
    (hlead : lead.natAbs ≤ 2 ^ B)
    (htail : coefficientsWithin B tail) :
    coefficientsWithin (B + 1)
      (diagonalMonicStepProgram.run (k, lead :: tail)).2 := by
  intro value hmem
  rw [diagonalMonicStepProgram_run] at hmem
  simp only [diagonalMonicStep, List.getElem?_cons_zero,
    Option.getD_some, List.drop_one, List.tail_cons,
    List.mem_append] at hmem
  rcases hmem with hchanged | hsuffix
  · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hchanged
    have hold' : old ∈ tail := List.mem_of_mem_take hold
    calc
      (old - lead).natAbs ≤ old.natAbs + lead.natAbs :=
        Int.natAbs_sub_le old lead
      _ ≤ 2 ^ B + 2 ^ B := Nat.add_le_add
        (htail old hold') hlead
      _ = 2 ^ (B + 1) := by rw [pow_succ]; omega
  · have hsuffix' : value ∈ tail := List.mem_of_mem_drop hsuffix
    exact (htail value hsuffix').trans (by
      rw [pow_succ]
      omega)

/-- Every physically reachable prefix has a shorter remainder,
the expected number of quotient entries, and coefficient magnitudes
bounded by one extra exponent per subtraction. -/
private theorem diagonalMonicDivision_prefix_invariant
    (k : ℕ) (coefficients : List ℤ) (steps : ℕ)
    (hsteps : steps ≤ coefficients.length - k) :
    let state := stateAfter diagonalMonicDivisionStateStepProgram.run
      ((k, coefficients), []) (List.replicate steps ())
    state.1.1 = k ∧
      state.1.2.length = coefficients.length - steps ∧
      state.2.length = steps ∧
      coefficientsWithin ((Packet).size (k, coefficients) + steps)
        state.1.2 ∧
      coefficientsWithin ((Packet).size (k, coefficients) + steps)
        state.2 := by
  induction steps with
  | zero =>
      simp only [List.replicate_zero, stateAfter_nil,
        Nat.add_zero, Nat.sub_zero, List.length_nil]
      exact ⟨trivial, trivial, trivial,
        coefficientsWithin_input k coefficients,
        by simp [coefficientsWithin]⟩
  | succ steps ih =>
      have hprev : steps ≤ coefficients.length - k := by omega
      have previous := ih hprev
      let prior := stateAfter diagonalMonicDivisionStateStepProgram.run
        ((k, coefficients), []) (List.replicate steps ())
      change prior.1.1 = k ∧
        prior.1.2.length = coefficients.length - steps ∧
        prior.2.length = steps ∧
        coefficientsWithin ((Packet).size (k, coefficients) + steps)
          prior.1.2 ∧
        coefficientsWithin ((Packet).size (k, coefficients) + steps)
          prior.2 at previous
      cases hprior : prior with
      | mk packet reversed =>
          cases packet with
          | mk degree current =>
              simp only [hprior] at previous
              obtain ⟨hdegree, hlength, hquotient,
                hcurrent, hreversed⟩ := previous
              subst degree
              cases current with
              | nil =>
                  simp only [List.length_nil] at hlength
                  omega
              | cons lead tail =>
                  have hlead :
                      lead.natAbs ≤
                        2 ^ ((Packet).size (k, coefficients) + steps) :=
                    hcurrent lead (by simp)
                  have htail : coefficientsWithin
                      ((Packet).size (k, coefficients) + steps) tail := by
                    intro value hvalue
                    exact hcurrent value (by simp [hvalue])
                  have hnew := diagonalMonicStep_coefficientsWithin
                    k ((Packet).size (k, coefficients) + steps)
                    lead tail hlead htail
                  have haccOld : coefficientsWithin
                      ((Packet).size (k, coefficients) + steps)
                      (lead :: reversed) := by
                    intro value hvalue
                    simp only [List.mem_cons] at hvalue
                    rcases hvalue with rfl | hvalue
                    · exact hlead
                    · exact hreversed value hvalue
                  have hacc := coefficientsWithin_mono
                    ((Packet).size (k, coefficients) + steps)
                    ((Packet).size (k, coefficients) + (steps + 1))
                    (lead :: reversed) (by omega) haccOld
                  have hcount :
                      (diagonalMonicStepProgram.run
                        (k, lead :: tail)).2.length =
                        coefficients.length - (steps + 1) := by
                    rw [diagonalMonicStep_tail_length]
                    simp only [List.length_cons] at hlength
                    omega
                  have hmarkers :
                      List.replicate (steps + 1) () =
                        List.replicate steps () ++ [()] := by
                    simpa using List.replicate_add steps 1 ()
                  rw [hmarkers, stateAfter_append_singleton]
                  change
                    let state :=
                      diagonalMonicDivisionStateStepProgram.run
                        (prior, ())
                    state.1.1 = k ∧
                      state.1.2.length =
                        coefficients.length - (steps + 1) ∧
                      state.2.length = steps + 1 ∧
                      coefficientsWithin
                        ((Packet).size (k, coefficients) + (steps + 1))
                        state.1.2 ∧
                      coefficientsWithin
                        ((Packet).size (k, coefficients) + (steps + 1))
                        state.2
                  rw [hprior]
                  simp only [diagonalMonicDivisionStateStepProgram_run]
                  exact ⟨trivial, hcount, by simp [hquotient],
                    by simpa [Nat.add_assoc] using hnew, hacc⟩

/-- Every ordinary fold state fits the concrete cubic unary cap
computed from the complete encoded input packet. -/
theorem diagonalMonicDivision_prefix_size_le_source
    (k : ℕ) (coefficients : List ℤ) (steps : ℕ)
    (hsteps : steps ≤ coefficients.length - k) :
    (StateEncoding).size
      (stateAfter diagonalMonicDivisionStateStepProgram.run
        ((k, coefficients), []) (List.replicate steps ())) ≤
      100 * ((Packet).size (k, coefficients) + 1) ^ 3 := by
  let S := (Packet).size (k, coefficients)
  let state := stateAfter diagonalMonicDivisionStateStepProgram.run
    ((k, coefficients), []) (List.replicate steps ())
  obtain ⟨hdegree, hlength, hquotient,
    hcurrent, hreversed⟩ :=
    diagonalMonicDivision_prefix_invariant k coefficients steps hsteps
  have hinputLength : coefficients.length ≤ S := by
    have h := length_le_listBitEncodingSize I coefficients
    have hpart : (IL).size coefficients ≤ S := by
      simp only [S, prodBitEncoding_size]
      omega
    exact h.trans hpart
  have hdegreeSize : natBitEncoding.size k ≤ S := by
    simp only [S, prodBitEncoding_size]
    omega
  have hstepsS : steps ≤ S := by omega
  have hcurrentSize : (IL).size state.1.2 ≤
      2 * (state.1.2.length * (S + steps + 3) + 1) := by
    apply listBitEncoding_size_le I state.1.2 (S + steps + 2)
    intro value hmem
    exact intSize_le_of_natAbs_le_pow (S + steps) value
      (hcurrent value hmem)
  have hreversedSize : (IL).size state.2 ≤
      2 * (state.2.length * (S + steps + 3) + 1) := by
    apply listBitEncoding_size_le I state.2 (S + steps + 2)
    intro value hmem
    exact intSize_le_of_natAbs_le_pow (S + steps) value
      (hreversed value hmem)
  have hcurrentLength : state.1.2.length ≤ S := by
    rw [hlength]
    omega
  have hquotientLength : state.2.length ≤ S := by
    rw [hquotient]
    exact hstepsS
  have hfactor : S + steps + 3 ≤ 2 * S + 3 := by omega
  have hcurrentProduct :
      state.1.2.length * (S + steps + 3) ≤
        S * (2 * S + 3) :=
    Nat.mul_le_mul hcurrentLength hfactor
  have hreversedProduct :
      state.2.length * (S + steps + 3) ≤
        S * (2 * S + 3) :=
    Nat.mul_le_mul hquotientLength hfactor
  have hcurrentBound : (IL).size state.1.2 ≤
      2 * (S * (2 * S + 3) + 1) := by
    omega
  have hreversedBound : (IL).size state.2 ≤
      2 * (S * (2 * S + 3) + 1) := by
    omega
  change (StateEncoding).size state ≤ 100 * (S + 1) ^ 3
  simp only [prodBitEncoding_size]
  rw [hdegree]
  nlinarith

private theorem unitList_eq_replicate (values : List Unit) :
    values = List.replicate values.length () := by
  exact List.eq_replicate_length.mpr
    (by intro value _; cases value; rfl)

/-- The supplied source-paid cap dominates every prefix of the
physically generated marker list, including the empty prefix. -/
theorem diagonalMonicDivision_allPrefixes_fit_sourceCap
    (k : ℕ) (coefficients : List ℤ) :
    ∀ consumed remaining : List Unit,
      List.replicate (coefficients.length - k) () =
          consumed ++ remaining →
      (StateEncoding).size
        (stateAfter diagonalMonicDivisionStateStepProgram.run
          ((k, coefficients), []) consumed) ≤
        100 * ((Packet).size (k, coefficients) + 1) ^ 3 := by
  intro consumed remaining hsplit
  have hcount : consumed.length ≤ coefficients.length - k := by
    have hlen := congrArg List.length hsplit
    simp only [List.length_replicate, List.length_append] at hlen
    omega
  rw [unitList_eq_replicate consumed]
  exact diagonalMonicDivision_prefix_size_le_source
    k coefficients consumed.length hcount

/-- The standard-TM2 source-paid machine computes the exact monic
quotient and remainder on every canonical signed-coefficient input,
without an extra size hypothesis. -/
theorem diagonalMonicDivideProgram_correct
    (k : ℕ) (coefficients : List ℤ) :
    diagonalMonicDivideProgram.run (k, coefficients) =
      diagonalMonicDivide k coefficients := by
  apply diagonalMonicDivideProgram_correct_of_prefixBound
  exact diagonalMonicDivision_allPrefixes_fit_sourceCap
    k coefficients

/-- Complete costed recovery of one geometric-base quotient and
remainder, stated directly against mathlib's monic operations. -/
theorem diagonalMonicDivideProgram_polynomial_correct
    (k : ℕ) (coefficients : List ℤ) :
    descendingPolynomial (diagonalMonicDivideProgram.run
        (k, coefficients)).1 =
        descendingPolynomial coefficients /ₘ diagonalSeriesBase k ∧
      descendingPolynomial (diagonalMonicDivideProgram.run
        (k, coefficients)).2 =
        descendingPolynomial coefficients %ₘ diagonalSeriesBase k := by
  rw [diagonalMonicDivideProgram_correct]
  exact diagonalMonicDivide_eq_monicQuotientRemainder
    k coefficients

private theorem diagonalMonicDivideSteps_coefficientsWithin
    (k steps B : ℕ) (coefficients : List ℤ)
    (hlength : coefficients.length = k + steps)
    (hinput : coefficientsWithin B coefficients) :
    coefficientsWithin (B + steps)
      (diagonalMonicDivideSteps k steps coefficients).1 ∧
    coefficientsWithin (B + steps)
      (diagonalMonicDivideSteps k steps coefficients).2 := by
  induction steps generalizing B coefficients with
  | zero =>
      simp only [diagonalMonicDivideSteps, Nat.add_zero]
      exact ⟨by simp [coefficientsWithin], hinput⟩
  | succ steps ih =>
      cases coefficients with
      | nil => simp at hlength
      | cons lead tail =>
          have htailLength : tail.length = k + steps := by
            simp only [List.length_cons] at hlength
            omega
          let next := diagonalMonicStepProgram.run (k, lead :: tail)
          have hnextLength : next.2.length = k + steps := by
            simpa [next, htailLength] using
              diagonalMonicStep_tail_length k lead tail
          have hlead : lead.natAbs ≤ 2 ^ B :=
            hinput lead (by simp)
          have htail : coefficientsWithin B tail := by
            intro value hvalue
            exact hinput value (by simp [hvalue])
          have hnext : coefficientsWithin (B + 1) next.2 :=
            diagonalMonicStep_coefficientsWithin k B lead tail
              hlead htail
          obtain ⟨hq, hr⟩ := ih (B + 1) next.2
            hnextLength hnext
          change
            coefficientsWithin (B + (steps + 1))
              (next.1 ::
                (diagonalMonicDivideSteps k steps next.2).1) ∧
            coefficientsWithin (B + (steps + 1))
              (diagonalMonicDivideSteps k steps next.2).2
          have hscale : B + 1 + steps = B + (steps + 1) := by
            omega
          rw [hscale] at hq hr
          refine ⟨?_, hr⟩
          intro value hvalue
          simp only [List.mem_cons] at hvalue
          rcases hvalue with rfl | hvalue
          · exact hlead.trans
              (Nat.pow_le_pow_right (by omega) (by omega))
          · exact hq value hvalue

/-- One complete physical division call raises the coefficient
magnitude exponent by at most the original vector length. This bound
is independent of the divisor degree and applies to malformed vectors. -/
theorem diagonalMonicDivideProgram_coefficientsWithin
    (k B : ℕ) (coefficients : List ℤ)
    (hinput : coefficientsWithin B coefficients) :
    coefficientsWithin (B + coefficients.length)
      (diagonalMonicDivideProgram.run (k, coefficients)).1 ∧
    coefficientsWithin (B + coefficients.length)
      (diagonalMonicDivideProgram.run (k, coefficients)).2 := by
  rw [diagonalMonicDivideProgram_correct]
  by_cases hk : k ≤ coefficients.length
  · have hlength : coefficients.length =
        k + (coefficients.length - k) := by omega
    obtain ⟨hq, hr⟩ :=
      diagonalMonicDivideSteps_coefficientsWithin k
        (coefficients.length - k) B coefficients hlength hinput
    exact ⟨coefficientsWithin_mono _ _ _
      (by omega) hq,
      coefficientsWithin_mono _ _ _ (by omega) hr⟩
  · have hshort : coefficients.length - k = 0 := by omega
    simp only [diagonalMonicDivide, hshort,
      diagonalMonicDivideSteps]
    exact ⟨by simp [coefficientsWithin],
      coefficientsWithin_mono _ _ _ (by omega) hinput⟩

/-- Neither output vector of one complete division exceeds the input
coefficient count, even when the input is shorter than the base degree. -/
theorem diagonalMonicDivideProgram_lengths_le
    (k : ℕ) (coefficients : List ℤ) :
    (diagonalMonicDivideProgram.run (k, coefficients)).1.length ≤
        coefficients.length ∧
      (diagonalMonicDivideProgram.run (k, coefficients)).2.length ≤
        coefficients.length := by
  rw [diagonalMonicDivideProgram_correct]
  obtain ⟨hq, hr, _⟩ := diagonalMonicDivide_correct k coefficients
  rw [hq, hr]
  omega

end Undec.Core.Holant.Problem
