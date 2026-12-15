module

public import Undec.Core.Holant.Core.SuperKoszulPhase

/-!
# Polar form of the binary Koszul phase

The literal odd-inversion count is a quadratic function of edge parity
bits.  This file computes its polarization over `ZMod 2`.  For planar
codes the remaining geometric statement is that this polar form
vanishes on the space of even edge flows.
-/

@[expose] public section

namespace Undec.Core.Holant.Core

open Undec.Core.Holant.Statement

/-- An inversion of the two *positions* in the canonical half-edge
order, without any parity bits attached. -/
def isOrderedInversion (code : RawCode)
    (ij : Fin (orderedDarts code).length ×
      Fin (orderedDarts code).length) : Prop :=
  ij.1 < ij.2 ∧
    pairedRank ((orderedDarts code).get ij.1) >
      pairedRank ((orderedDarts code).get ij.2)

/-- A binary coefficient for each pair of half-edge positions. -/
def inversionCoefficient (code : RawCode)
    (ij : Fin (orderedDarts code).length ×
      Fin (orderedDarts code).length) : ZMod 2 :=
  if ij.1 < ij.2 ∧
      pairedRank ((orderedDarts code).get ij.1) >
        pairedRank ((orderedDarts code).get ij.2) then 1 else 0

private theorem binaryOdd_indicator (value : ZMod 2) :
    (if binaryOdd value then (1 : ZMod 2) else 0) = value := by
  fin_cases value <;> rfl

private theorem inversion_indicator (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2)
    (ij : Fin (orderedDarts code).length ×
      Fin (orderedDarts code).length) :
    (if ij.1 < ij.2 ∧
          binaryOdd (bits ((orderedDarts code).get ij.1).1) ∧
          binaryOdd (bits ((orderedDarts code).get ij.2).1) ∧
          pairedRank ((orderedDarts code).get ij.1) >
            pairedRank ((orderedDarts code).get ij.2)
      then (1 : ZMod 2) else 0) =
      inversionCoefficient code ij *
        bits ((orderedDarts code).get ij.1).1 *
        bits ((orderedDarts code).get ij.2).1 := by
  classical
  by_cases hinv : isOrderedInversion code ij
  · rcases hinv with ⟨hlt, hrank⟩
    have hrank' := hrank
    simp only [List.get_eq_getElem] at hrank'
    let b₁ := binaryOdd (bits ((orderedDarts code).get ij.1).1)
    let b₂ := binaryOdd (bits ((orderedDarts code).get ij.2).1)
    have h₁ : (if b₁ then (1 : ZMod 2) else 0) =
        bits ((orderedDarts code).get ij.1).1 :=
      binaryOdd_indicator _
    have h₂ : (if b₂ then (1 : ZMod 2) else 0) =
        bits ((orderedDarts code).get ij.2).1 :=
      binaryOdd_indicator _
    have hmul :
        (if b₁ ∧ b₂ then (1 : ZMod 2) else 0) =
          (if b₁ then 1 else 0) *
            (if b₂ then 1 else 0) := by
      cases b₁ <;> cases b₂ <;> rfl
    have hcoefficient : inversionCoefficient code ij = 1 := by
      simp [inversionCoefficient, hlt, hrank']
    rw [hcoefficient, one_mul]
    have hfilter :
        (if ij.1 < ij.2 ∧
              binaryOdd (bits ((orderedDarts code).get ij.1).1) ∧
              binaryOdd (bits ((orderedDarts code).get ij.2).1) ∧
              pairedRank ((orderedDarts code).get ij.1) >
                pairedRank ((orderedDarts code).get ij.2)
          then (1 : ZMod 2) else 0) =
        (if b₁ ∧ b₂ then 1 else 0) := by
      simp [b₁, b₂, hlt, hrank']
    rw [hfilter, hmul, h₁, h₂]
  · have hfalse : ¬ (ij.1 < ij.2 ∧
          binaryOdd (bits ((orderedDarts code).get ij.1).1) ∧
          binaryOdd (bits ((orderedDarts code).get ij.2).1) ∧
          pairedRank ((orderedDarts code).get ij.1) >
            pairedRank ((orderedDarts code).get ij.2)) := by
        intro h
        exact hinv ⟨h.1, h.2.2.2⟩
    have hnot : ¬ (ij.1 < ij.2 ∧
        pairedRank ((orderedDarts code).get ij.1) >
          pairedRank ((orderedDarts code).get ij.2)) := hinv
    simp only [List.get_eq_getElem] at hnot hfalse
    simp [inversionCoefficient, hnot, hfalse]

/-- The odd-inversion parity is literally the quadratic polynomial
whose coefficients record inversions of half-edge positions. -/
theorem koszulBinaryPhase_eq_quadratic (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2) :
    koszulBinaryPhase code bits =
      ∑ ij : Fin (orderedDarts code).length ×
          Fin (orderedDarts code).length,
        inversionCoefficient code ij *
          bits ((orderedDarts code).get ij.1).1 *
          bits ((orderedDarts code).get ij.2).1 := by
  unfold koszulBinaryPhase oddInversionCountBits
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro ij _
  exact inversion_indicator code bits ij

/-- The symmetric bilinear polarization of the binary Koszul phase. -/
def koszulPolar (code : RawCode)
    (first second : Fin code.edgeCount → ZMod 2) : ZMod 2 :=
  ∑ ij : Fin (orderedDarts code).length ×
      Fin (orderedDarts code).length,
    inversionCoefficient code ij *
      (first ((orderedDarts code).get ij.1).1 *
          second ((orderedDarts code).get ij.2).1 +
        second ((orderedDarts code).get ij.1).1 *
          first ((orderedDarts code).get ij.2).1)

/-- The polar form is symmetric. -/
theorem koszulPolar_comm (code : RawCode)
    (first second : Fin code.edgeCount → ZMod 2) :
    koszulPolar code first second =
      koszulPolar code second first := by
  unfold koszulPolar
  apply Finset.sum_congr rfl
  intro ij _
  ring

/-- Additivity in the first parity vector. -/
theorem koszulPolar_add_left (code : RawCode)
    (first second third : Fin code.edgeCount → ZMod 2) :
    koszulPolar code (first + second) third =
      koszulPolar code first third +
        koszulPolar code second third := by
  simp only [koszulPolar, Pi.add_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  ring

/-- Additivity in the second parity vector. -/
theorem koszulPolar_add_right (code : RawCode)
    (first second third : Fin code.edgeCount → ZMod 2) :
    koszulPolar code first (second + third) =
      koszulPolar code first second +
        koszulPolar code first third := by
  rw [koszulPolar_comm code first (second + third),
    koszulPolar_add_left,
    koszulPolar_comm code second first,
    koszulPolar_comm code third first]

/-- The polarization is alternating in characteristic two. -/
theorem koszulPolar_self (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2) :
    koszulPolar code bits bits = 0 := by
  unfold koszulPolar
  apply Finset.sum_eq_zero
  intro ij _
  have htwo : (2 : ZMod 2) = 0 := by decide
  simp [← two_mul, htwo]

/-- Finite additivity in the first argument. -/
theorem koszulPolar_sum_left {ι : Type*}
    (code : RawCode) (items : Finset ι)
    (vectors : ι → Fin code.edgeCount → ZMod 2)
    (second : Fin code.edgeCount → ZMod 2) :
    koszulPolar code (∑ item ∈ items, vectors item) second =
      ∑ item ∈ items, koszulPolar code (vectors item) second := by
  classical
  induction items using Finset.induction_on with
  | empty => simp [koszulPolar]
  | @insert item items hnot ih =>
      simp [hnot, koszulPolar_add_left, ih]

/-- Finite additivity in the second argument. -/
theorem koszulPolar_sum_right {ι : Type*}
    (code : RawCode)
    (first : Fin code.edgeCount → ZMod 2)
    (items : Finset ι)
    (vectors : ι → Fin code.edgeCount → ZMod 2) :
    koszulPolar code first (∑ item ∈ items, vectors item) =
      ∑ item ∈ items, koszulPolar code first (vectors item) := by
  rw [koszulPolar_comm, koszulPolar_sum_left]
  apply Finset.sum_congr rfl
  intro item _
  exact koszulPolar_comm code _ _

/-- Scalar linearity in the first parity vector. -/
theorem koszulPolar_smul_left (code : RawCode)
    (scalar : ZMod 2)
    (first second : Fin code.edgeCount → ZMod 2) :
    koszulPolar code (scalar • first) second =
      scalar • koszulPolar code first second := by
  simp only [koszulPolar, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  ring

/-- Scalar linearity in the second parity vector. -/
theorem koszulPolar_smul_right (code : RawCode)
    (scalar : ZMod 2)
    (first second : Fin code.edgeCount → ZMod 2) :
    koszulPolar code first (scalar • second) =
      scalar • koszulPolar code first second := by
  rw [koszulPolar_comm, koszulPolar_smul_left,
    koszulPolar_comm]

/-- The coefficient of one edge in the second argument of the polar
form. -/
def koszulPolarCoefficient (code : RawCode)
    (first : Fin code.edgeCount → ZMod 2)
    (edge : Fin code.edgeCount) : ZMod 2 :=
  koszulPolar code first (Pi.single edge 1)

/-- Recover a binary edge vector from its single-edge coordinates. -/
theorem edgeBits_eq_sum_single (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2) :
    bits = ∑ edge : Fin code.edgeCount,
      bits edge • Pi.single edge 1 := by
  have hterm (edge : Fin code.edgeCount) :
      bits edge • Pi.single edge (1 : ZMod 2) =
        Pi.single edge (bits edge) := by
    rw [← Pi.single_smul]
    simp
  simpa only [hterm] using
    (LinearMap.sum_single_apply
      (fun _ : Fin code.edgeCount => ZMod 2) bits).symm

/-- The polar form is the dot product of the second edge vector with
the coefficients induced by the first. -/
theorem koszulPolar_eq_sum_coefficient (code : RawCode)
    (first second : Fin code.edgeCount → ZMod 2) :
    koszulPolar code first second =
      ∑ edge : Fin code.edgeCount,
        second edge * koszulPolarCoefficient code first edge := by
  conv_lhs => rw [edgeBits_eq_sum_single code second]
  rw [koszulPolar_sum_right]
  apply Finset.sum_congr rfl
  intro edge _
  rw [koszulPolar_smul_right]
  rfl

/-- Polarization identity, with no planarity hypothesis. -/
theorem koszulBinaryPhase_add (code : RawCode)
    (first second : Fin code.edgeCount → ZMod 2) :
    koszulBinaryPhase code (first + second) =
      koszulBinaryPhase code first +
        koszulBinaryPhase code second +
        koszulPolar code first second := by
  simp only [koszulBinaryPhase_eq_quadratic, Pi.add_apply,
    koszulPolar, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  ring

/-- The exact geometric consequence needed for phase masks. -/
def KoszulPolarVanishesOnEvenFlows (code : RawCode) : Prop :=
  ∀ first second : evenEdgeFlows code,
    koszulPolar code first.val second.val = 0

/-- Additivity of the restricted phase is equivalent to vanishing of
its polar form on even flows. -/
theorem koszulAdditive_iff_polarVanishes (code : RawCode) :
    KoszulAdditiveOnEvenFlows code ↔
      KoszulPolarVanishesOnEvenFlows code := by
  constructor
  · intro hadd first second
    have h := koszulBinaryPhase_add code first.val second.val
    have ha := hadd first second
    simp only [Submodule.coe_add] at ha
    rw [ha] at h
    have hzero :
        koszulBinaryPhase code first.val +
            koszulBinaryPhase code second.val +
            koszulPolar code first.val second.val =
          koszulBinaryPhase code first.val +
            koszulBinaryPhase code second.val + 0 := by
      simpa using h.symm
    exact add_left_cancel hzero
  · intro hpolar first second
    have h := koszulBinaryPhase_add code first.val second.val
    simpa [hpolar first second] using h

end Undec.Core.Holant.Core
