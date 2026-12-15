module

public import Undec.Core.Holant.Core.SuperKoszulPolar

/-!
# Polarization of the inversion phase for a finite ordered set

For two linear orders on the same finite letters, the polar form of
the inversion parity is a sum of the prefix parities in both orders.
The ranks need only be injective; they need not be consecutive.
-/

@[expose] public section

namespace Undec.Core.Holant.Core

open Undec.Core.Holant.Statement
open scoped Classical

private theorem indicator_xor_order
    {n : ℕ} (rank : Fin n → ℕ) (hinj : Function.Injective rank)
    (i j : Fin n) :
    ((if i < j ∧ rank i > rank j then (1 : ZMod 2) else 0) +
      (if j < i ∧ rank j > rank i then 1 else 0)) =
      (if j < i then 1 else 0) +
        (if rank j < rank i then 1 else 0) := by
  by_cases hij : i = j
  · subst j
    simp
  · have hrank : rank i ≠ rank j := fun h => hij (hinj h)
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
      rcases lt_trichotomy (rank i) (rank j) with hr | hr | hr
      · simp [hlt, hnot, hr, not_lt.mpr (le_of_lt hr)]
      · exact False.elim (hrank hr)
      · simp [hlt, hnot, hr, not_lt.mpr (le_of_lt hr)]
    · exact False.elim (hij heq)
    · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
      rcases lt_trichotomy (rank i) (rank j) with hr | hr | hr
      · simp [hgt, hnot, hr, not_lt.mpr (le_of_lt hr)]
      · exact False.elim (hrank hr)
      · have htwo : (1 : ZMod 2) + 1 = 0 := by decide
        simp [hgt, hnot, hr, not_lt.mpr (le_of_lt hr), htwo]

/-- The inversion polar form for an ordered finite set with distinct
target ranks. -/
def orderInversionPolar {n : ℕ} (rank : Fin n → ℕ)
    (first second : Fin n → ZMod 2) : ZMod 2 :=
  ∑ ij : Fin n × Fin n,
    (if ij.1 < ij.2 ∧ rank ij.1 > rank ij.2 then
      (1 : ZMod 2) else 0) *
        (first ij.1 * second ij.2 + second ij.1 * first ij.2)

/-- An inversion is exactly a disagreement of the two orders. Hence
the polar pairing is given by the two prefix sums. -/
theorem orderInversionPolar_eq_prefix
    {n : ℕ} (rank : Fin n → ℕ)
    (hinj : Function.Injective rank)
    (first second : Fin n → ZMod 2) :
    orderInversionPolar rank first second =
      ∑ i : Fin n, second i *
        ((∑ j : Fin n, if j < i then first j else 0) +
          (∑ j : Fin n, if rank j < rank i then first j else 0)) := by
  classical
  unfold orderInversionPolar
  rw [Fintype.sum_prod_type]
  -- Put both halves of the polar form in the same outer-variable order.
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        (if i < j ∧ rank i > rank j then (1 : ZMod 2) else 0) *
          (first i * second j + second i * first j)) =
      (∑ i : Fin n, ∑ j : Fin n,
        (if i < j ∧ rank i > rank j then (1 : ZMod 2) else 0) *
          first i * second j) +
        (∑ i : Fin n, ∑ j : Fin n,
          (if i < j ∧ rank i > rank j then (1 : ZMod 2) else 0) *
            second i * first j) := by
        simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
    _ =
      ∑ i : Fin n, ∑ j : Fin n,
        second i * first j *
          ((if i < j ∧ rank i > rank j then (1 : ZMod 2) else 0) +
            (if j < i ∧ rank j > rank i then 1 else 0)) := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ i : Fin n, second i *
        ((∑ j : Fin n, if j < i then first j else 0) +
          (∑ j : Fin n, if rank j < rank i then first j else 0)) := by
        simp_rw [indicator_xor_order rank hinj]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_add, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring

/-- The paired target numbering separates every edge and side dart. -/
theorem pairedRank_injective (code : RawCode) :
    Function.Injective (pairedRank (code := code)) := by
  rintro ⟨first, firstSide⟩ ⟨second, secondSide⟩ h
  cases firstSide <;> cases secondSide <;>
    simp [pairedRank] at h ⊢ <;>
    omega

/-- Unit incidence makes the displayed half-edge list duplicate free. -/
theorem orderedDarts_nodup (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (orderedDarts code).Nodup := by
  have hleftNodup : (sidePorts code.left).Nodup :=
    List.nodup_iff_count_le_one.mpr (fun edge =>
      (hleft edge).le)
  have hrightNodup : (sidePorts code.right).Nodup :=
    List.nodup_iff_count_le_one.mpr (fun edge =>
      (hright edge).le)
  apply List.nodup_append.mpr
  constructor
  · exact hleftNodup.map (by intro a b h; exact congrArg Prod.fst h)
  constructor
  · exact hrightNodup.map (by intro a b h; exact congrArg Prod.fst h)
  · intro dart hdleft other hdright
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hdleft
    obtain ⟨otherEdge, _, rfl⟩ := List.mem_map.mp hdright
    simp

/-- A well-formed code's displayed positions enumerate every dart
exactly once. -/
noncomputable def orderedDartEquiv (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    Fin (orderedDarts code).length ≃ Dart code :=
  Equiv.ofBijective (orderedDarts code).get
    ⟨List.nodup_iff_injective_get.mp
      (orderedDarts_nodup code hleft hright), by
      rintro ⟨edge, side⟩
      have hmem : (edge, side) ∈ orderedDarts code := by
        cases side with
        | false =>
            have h : edge ∈ sidePorts code.left :=
              List.count_pos_iff.mp (by rw [hleft edge]; omega)
            simp [orderedDarts, h]
        | true =>
            have h : edge ∈ sidePorts code.right :=
              List.count_pos_iff.mp (by rw [hright edge]; omega)
            simp [orderedDarts, h]
      exact List.mem_iff_get.mp hmem⟩

/-- Prefix parity before one dart in the code's concatenated source
order. -/
noncomputable def sourcePrefixAtDart (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : Fin code.edgeCount → ZMod 2)
    (dart : Dart code) : ZMod 2 :=
  ∑ j : Fin (orderedDarts code).length,
    if j < (orderedDartEquiv code hleft hright).symm dart then
      bits ((orderedDarts code).get j).1 else 0

/-- Prefix parity before one dart in the numeric `(-,+)` target
order. -/
def targetPrefixAtDart (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2)
    (dart : Dart code) : ZMod 2 :=
  ∑ other : Dart code,
    if pairedRank other < pairedRank dart then
      bits other.1 else 0

/-- Numeric target order places the right dart of each edge before its
left dart, so every earlier edge contributes two equal bits. -/
theorem targetPrefixAtDart_right (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2)
    (edge : Fin code.edgeCount) :
    targetPrefixAtDart code bits (edge, true) = 0 := by
  unfold targetPrefixAtDart
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  apply Finset.sum_eq_zero
  intro other _
  have hfalse :
      (pairedRank (other, false) < pairedRank (edge, true)) ↔
        other < edge := by
    simp [pairedRank]
    omega
  have htrue :
      (pairedRank (other, true) < pairedRank (edge, true)) ↔
        other < edge := by
    simp [pairedRank]
  simp only [hfalse, htrue]
  split_ifs
  · have htwo : (2 : ZMod 2) = 0 := by decide
    simp [← two_mul, htwo]
  · simp

/-- In target order, the only unpaired earlier letter before a left
dart is that edge's own right dart. -/
theorem targetPrefixAtDart_left (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2)
    (edge : Fin code.edgeCount) :
    targetPrefixAtDart code bits (edge, false) = bits edge := by
  unfold targetPrefixAtDart
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  calc
    (∑ other : Fin code.edgeCount,
      ((if pairedRank (other, true) < pairedRank (edge, false) then
          bits other else 0) +
        (if pairedRank (other, false) < pairedRank (edge, false) then
          bits other else 0))) =
      ∑ other : Fin code.edgeCount,
        if other = edge then bits edge else 0 := by
          apply Finset.sum_congr rfl
          intro other _
          have hfalse :
              (pairedRank (other, false) < pairedRank (edge, false)) ↔
                other < edge := by
            simp [pairedRank]
          have htrue :
              (pairedRank (other, true) < pairedRank (edge, false)) ↔
                other ≤ edge := by
            simp [pairedRank]
          simp only [hfalse, htrue]
          rcases lt_trichotomy other edge with hlt | heq | hgt
          · have htwo : bits other + bits other = 0 := by
              have h2 : (2 : ZMod 2) = 0 := by decide
              simp [← two_mul, h2]
            simp [hlt, le_of_lt hlt, ne_of_lt hlt, htwo]
          · subst other
            simp
          · simp [not_lt_of_ge (le_of_lt hgt),
              not_le_of_gt hgt, ne_of_gt hgt]
    _ = bits edge := by simp

/-- The literal Koszul polar form is the generic ordered-set inversion
polar form on its displayed half-edge positions. -/
theorem koszulPolar_eq_orderInversionPolar (code : RawCode)
    (first second : Fin code.edgeCount → ZMod 2) :
    koszulPolar code first second =
      orderInversionPolar
        (fun i => pairedRank ((orderedDarts code).get i))
        (fun i => first ((orderedDarts code).get i).1)
        (fun i => second ((orderedDarts code).get i).1) := rfl

/-- The code's polar form as two finite prefix sums over all displayed
darts: one in source order, one in numeric paired order. -/
theorem koszulPolar_eq_orderedDartPrefixes (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (first second : Fin code.edgeCount → ZMod 2) :
    koszulPolar code first second =
      ∑ i : Fin (orderedDarts code).length,
        second ((orderedDarts code).get i).1 *
          ((∑ j : Fin (orderedDarts code).length,
              if j < i then first ((orderedDarts code).get j).1 else 0) +
            (∑ j : Fin (orderedDarts code).length,
              if pairedRank ((orderedDarts code).get j) <
                  pairedRank ((orderedDarts code).get i) then
                first ((orderedDarts code).get j).1 else 0)) := by
  rw [koszulPolar_eq_orderInversionPolar]
  exact orderInversionPolar_eq_prefix
    (fun i => pairedRank ((orderedDarts code).get i))
    ((pairedRank_injective code).comp
      (List.nodup_iff_injective_get.mp
        (orderedDarts_nodup code hleft hright)))
    _ _

/-- The coefficient of one edge is the combined source and target
prefix parity of its two half-edge letters. -/
theorem koszulPolarCoefficient_eq_dartPrefixes (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : Fin code.edgeCount → ZMod 2)
    (edge : Fin code.edgeCount) :
    koszulPolarCoefficient code bits edge =
      sourcePrefixAtDart code hleft hright bits (edge, false) +
        sourcePrefixAtDart code hleft hright bits (edge, true) +
        targetPrefixAtDart code bits (edge, false) +
        targetPrefixAtDart code bits (edge, true) := by
  classical
  rw [koszulPolarCoefficient,
    koszulPolar_eq_orderedDartPrefixes code hleft hright]
  simp only [Pi.single_apply]
  let equivalence := orderedDartEquiv code hleft hright
  have htransfer :
      (∑ i : Fin (orderedDarts code).length,
        (if ((orderedDarts code).get i).1 = edge then
          (1 : ZMod 2) else 0) *
          ((∑ j : Fin (orderedDarts code).length,
              if j < i then bits ((orderedDarts code).get j).1 else 0) +
            (∑ j : Fin (orderedDarts code).length,
              if pairedRank ((orderedDarts code).get j) <
                  pairedRank ((orderedDarts code).get i) then
                bits ((orderedDarts code).get j).1 else 0))) =
      ∑ dart : Dart code,
        (if dart.1 = edge then (1 : ZMod 2) else 0) *
          (sourcePrefixAtDart code hleft hright bits dart +
            targetPrefixAtDart code bits dart) := by
    apply Finset.sum_equiv equivalence (by simp)
    intro i _
    have hsource :
        sourcePrefixAtDart code hleft hright bits (equivalence i) =
          ∑ j : Fin (orderedDarts code).length,
            if j < i then bits ((orderedDarts code).get j).1 else 0 := by
      unfold sourcePrefixAtDart
      change (∑ j, if j < equivalence.symm (equivalence i) then
        bits ((orderedDarts code).get j).1 else 0) = _
      rw [Equiv.symm_apply_apply]
    have htarget :
        targetPrefixAtDart code bits (equivalence i) =
          ∑ j : Fin (orderedDarts code).length,
            if pairedRank ((orderedDarts code).get j) <
                pairedRank ((orderedDarts code).get i) then
              bits ((orderedDarts code).get j).1 else 0 := by
      unfold targetPrefixAtDart
      symm
      apply Finset.sum_equiv equivalence (by simp)
      intro j _
      rfl
    rw [hsource, htarget]
    rfl
  rw [htransfer, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp only [mul_add, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib]
  simp
  ring

/-- The paired target order contributes exactly one copy of the
edge's bit to its polar coefficient. -/
theorem koszulPolarCoefficient_eq_sourcePrefixes (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : Fin code.edgeCount → ZMod 2)
    (edge : Fin code.edgeCount) :
    koszulPolarCoefficient code bits edge =
      sourcePrefixAtDart code hleft hright bits (edge, false) +
        sourcePrefixAtDart code hleft hright bits (edge, true) +
        bits edge := by
  rw [koszulPolarCoefficient_eq_dartPrefixes code hleft hright,
    targetPrefixAtDart_left, targetPrefixAtDart_right]
  ring

end Undec.Core.Holant.Core
