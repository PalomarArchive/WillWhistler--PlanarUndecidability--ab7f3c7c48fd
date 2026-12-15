module

public import Undec.Core.Holant.Source.PermutationOrbitQuotient
public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteGraphParity

/-!
# Parity telescoping around a permutation orbit

Over `ZMod 2`, the sum of a function and its successor value vanishes
on every individual orbit. This is the local algebra behind the fact
that a dual face cut has even incidence at each graph vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source.Permutation
open scoped Classical

noncomputable section

/-- Applying a permutation does not change its orbit quotient class. -/
theorem orbitClass_apply_eq
    {α : Type*} (rotation : Equiv.Perm α) (point : α) :
    (⟦rotation point⟧ : OrbitQuotient rotation) = ⟦point⟧ := by
  apply Quotient.sound
  exact (show rotation.SameCycle point (rotation point) from
    ⟨1, by simp⟩).symm

/-- The successor difference of any mod-two function has zero sum on
each rotation orbit. No connectivity or planarity is required. -/
theorem sum_successorDifference_on_orbit_eq_zero
    {α : Type*} [Fintype α]
    (rotation : Equiv.Perm α)
    (orbit : OrbitQuotient rotation)
    (value : α → ZMod 2) :
    (∑ point : α,
      if (⟦point⟧ : OrbitQuotient rotation) = orbit then
        value point + value (rotation point) else 0) = 0 := by
  let selected : α → ZMod 2 := fun point =>
    if (⟦point⟧ : OrbitQuotient rotation) = orbit then value point else 0
  have hshift :
      (∑ point : α,
        if (⟦point⟧ : OrbitQuotient rotation) = orbit then
          value (rotation point) else 0) =
        ∑ point : α, selected point := by
    calc
      (∑ point : α,
          if (⟦point⟧ : OrbitQuotient rotation) = orbit then
            value (rotation point) else 0) =
          ∑ point : α, selected (rotation point) := by
        apply Finset.sum_congr rfl
        intro point _
        simp only [selected, orbitClass_apply_eq]
      _ = ∑ point : α, selected point := Equiv.sum_comp rotation selected
  calc
    (∑ point : α,
        if (⟦point⟧ : OrbitQuotient rotation) = orbit then
          value point + value (rotation point) else 0) =
      (∑ point : α, selected point) +
        (∑ point : α,
          if (⟦point⟧ : OrbitQuotient rotation) = orbit then
            value (rotation point) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro point _
      by_cases hpoint : (⟦point⟧ : OrbitQuotient rotation) = orbit <;>
        simp [selected, hpoint]
    _ = 0 := by rw [hshift]; exact CharTwo.add_self_eq_zero _

/-- Successor differences telescope on each permutation orbit in any
additive commutative group. This records the direction of a cut; the
mod-two theorem above only records whether a cut is crossed. -/
theorem sum_successorDelta_on_orbit_eq_zero
    {α A : Type*} [Fintype α] [AddCommGroup A]
    (rotation : Equiv.Perm α)
    (orbit : OrbitQuotient rotation)
    (value : α → A) :
    (∑ point : α,
      if (⟦point⟧ : OrbitQuotient rotation) = orbit then
        value point - value (rotation point) else 0) = 0 := by
  let selected : α → A := fun point =>
    if (⟦point⟧ : OrbitQuotient rotation) = orbit then value point else 0
  have hshift :
      (∑ point : α,
        if (⟦point⟧ : OrbitQuotient rotation) = orbit then
          value (rotation point) else 0) =
        ∑ point : α, selected point := by
    calc
      (∑ point : α,
          if (⟦point⟧ : OrbitQuotient rotation) = orbit then
            value (rotation point) else 0) =
          ∑ point : α, selected (rotation point) := by
        apply Finset.sum_congr rfl
        intro point _
        simp only [selected, orbitClass_apply_eq]
      _ = ∑ point : α, selected point := Equiv.sum_comp rotation selected
  calc
    (∑ point : α,
        if (⟦point⟧ : OrbitQuotient rotation) = orbit then
          value point - value (rotation point) else 0) =
      (∑ point : α, selected point) -
        (∑ point : α,
          if (⟦point⟧ : OrbitQuotient rotation) = orbit then
            value (rotation point) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro point _
      by_cases hpoint : (⟦point⟧ : OrbitQuotient rotation) = orbit <;>
        simp [selected, hpoint]
    _ = 0 := by rw [hshift]; exact sub_self _

/-- If a face marking changes at only two darts of a vertex orbit,
the two directed changes are opposite. -/
theorem successorDelta_two_crossings_opposite
    {α A : Type*} [Fintype α] [AddCommGroup A]
    (rotation : Equiv.Perm α)
    (orbit : OrbitQuotient rotation)
    (value : α → A)
    (first second : α)
    (hfirst : (⟦first⟧ : OrbitQuotient rotation) = orbit)
    (hsecond : (⟦second⟧ : OrbitQuotient rotation) = orbit)
    (hne : first ≠ second)
    (hother : ∀ point : α,
      (⟦point⟧ : OrbitQuotient rotation) = orbit →
      point ≠ first → point ≠ second →
        value point = value (rotation point)) :
    (value first - value (rotation first)) +
      (value second - value (rotation second)) = 0 := by
  let delta : α → A := fun point =>
    if (⟦point⟧ : OrbitQuotient rotation) = orbit then
      value point - value (rotation point) else 0
  have hsum : (∑ point : α, delta point) = 0 :=
    sum_successorDelta_on_orbit_eq_zero rotation orbit value
  have hfirstMem : first ∈ (Finset.univ : Finset α) := Finset.mem_univ first
  have hsecondMem : second ∈ (Finset.univ : Finset α).erase first := by
    simp [hne.symm]
  rw [← Finset.add_sum_erase Finset.univ delta hfirstMem] at hsum
  rw [← Finset.add_sum_erase (Finset.univ.erase first)
    delta hsecondMem] at hsum
  have hrest :
      ∑ point ∈ (Finset.univ.erase first).erase second,
        delta point = 0 := by
    apply Finset.sum_eq_zero
    intro point hpoint
    have hneFirst : point ≠ first := by
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hpoint).2).1
    have hneSecond : point ≠ second :=
      (Finset.mem_erase.mp hpoint).1
    by_cases horbit : (⟦point⟧ : OrbitQuotient rotation) = orbit
    · simp [delta, horbit, hother point horbit hneFirst hneSecond]
    · simp [delta, horbit]
  rw [hrest, add_zero] at hsum
  simpa only [delta, hfirst, hsecond, ↓reduceIte] using hsum

/-- A value unchanged by each step of a permutation cycle is
constant on the cycle's support. -/
theorem value_constant_on_cycle_support
    {α β : Type*} [Fintype α] [DecidableEq α]
    (cycle : Equiv.Perm α) (hcycle : cycle.IsCycle)
    (value : α → β)
    (hstep : ∀ point ∈ cycle.support,
      value (cycle point) = value point)
    {first second : α}
    (hfirst : first ∈ cycle.support)
    (hsecond : second ∈ cycle.support) :
    value first = value second := by
  have hsame : cycle.SameCycle first second :=
    ((Equiv.Perm.isCycle_iff_sameCycle
      (Equiv.Perm.mem_support.mp hfirst)).mp hcycle).mpr
        (Equiv.Perm.mem_support.mp hsecond)
  obtain ⟨count, hreach⟩ := hsame.exists_nat_pow_eq
  have hpow (n : ℕ) : value ((cycle ^ n) first) = value first := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          value ((cycle ^ (n + 1)) first) =
              value (cycle ((cycle ^ n) first)) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
          _ = value ((cycle ^ n) first) :=
            hstep _ ((Equiv.Perm.pow_apply_mem_support).mpr hfirst)
          _ = value first := ih
  have h := hpow count
  rw [hreach] at h
  exact h.symm

end
end Undec.Core.Holant.Algorithm.Pfaffian
