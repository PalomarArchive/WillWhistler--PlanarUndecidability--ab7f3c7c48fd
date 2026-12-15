module

public import Undec.Core.Holant.Source.PermutationOrbitQuotient
public import Mathlib.Data.ZMod.Basic

/-! A modular weight bound for the face cycles of a rotation system. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Source
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An orbit avoiding the exceptional points contributes at least `m`
when its weights have positive sum and lift differences modulo `m`. -/
theorem modulus_mul_orbitCount_le_sum_add (m : ℕ) (p : Equiv.Perm α)
    (exceptional : Finset α) (w : α → ℕ) (label : α → ZMod m)
    (difference : ∀ x, (∀ y ∈ exceptional, ¬ p.SameCycle x y) →
      (w x : ZMod m) = label (p x) - label x)
    (positive : ∀ x, (∀ y ∈ exceptional, ¬ p.SameCycle x y) →
      ∃ y, p.SameCycle x y ∧ 0 < w y) :
    m * Permutation.orbitCount p ≤ (∑ x, w x) + m * exceptional.card := by
  classical
  let _ : Fintype (Permutation.OrbitQuotient p) := Fintype.ofFinite _
  let orbitOf (x : α) : Permutation.OrbitQuotient p := ⟦x⟧
  let fiber (o : Permutation.OrbitQuotient p) := Finset.univ.filter (fun x => orbitOf x = o)
  let excluded := exceptional.image orbitOf
  have avoids (x : α) (clean : orbitOf x ∉ excluded) :
      ∀ y ∈ exceptional, ¬ p.SameCycle x y := by
    intro y hy same
    exact clean (Finset.mem_image.mpr ⟨y, hy, Quotient.sound same.symm⟩)
  have orbit_step (x : α) : orbitOf (p x) = orbitOf x :=
    Quotient.sound ((Equiv.Perm.sameCycle_apply_right).2 (Equiv.Perm.SameCycle.refl p x)).symm
  have fiber_positive (o : Permutation.OrbitQuotient p) (clean : o ∉ excluded) :
      0 < ∑ x ∈ fiber o, w x := by
    revert clean
    refine Quotient.inductionOn o fun x clean => ?_
    obtain ⟨y, same, hy⟩ := positive x (avoids x clean)
    have member : y ∈ fiber (orbitOf x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound same.symm⟩
    exact hy.trans_le (Finset.single_le_sum (fun x _ => Nat.zero_le (w x)) member)
  have fiber_divisible (o : Permutation.OrbitQuotient p) (clean : o ∉ excluded) :
      m ∣ ∑ x ∈ fiber o, w x := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    have same_sum : (∑ x ∈ fiber o, label (p x)) = ∑ x ∈ fiber o, label x := by
      simp only [fiber, Finset.sum_filter]
      simpa only [orbit_step] using
        Equiv.sum_comp p (fun x => if orbitOf x = o then label x else 0)
    have diff_sum : (∑ x ∈ fiber o, (w x : ZMod m)) =
        ∑ x ∈ fiber o, (label (p x) - label x) := by
      refine Finset.sum_congr rfl fun x hx => difference x (avoids x ?_)
      rwa [(Finset.mem_filter.mp hx).2]
    rw [Nat.cast_sum, diff_sum, Finset.sum_sub_distrib, same_sum, sub_self]
  let penalty (o : Permutation.OrbitQuotient p) : ℕ := if o ∈ excluded then m else 0
  have total_penalty : (∑ o, penalty o) ≤ m * exceptional.card := by
    have card : excluded.card ≤ exceptional.card := Finset.card_image_le
    calc
      (∑ o, penalty o) = m * excluded.card := by
        simp [penalty, Nat.mul_comm]
      _ ≤ m * exceptional.card := Nat.mul_le_mul_left m card
  calc
    m * Permutation.orbitCount p = ∑ _ : Permutation.OrbitQuotient p, m := by
      rw [← Permutation.card_orbitQuotient, Nat.card_eq_fintype_card]
      simp [Nat.mul_comm]
    _ ≤ ∑ o, ((∑ x ∈ fiber o, w x) + penalty o) := by
      apply Finset.sum_le_sum
      intro o _
      by_cases bad : o ∈ excluded
      · simp [penalty, bad]
      · simpa [penalty, bad] using Nat.le_of_dvd (fiber_positive o bad) (fiber_divisible o bad)
    _ ≤ (∑ x, w x) + m * exceptional.card := by
      rw [Finset.sum_add_distrib, Finset.sum_fiberwise Finset.univ orbitOf w]
      exact Nat.add_le_add_left total_penalty _

/-- If natural-number weights lift differences of labels modulo `m` and each orbit
has a positive weight, every orbit contributes at least `m` to the total. -/
theorem modulus_mul_orbitCount_le_sum (m : ℕ) (p : Equiv.Perm α)
    (w : α → ℕ) (label : α → ZMod m)
    (difference : ∀ x, (w x : ZMod m) = label (p x) - label x)
    (positive : ∀ x, ∃ y, p.SameCycle x y ∧ 0 < w y) :
    m * Permutation.orbitCount p ≤ ∑ x, w x := by
  simpa using modulus_mul_orbitCount_le_sum_add m p ∅ w label
    (fun x _ => difference x) (fun x _ => positive x)

/-- The weighted face bound modulo five. -/
theorem five_mul_orbitCount_le_sum (p : Equiv.Perm α)
    (w : α → ℕ) (label : α → ZMod 5)
    (difference : ∀ x, (w x : ZMod 5) = label (p x) - label x)
    (positive : ∀ x, ∃ y, p.SameCycle x y ∧ 0 < w y) :
    5 * Permutation.orbitCount p ≤ ∑ x, w x :=
  modulus_mul_orbitCount_le_sum 5 p w label difference positive

end Undec.SingleConstraint
