module

public import Undec.Core.Holant.Source.PermutationSwapSafeWalk
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# First-return segments through a target swap

A marked segment walks from one marked boundary target to the next
without meeting any other marked target. A face-output swap at two
marked targets leaves the interior of every such segment unchanged
and swaps its endpoint. This is the local map-theoretic step behind
the active-target cycle-word updates.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

def FirstReturnSegment
    (permutation : Equiv.Perm α) (marked : Set α)
    (start finish : α) : Prop :=
  ∃ length : ℕ, 0 < length ∧
    (permutation ^ length) start = finish ∧
      ∀ step : ℕ, 0 < step → step < length →
        (permutation ^ step) start ∉ marked

/-- A target swap acts on a first-return segment by swapping only
the final endpoint. The marked set can be kept unchanged. -/
theorem FirstReturnSegment.swap_endpoint
    (permutation : Equiv.Perm α) (marked : Set α)
    (firstTarget secondTarget start finish : α)
    (hfirst : firstTarget ∈ marked)
    (hsecond : secondTarget ∈ marked)
    (hsegment : FirstReturnSegment permutation marked start finish) :
    FirstReturnSegment
      (swap firstTarget secondTarget * permutation)
      marked start (swap firstTarget secondTarget finish) := by
  rcases hsegment with ⟨length, hpositive, hend, havoid⟩
  refine ⟨length, hpositive, ?_, ?_⟩
  · obtain ⟨prior, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt hpositive)
    have hprefix :
        ((swap firstTarget secondTarget * permutation) ^ prior) start =
          (permutation ^ prior) start := by
      apply swap_mul_pow_apply_eq_of_avoids
      intro k hk hkle
      have hnot := havoid k hk (by omega)
      exact ⟨fun heq => hnot (heq ▸ hfirst),
        fun heq => hnot (heq ▸ hsecond)⟩
    rw [pow_succ', mul_apply] at hend
    rw [pow_succ', mul_apply, hprefix, mul_apply, hend]
  · intro step hstep hlt
    have hprefix :
        ((swap firstTarget secondTarget * permutation) ^ step) start =
          (permutation ^ step) start := by
      apply swap_mul_pow_apply_eq_of_avoids
      intro k hk hkle
      have hnot := havoid k hk (by omega)
      exact ⟨fun heq => hnot (heq ▸ hfirst),
        fun heq => hnot (heq ▸ hsecond)⟩
    rw [hprefix]
    exact havoid step hstep hlt

/-- A proposed permutation on marked targets is realized by actual
first-return paths of the ambient face permutation. -/
def FirstReturnOnMarked
    (permutation : Equiv.Perm α) (marked : Set α)
    (next : Equiv.Perm α) : Prop :=
  ∀ point ∈ marked,
    FirstReturnSegment permutation marked point (next point)

/-- The first-return permutation changes by the same output swap as
the ambient face permutation, provided both swapped targets are
marked. This statement keeps consumed targets marked; erasing them is
handled by `FirstReturnSegment.concat_erase`. -/
theorem FirstReturnOnMarked.swap
    (permutation : Equiv.Perm α) (marked : Set α)
    (next : Equiv.Perm α) (firstTarget secondTarget : α)
    (hfirst : firstTarget ∈ marked)
    (hsecond : secondTarget ∈ marked)
    (hreturn : FirstReturnOnMarked permutation marked next) :
    FirstReturnOnMarked
      (swap firstTarget secondTarget * permutation) marked
      (swap firstTarget secondTarget * next) := by
  intro point hpoint
  exact FirstReturnSegment.swap_endpoint permutation marked
    firstTarget secondTarget point (next point)
      hfirst hsecond (hreturn point hpoint)

omit [DecidableEq α] in
/-- A finite walk of the marked first-return permutation lifts to an
actual face cycle of the ambient permutation. This form also applies
when the ambient carrier is infinite. -/
theorem FirstReturnOnMarked.sameCycle_of_pow
    (permutation : Equiv.Perm α) (marked : Set α)
    (next : Equiv.Perm α)
    (hreturn : FirstReturnOnMarked permutation marked next)
    (hclosed : ∀ point ∈ marked, next point ∈ marked)
    (first second : α) (hfirst : first ∈ marked)
    (count : ℕ) (hcount : (next ^ count) first = second) :
    permutation.SameCycle first second := by
  have horbit : ∀ steps : ℕ,
      (next ^ steps) first ∈ marked ∧
        permutation.SameCycle first ((next ^ steps) first) := by
    intro steps
    induction steps with
    | zero =>
        exact ⟨by simpa using hfirst, ⟨0, by simp⟩⟩
    | succ steps ih =>
        have hsegment := hreturn ((next ^ steps) first) ih.1
        rcases hsegment with ⟨length, hpositive, hend, havoid⟩
        have hlocal : permutation.SameCycle
            ((next ^ steps) first) (next ((next ^ steps) first)) := by
          refine ⟨(length : ℤ), ?_⟩
          simpa only [zpow_natCast] using hend
        rw [pow_succ', mul_apply]
        exact ⟨hclosed _ ih.1, ih.2.trans hlocal⟩
  rw [← hcount]
  exact (horbit count).2

omit [DecidableEq α] in
/-- On a finite carrier every marked-return cycle lifts to an ambient
face cycle. -/
theorem FirstReturnOnMarked.sameCycle
    [Finite α]
    (permutation : Equiv.Perm α) (marked : Set α)
    (next : Equiv.Perm α)
    (hreturn : FirstReturnOnMarked permutation marked next)
    (hclosed : ∀ point ∈ marked, next point ∈ marked)
    (first second : α) (hfirst : first ∈ marked)
    (hcycle : next.SameCycle first second) :
    permutation.SameCycle first second := by
  obtain ⟨count, hcount⟩ := hcycle.exists_nat_pow_eq
  exact hreturn.sameCycle_of_pow permutation marked next
    hclosed first second hfirst count hcount

omit [DecidableEq α] in
/-- Finite order of the marked-return permutation suffices when the
ambient carrier itself is infinite. -/
theorem FirstReturnOnMarked.sameCycle_of_finiteOrder
    (permutation : Equiv.Perm α) (marked : Set α)
    (next : Equiv.Perm α) (hfinite : IsOfFinOrder next)
    (hreturn : FirstReturnOnMarked permutation marked next)
    (hclosed : ∀ point ∈ marked, next point ∈ marked)
    (first second : α) (hfirst : first ∈ marked)
    (hcycle : next.SameCycle first second) :
    permutation.SameCycle first second := by
  rcases hcycle with ⟨exponent, hexponent⟩
  let count := (exponent % (orderOf next : ℤ)).toNat
  have hnonnegative : 0 ≤ exponent % (orderOf next : ℤ) :=
    Int.emod_nonneg _ (by
      exact_mod_cast (Nat.ne_of_gt
        (IsOfFinOrder.orderOf_pos hfinite)))
  have hwalk : (next ^ count) first = second := by
    rw [← zpow_natCast, show (count : ℤ) =
        exponent % (orderOf next : ℤ) from
          Int.toNat_of_nonneg hnonnegative]
    rw [zpow_mod_orderOf]
    exact hexponent
  exact hreturn.sameCycle_of_pow permutation marked next
    hclosed first second hfirst count hwalk

/-- A distinct marked word of length at least two certifies that any
two of its labels lie on the same ambient face, once its cyclic
successor is realized by exact first-return paths. -/
theorem FirstReturnOnMarked.formPerm_sameCycle
    (permutation : Equiv.Perm α) (word : List α)
    (hnodup : word.Nodup) (hlength : 2 ≤ word.length)
    (hreturn : FirstReturnOnMarked permutation
      {point | point ∈ word} (List.formPerm word))
    (first second : α)
    (hfirst : first ∈ word) (hsecond : second ∈ word) :
    permutation.SameCycle first second := by
  have hfinite : IsOfFinOrder (List.formPerm word) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨word.length, by omega,
      List.formPerm_pow_length_eq_one_of_nodup word hnodup⟩
  have hclosed : ∀ point ∈ ({point | point ∈ word} : Set α),
      List.formPerm word point ∈ {point | point ∈ word} := by
    intro point hpoint
    exact List.formPerm_apply_mem_of_mem hpoint
  have hcycle : (List.formPerm word).SameCycle first second := by
    apply (List.isCycle_formPerm hnodup hlength).sameCycle
    · exact (List.formPerm_apply_mem_ne_self_iff
        word hnodup first hfirst).mpr hlength
    · exact (List.formPerm_apply_mem_ne_self_iff
        word hnodup second hsecond).mpr hlength
  exact hreturn.sameCycle_of_finiteOrder permutation
    {point | point ∈ word} (List.formPerm word) hfinite
    hclosed first second hfirst hcycle

omit [DecidableEq α] in
private theorem pow_add_apply
    (permutation : Equiv.Perm α) (first second : ℕ) (point : α) :
    (permutation ^ (first + second)) point =
      (permutation ^ second) ((permutation ^ first) point) := by
  have hpow : permutation ^ (first + second) =
      permutation ^ second * permutation ^ first := by
    rw [← pow_add, add_comm]
  rw [hpow, mul_apply]

omit [DecidableEq α] in
/-- Forgetting an intermediate marked target concatenates its two
successive first-return segments. -/
theorem FirstReturnSegment.concat_erase
    (permutation : Equiv.Perm α) (marked : Set α)
    (start middle finish : α)
    (hfirst : FirstReturnSegment permutation marked start middle)
    (hsecond : FirstReturnSegment permutation marked middle finish) :
    FirstReturnSegment permutation (marked \ {middle}) start finish := by
  rcases hfirst with ⟨firstLength, hfirstPositive, hfirstEnd,
    hfirstAvoid⟩
  rcases hsecond with ⟨secondLength, hsecondPositive, hsecondEnd,
    hsecondAvoid⟩
  refine ⟨firstLength + secondLength, by omega, ?_, ?_⟩
  · rw [pow_add_apply, hfirstEnd]
    exact hsecondEnd
  · intro step hpositive hshort hmem
    rcases lt_trichotomy step firstLength with hbefore | heq | hafter
    · exact hfirstAvoid step hpositive hbefore hmem.1
    · subst step
      rw [hfirstEnd] at hmem
      exact hmem.2 (by simp)
    · have hsplit : step = firstLength + (step - firstLength) := by
        omega
      rw [hsplit, pow_add_apply, hfirstEnd] at hmem
      exact hsecondAvoid (step - firstLength)
        (by omega) (by omega) hmem.1

omit [DecidableEq α] in
/-- Avoiding a larger marked set implies avoiding a smaller one. -/
theorem FirstReturnSegment.mono
    (permutation : Equiv.Perm α)
    (larger smaller : Set α) (hsubset : smaller ⊆ larger)
    (start finish : α)
    (hsegment : FirstReturnSegment permutation larger start finish) :
    FirstReturnSegment permutation smaller start finish := by
  rcases hsegment with ⟨length, hpositive, hend, havoid⟩
  exact ⟨length, hpositive, hend,
    fun step hstep hlt hmem =>
      havoid step hstep hlt (hsubset hmem)⟩

/-- A permutation with one point removed from its cyclic return
order. The removed point becomes fixed, and its predecessor jumps to
its former successor. -/
def eraseReturnPoint (next : Equiv.Perm α) (point : α) :
    Equiv.Perm α :=
  swap point (next point) * next

theorem eraseReturnPoint_fixed
    (next : Equiv.Perm α) (point : α) :
    eraseReturnPoint next point point = point := by
  simp [eraseReturnPoint]

/-- Removing one marked target updates the return permutation by
splicing the two segments adjacent to it. This includes the case
where the marked cycle has only one point. -/
theorem FirstReturnOnMarked.erase
    (permutation : Equiv.Perm α) (marked : Set α)
    (next : Equiv.Perm α) (point : α)
    (hpoint : point ∈ marked)
    (hreturn : FirstReturnOnMarked permutation marked next) :
    FirstReturnOnMarked permutation (marked \ {point})
      (eraseReturnPoint next point) := by
  intro start hstart
  have hstartMarked : start ∈ marked := hstart.1
  have hstartNe : start ≠ point := by
    intro heq
    exact hstart.2 (by simp [heq])
  by_cases hnext : next start = point
  · have hfirst := hreturn start hstartMarked
    rw [hnext] at hfirst
    have hsecond := hreturn point hpoint
    have hsegment := FirstReturnSegment.concat_erase
      permutation marked start point (next point) hfirst hsecond
    simpa [eraseReturnPoint, hnext] using hsegment
  · have hnextNe : next start ≠ next point := by
      intro heq
      exact hstartNe (next.injective heq)
    have hsegment := FirstReturnSegment.mono permutation
      marked (marked \ {point}) (by intro x hx; exact hx.1)
      start (next start) (hreturn start hstartMarked)
    simpa [eraseReturnPoint,
      Equiv.swap_apply_of_ne_of_ne hnext hnextNe] using hsegment

/-- Erasing a point also preserves closure of the remaining marked
set under the spliced return permutation. -/
theorem eraseReturnPoint_closed
    (marked : Set α) (next : Equiv.Perm α) (point : α)
    (hclosed : ∀ x ∈ marked, next x ∈ marked)
    (start : α) (hstart : start ∈ marked \ {point}) :
    eraseReturnPoint next point start ∈ marked \ {point} := by
  have hstartNe : start ≠ point := by
    intro heq
    exact hstart.2 (by simp [heq])
  by_cases hnext : next start = point
  · have hpoint : point ∈ marked := hnext ▸ hclosed start hstart.1
    have himage : next point ∈ marked := hclosed point hpoint
    have himageNe : next point ≠ point := by
      intro hfixed
      exact hstartNe (next.injective (hnext.trans hfixed.symm))
    simpa [eraseReturnPoint, hnext] using
      (show next point ∈ marked \ {point} from
        ⟨himage, by simpa using himageNe⟩)
  · have himage : next start ∈ marked := hclosed start hstart.1
    have himageNe : next start ≠ next point := by
      intro heq
      exact hstartNe (next.injective heq)
    simpa [eraseReturnPoint,
      Equiv.swap_apply_of_ne_of_ne hnext himageNe] using
      (show next start ∈ marked \ {point} from
        ⟨himage, by simpa using hnext⟩)

end Undec.Core.Holant.Source.Permutation
