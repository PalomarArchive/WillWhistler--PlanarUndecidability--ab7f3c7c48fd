module

public import Undec.Core.Holant.Source.PermutationMarkedSegmentSwap

/-!
# First returns in an invariant region survive outside output swaps

An output swap at two points outside a forward invariant region
cannot alter any orbit beginning inside that region. This transports
exact marked first-return presentations through packet joins in
other physical columns.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

theorem swap_predicate_iff
    (predicate : α → Prop) (first second point : α)
    (hpair : predicate first ↔ predicate second) :
    predicate (Equiv.swap first second point) ↔ predicate point := by
  by_cases hfirst : point = first
  · subst point
    rw [Equiv.swap_apply_left]
    exact hpair.symm
  by_cases hsecond : point = second
  · subst point
    rw [Equiv.swap_apply_right]
    exact hpair
  rw [Equiv.swap_apply_of_ne_of_ne hfirst hsecond]

theorem swapFold_preserves_predicate
    (start : Equiv.Perm α) (packet : List (α × α))
    (predicate : α → Prop)
    (hstart : ∀ point, predicate (start point) ↔ predicate point)
    (hpairs : ∀ pair ∈ packet,
      predicate pair.1 ↔ predicate pair.2) :
    ∀ point,
      predicate ((packet.foldl (fun current pair =>
        Equiv.swap pair.1 pair.2 * current) start) point) ↔
      predicate point := by
  induction packet generalizing start with
  | nil => simpa using hstart
  | cons pair rest ih =>
      have hpair := hpairs pair (by simp)
      have hnext : ∀ point,
          predicate ((Equiv.swap pair.1 pair.2 * start) point) ↔
            predicate point := by
        intro point
        exact (swap_predicate_iff predicate pair.1 pair.2
          (start point) hpair).trans (hstart point)
      have hrest : ∀ item ∈ rest,
          predicate item.1 ↔ predicate item.2 := by
        intro item hitem
        exact hpairs item (by simp [hitem])
      change ∀ point,
        predicate ((rest.foldl (fun current item =>
          Equiv.swap item.1 item.2 * current)
          (Equiv.swap pair.1 pair.2 * start)) point) ↔ predicate point
      exact ih (Equiv.swap pair.1 pair.2 * start) hnext hrest

theorem swap_mul_pow_apply_eq_of_closed_region
    (permutation : Equiv.Perm α) (region : Set α)
    (first second : α)
    (hclosed : ∀ point ∈ region, permutation point ∈ region)
    (hfirst : first ∉ region) (hsecond : second ∉ region)
    (start : α) (hstart : start ∈ region) (count : ℕ) :
    ((swap first second * permutation) ^ count) start =
      (permutation ^ count) start ∧
    (permutation ^ count) start ∈ region := by
  induction count with
  | zero => simpa using hstart
  | succ count ih =>
      have hnext := hclosed _ ih.2
      have hneFirst : permutation ((permutation ^ count) start) ≠ first := by
        intro heq
        exact hfirst (heq ▸ hnext)
      have hneSecond : permutation ((permutation ^ count) start) ≠ second := by
        intro heq
        exact hsecond (heq ▸ hnext)
      constructor
      · rw [pow_succ', mul_apply, ih.1, mul_apply,
          Equiv.swap_apply_of_ne_of_ne hneFirst hneSecond,
          pow_succ', mul_apply]
      · simpa only [pow_succ', mul_apply] using hnext

/-- The marked first-return program is unchanged by an output swap
whose two targets lie outside a region closed under the original
permutation. -/
theorem FirstReturnOnMarked.swap_outside_closed_region
    (permutation next : Equiv.Perm α)
    (marked region : Set α)
    (first second : α)
    (hclosed : ∀ point ∈ region, permutation point ∈ region)
    (hmarked : marked ⊆ region)
    (hfirst : first ∉ region) (hsecond : second ∉ region)
    (hreturn : FirstReturnOnMarked permutation marked next) :
    FirstReturnOnMarked
      (Equiv.swap first second * permutation) marked next := by
  intro point hpoint
  obtain ⟨length, hpositive, hend, havoid⟩ :=
    hreturn point hpoint
  refine ⟨length, hpositive, ?_, ?_⟩
  · exact (swap_mul_pow_apply_eq_of_closed_region
      permutation region first second hclosed hfirst hsecond
      point (hmarked hpoint) length).1.trans hend
  · intro step hstep hlt
    rw [(swap_mul_pow_apply_eq_of_closed_region
      permutation region first second hclosed hfirst hsecond
      point (hmarked hpoint) step).1]
    exact havoid step hstep hlt

/-- The same closed-region transport through any finite ordered list
of outside output swaps. -/
theorem FirstReturnOnMarked.swapFold_outside_closed_region
    (permutation next : Equiv.Perm α)
    (marked region : Set α)
    (packet : List (α × α))
    (hclosed : ∀ point ∈ region, permutation point ∈ region)
    (hmarked : marked ⊆ region)
    (houtside : ∀ pair ∈ packet,
      pair.1 ∉ region ∧ pair.2 ∉ region)
    (hreturn : FirstReturnOnMarked permutation marked next) :
    FirstReturnOnMarked
      (packet.foldl (fun current pair =>
        Equiv.swap pair.1 pair.2 * current) permutation)
      marked next := by
  induction packet generalizing permutation with
  | nil => simpa using hreturn
  | cons pair rest ih =>
      have hpair := houtside pair (by simp)
      have hclosed' : ∀ point ∈ region,
          (Equiv.swap pair.1 pair.2 * permutation) point ∈ region := by
        intro point hpoint
        have hnext := hclosed point hpoint
        have hfirst : permutation point ≠ pair.1 := by
          intro heq
          exact hpair.1 (heq ▸ hnext)
        have hsecond : permutation point ≠ pair.2 := by
          intro heq
          exact hpair.2 (heq ▸ hnext)
        simpa only [mul_apply,
          Equiv.swap_apply_of_ne_of_ne hfirst hsecond] using hnext
      have hrest : ∀ item ∈ rest,
          item.1 ∉ region ∧ item.2 ∉ region := by
        intro item hitem
        exact houtside item (by simp [hitem])
      change FirstReturnOnMarked
        (rest.foldl (fun current item =>
          Equiv.swap item.1 item.2 * current)
          (Equiv.swap pair.1 pair.2 * permutation)) marked next
      exact ih (Equiv.swap pair.1 pair.2 * permutation)
        hclosed' hrest
        (hreturn.swap_outside_closed_region permutation next
          marked region pair.1 pair.2 hclosed hmarked
          hpair.1 hpair.2)

end Undec.Core.Holant.Source.Permutation
