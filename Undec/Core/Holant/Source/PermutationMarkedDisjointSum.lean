module

public import Undec.Core.Holant.Source.PermutationMarkedSegmentSwap

/-!
# First returns in disjoint permutation sums

Separate planar cells have disjoint face carriers. Their marked
first-return presentations combine without any interaction, regardless
of the lengths of the two face cycles. This is the algebraic step for
assembling a variable-size forest of Hunt cells.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

private theorem sumCongr_pow_inl
    {α β : Type*} (left : Equiv.Perm α) (right : Equiv.Perm β)
    (count : ℕ) (point : α) :
    ((Equiv.Perm.sumCongr left right) ^ count) (Sum.inl point) =
      Sum.inl ((left ^ count) point) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [pow_succ', mul_apply, ih, pow_succ', mul_apply]
      rfl

private theorem sumCongr_pow_inr
    {α β : Type*} (left : Equiv.Perm α) (right : Equiv.Perm β)
    (count : ℕ) (point : β) :
    ((Equiv.Perm.sumCongr left right) ^ count) (Sum.inr point) =
      Sum.inr ((right ^ count) point) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [pow_succ', mul_apply, ih, pow_succ', mul_apply]
      rfl

/-- The marked points of two disjoint carriers form a marked subset
of their sum. -/
def sumMarked {α β : Type*} (left : Set α) (right : Set β) :
    Set (α ⊕ β) :=
  fun point => point.elim (· ∈ left) (· ∈ right)

/-- First-return segments remain in their original summand. -/
theorem FirstReturnOnMarked.sumCongr
    {α β : Type*}
    (left right : Equiv.Perm α)
    (other otherNext : Equiv.Perm β)
    (leftMarked : Set α) (rightMarked : Set β)
    (hleft : FirstReturnOnMarked left leftMarked right)
    (hright : FirstReturnOnMarked other rightMarked otherNext) :
    FirstReturnOnMarked
      (Equiv.Perm.sumCongr left other)
      (sumMarked leftMarked rightMarked)
      (Equiv.Perm.sumCongr right otherNext) := by
  intro point hpoint
  cases point with
  | inl point =>
      obtain ⟨length, hpositive, hend, havoid⟩ :=
        hleft point hpoint
      refine ⟨length, hpositive, ?_, ?_⟩
      · rw [sumCongr_pow_inl]
        exact congrArg Sum.inl hend
      · intro step hstep hshort hmem
        rw [sumCongr_pow_inl] at hmem
        exact havoid step hstep hshort hmem
  | inr point =>
      obtain ⟨length, hpositive, hend, havoid⟩ :=
        hright point hpoint
      refine ⟨length, hpositive, ?_, ?_⟩
      · rw [sumCongr_pow_inr]
        exact congrArg Sum.inr hend
      · intro step hstep hshort hmem
        rw [sumCongr_pow_inr] at hmem
        exact havoid step hstep hshort hmem

private theorem intertwine_pow
    {α β : Type*} (equiv : α ≃ β)
    (source : Equiv.Perm α) (target : Equiv.Perm β)
    (hstep : ∀ point, equiv (source point) = target (equiv point))
    (count : ℕ) (point : α) :
    equiv ((source ^ count) point) =
      (target ^ count) (equiv point) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [pow_succ', mul_apply, hstep, pow_succ', mul_apply, ih]

/-- A relabelling that intertwines both the ambient permutation and
its marked return transports every finite first-return segment. -/
theorem FirstReturnOnMarked.transport
    {α β : Type*} (equiv : α ≃ β)
    (source sourceReturn : Equiv.Perm α)
    (target targetReturn : Equiv.Perm β)
    (hsource : ∀ point,
      equiv (source point) = target (equiv point))
    (hreturnStep : ∀ point,
      equiv (sourceReturn point) = targetReturn (equiv point))
    (marked : Set α)
    (hreturn : FirstReturnOnMarked source marked sourceReturn) :
    FirstReturnOnMarked target (equiv '' marked) targetReturn := by
  intro point hpoint
  obtain ⟨oldPoint, hmarked, rfl⟩ := hpoint
  obtain ⟨length, hpositive, hend, havoid⟩ :=
    hreturn oldPoint hmarked
  refine ⟨length, hpositive, ?_, ?_⟩
  · calc
      (target ^ length) (equiv oldPoint) =
          equiv ((source ^ length) oldPoint) :=
            (intertwine_pow equiv source target hsource length oldPoint).symm
      _ = equiv (sourceReturn oldPoint) := congrArg equiv hend
      _ = targetReturn (equiv oldPoint) := hreturnStep oldPoint
  · intro step hstep hshort hmem
    obtain ⟨otherPoint, hother, hpointEq⟩ := hmem
    have hsourcePoint : (source ^ step) oldPoint = otherPoint := by
      apply equiv.injective
      rw [intertwine_pow equiv source target hsource]
      exact hpointEq.symm
    exact havoid step hstep hshort (hsourcePoint ▸ hother)

end Undec.Core.Holant.Source.Permutation
