module

public import Undec.Core.Holant.Source.PermutationOrbitQuotient
public import Mathlib.Tactic

/-!
# Label sums on the medial smoothing cycles

The value of a closed equality-wire system is the number of independent
labels on its cycles. This module proves that finite identity directly
for an arbitrary permutation and any finite wire-label type. It is the
tensor-index calculation behind the physical medial smoothing states;
it does not construct a planar palette query.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation
open scoped Classical BigOperators

variable {α S K : Type*} [Fintype α] [DecidableEq α]
    [Fintype S] [DecidableEq S] [CommSemiring K]

/-- A label assignment constant along a permutation cycle. -/
def PottsMedialInvariantLabel (permutation : Equiv.Perm α) :=
  { label : α → S // ∀ point, label (permutation point) = label point }

noncomputable instance pottsMedialInvariantLabelFintype
    (permutation : Equiv.Perm α) :
    Fintype (PottsMedialInvariantLabel (S := S) permutation) := by
  classical
  unfold PottsMedialInvariantLabel
  infer_instance

omit [Fintype α] [DecidableEq α] [Fintype S] [DecidableEq S] in
private theorem invariantLabel_pow
    (permutation : Equiv.Perm α) (label : α → S)
    (hinvariant : ∀ point, label (permutation point) = label point)
    (count : ℕ) (point : α) :
    label ((permutation ^ count) point) = label point := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [pow_succ', Equiv.Perm.mul_apply,
        hinvariant ((permutation ^ count) point), ih]

omit [DecidableEq α] [Fintype S] [DecidableEq S] in
private theorem invariantLabel_sameCycle
    (permutation : Equiv.Perm α) (label : α → S)
    (hinvariant : ∀ point, label (permutation point) = label point)
    {first second : α}
    (hsame : permutation.SameCycle first second) :
    label first = label second := by
  obtain ⟨count, hcount⟩ := hsame.exists_nat_pow_eq
  rw [← hcount, invariantLabel_pow permutation label hinvariant]

/-- An invariant label is exactly one label per permutation orbit. -/
noncomputable def pottsMedialInvariantLabelEquiv
    (permutation : Equiv.Perm α) :
    PottsMedialInvariantLabel (S := S) permutation ≃
      (OrbitQuotient permutation → S) where
  toFun label := Quotient.lift label.1
    (fun first second hsame => by
      exact invariantLabel_sameCycle permutation label.1 label.2 hsame)
  invFun values := ⟨fun point => values ⟦point⟧, by
    intro point
    show values ⟦permutation point⟧ = values ⟦point⟧
    congr 1
    exact Quotient.sound ⟨-1, by simp⟩⟩
  left_inv label := by
    apply Subtype.ext
    funext point
    rfl
  right_inv values := by
    funext orbit
    induction orbit using Quotient.ind
    rfl

/-- The number of cycle-consistent assignments is `|S|^b`, where `b`
is the number of permutation cycles. -/
theorem pottsMedialInvariantLabel_card
    (permutation : Equiv.Perm α) :
    Fintype.card (PottsMedialInvariantLabel (S := S) permutation) =
      (Fintype.card S) ^ orbitCount permutation := by
  classical
  rw [Fintype.card_congr
    (pottsMedialInvariantLabelEquiv (S := S) permutation),
    Fintype.card_fun]
  simp only [← Nat.card_eq_fintype_card,
    card_orbitQuotient]

/-- Every cycle-consistent label contributes one, while every
inconsistent label contributes zero. -/
theorem pottsMedialEqualityWireSum
    (permutation : Equiv.Perm α) :
    (∑ label : α → S,
      ∏ point : α,
        if label (permutation point) = label point
          then (1 : K) else 0) =
      (Fintype.card S : K) ^ orbitCount permutation := by
  classical
  have hproduct (label : α → S) :
      (∏ point : α,
        if label (permutation point) = label point
          then (1 : K) else 0) =
      if ∀ point, label (permutation point) = label point then 1 else 0 := by
    by_cases h : ∀ point, label (permutation point) = label point
    · simp [h]
    · push Not at h
      obtain ⟨point, hpoint⟩ := h
      rw [ite_eq_right (by push Not; exact ⟨point, hpoint⟩)]
      apply Finset.prod_eq_zero (Finset.mem_univ point)
      simp [hpoint]
  simp_rw [hproduct]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rw [← Fintype.card_subtype
    (fun label : α → S =>
      ∀ point, label (permutation point) = label point)]
  have hcard := pottsMedialInvariantLabel_card (S := S) permutation
  have hcast :
      (Fintype.card (PottsMedialInvariantLabel
        (S := S) permutation) : K) =
        (Fintype.card S : K) ^ orbitCount permutation := by
    simpa only [Nat.cast_pow] using
      congrArg (fun number : ℕ => (number : K)) hcard
  simpa only [PottsMedialInvariantLabel] using hcast

end Undec.Core.Holant.Problem
