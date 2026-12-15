module

public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Colourings constant on permutation orbits

A colouring invariant under one permutation is equivalent to an
independent colour on each orbit. This is the semantic conversion
between dart assignments and graph-vertex spins.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α β : Type*} [Finite α]
open scoped Classical BigOperators

/-- Invariance under one step implies equality throughout each orbit. -/
theorem colouring_eq_of_sameCycle
    (permutation : Equiv.Perm α) (colour : α → β)
    (hinvariant : ∀ point, colour (permutation point) = colour point)
    {first second : α}
    (hsame : permutation.SameCycle first second) :
    colour first = colour second := by
  obtain ⟨power, hpower⟩ := hsame.exists_nat_pow_eq
  have hiterate (n : ℕ) (point : α) :
      colour ((permutation ^ n) point) = colour point := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hinvariant, ih]
  calc
    colour first = colour ((permutation ^ power) first) :=
      (hiterate power first).symm
    _ = colour second := congrArg colour hpower

/-- Read an invariant colouring as one colour on each orbit. -/
def colouringOnOrbits
    (permutation : Equiv.Perm α) (colour : α → β)
    (hinvariant : ∀ point, colour (permutation point) = colour point) :
    OrbitQuotient permutation → β :=
  Quotient.lift colour
    (fun _first _second hsame =>
      colouring_eq_of_sameCycle permutation colour hinvariant hsame)

/-- A bijection between invariant dart colourings and ordinary spins
assigned to the permutation's vertex orbits. -/
def invariantColouringEquiv
    (permutation : Equiv.Perm α) :
    {colour : α → β //
      ∀ point, colour (permutation point) = colour point} ≃
      (OrbitQuotient permutation → β) where
  toFun colour := colouringOnOrbits permutation
    colour.val colour.property
  invFun spin := ⟨fun point => spin ⟦point⟧, by
    intro point
    apply congrArg spin
    apply Quotient.sound
    exact (Equiv.Perm.sameCycle_apply_left).2
      (Equiv.Perm.SameCycle.refl permutation point)⟩
  left_inv colour := by
    apply Subtype.ext
    funext point
    rfl
  right_inv spin := by
    funext orbit
    refine Quotient.inductionOn orbit ?_
    intro point
    rfl

/-- Finite sums over invariant point-colourings can be indexed by
independent colours on the orbits. -/
theorem sum_invariant_eq_sum_orbits
    [DecidableEq α] [Fintype α] [Fintype β]
    {M : Type*} [AddCommMonoid M]
    (permutation : Equiv.Perm α)
    (value : (α → β) → M) :
    (∑ colour : α → β,
      if ∀ point, colour (permutation point) = colour point then
        value colour else 0) =
      ∑ spin : OrbitQuotient permutation → β,
        value (fun point => spin ⟦point⟧) := by
  classical
  calc
    _ = ∑ colour ∈ (Finset.univ : Finset (α → β)).filter
          (fun colour => ∀ point,
            colour (permutation point) = colour point),
          value colour := by
      rw [Finset.sum_filter]
    _ = ∑ colour : {colour : α → β //
          ∀ point, colour (permutation point) = colour point},
          value colour.1 := by
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = _ := by
      exact (Equiv.sum_comp
        (invariantColouringEquiv (β := β) permutation).symm
        (fun colour => value colour.1)).symm

end Undec.Core.Holant.Source.Permutation
