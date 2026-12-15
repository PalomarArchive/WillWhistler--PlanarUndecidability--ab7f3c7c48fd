module

public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Orbit counts of disjoint permutation sums

The face and vertex permutations of a disjoint pair of maps begin as
`Equiv.Perm.sumCongr` permutations before local splice operations modify
them.  This module proves that their orbit counts add.

The proof exposes an equivalence between the `SameCycle` quotient of the sum
and the sum of the two orbit quotients.  Thus the result remains suitable for
later structural surgery arguments and does not depend on numeric orbit
representatives.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α β : Type*}

/-- Integer powers of a disjoint-sum permutation act independently on both
summands. -/
theorem sumCongr_zpow
    (left : Equiv.Perm α)
    (right : Equiv.Perm β)
    (power : ℤ) :
    (Equiv.Perm.sumCongr left right) ^ power =
      Equiv.Perm.sumCongr
        (left ^ power) (right ^ power) := by
  have hleft :
      Equiv.Perm.sumCongr left right =
        Equiv.Perm.sumCongrHom α β
          (left, right) :=
    rfl
  have hright :
      Equiv.Perm.sumCongr
          (left ^ power) (right ^ power) =
        Equiv.Perm.sumCongrHom α β
          ((left, right) ^ power) :=
    rfl
  rw [hleft, hright, ← map_zpow]

/-- Two left-summand points are in the same sum orbit exactly when their
underlying points are in the same left orbit. -/
theorem sameCycle_sumCongr_inl
    (left : Equiv.Perm α)
    (right : Equiv.Perm β)
    (first second : α) :
    (Equiv.Perm.sumCongr left right).SameCycle
        (Sum.inl first) (Sum.inl second) ↔
      left.SameCycle first second := by
  constructor
  · rintro ⟨power, hpower⟩
    refine ⟨power, ?_⟩
    rw [sumCongr_zpow] at hpower
    exact Sum.inl.inj hpower
  · rintro ⟨power, hpower⟩
    refine ⟨power, ?_⟩
    rw [sumCongr_zpow]
    exact congrArg Sum.inl hpower

/-- Two right-summand points are in the same sum orbit exactly when their
underlying points are in the same right orbit. -/
theorem sameCycle_sumCongr_inr
    (left : Equiv.Perm α)
    (right : Equiv.Perm β)
    (first second : β) :
    (Equiv.Perm.sumCongr left right).SameCycle
        (Sum.inr first) (Sum.inr second) ↔
      right.SameCycle first second := by
  constructor
  · rintro ⟨power, hpower⟩
    refine ⟨power, ?_⟩
    rw [sumCongr_zpow] at hpower
    exact Sum.inr.inj hpower
  · rintro ⟨power, hpower⟩
    refine ⟨power, ?_⟩
    rw [sumCongr_zpow]
    exact congrArg Sum.inr hpower

/-- No orbit of a disjoint-sum permutation crosses from the left summand to
the right summand. -/
theorem not_sameCycle_sumCongr_inl_inr
    (left : Equiv.Perm α)
    (right : Equiv.Perm β)
    (first : α) (second : β) :
    ¬ (Equiv.Perm.sumCongr left right).SameCycle
        (Sum.inl first) (Sum.inr second) := by
  rintro ⟨power, hpower⟩
  rw [sumCongr_zpow] at hpower
  change
    Sum.inl ((left ^ power) first) =
      Sum.inr second at hpower
  exact Sum.inl_ne_inr hpower

/-- The orbit quotient of a disjoint sum is the sum of the two orbit
quotients. -/
def sumOrbitQuotientEquiv
    (left : Equiv.Perm α)
    (right : Equiv.Perm β) :
    OrbitQuotient
        (Equiv.Perm.sumCongr left right) ≃
      OrbitQuotient left ⊕
        OrbitQuotient right where
  toFun :=
    Quotient.lift
      (fun point =>
        match point with
        | Sum.inl leftPoint =>
            Sum.inl ⟦leftPoint⟧
        | Sum.inr rightPoint =>
            Sum.inr ⟦rightPoint⟧)
      (by
        intro first second hsame
        cases first with
        | inl first =>
            cases second with
            | inl second =>
                exact
                  congrArg Sum.inl
                    (Quotient.sound
                      ((sameCycle_sumCongr_inl
                        left right first second).mp
                          hsame))
            | inr second =>
                exact
                  (not_sameCycle_sumCongr_inl_inr
                    left right first second
                    hsame).elim
        | inr first =>
            cases second with
            | inl second =>
                exact
                  (not_sameCycle_sumCongr_inl_inr
                    left right second first
                    hsame.symm).elim
            | inr second =>
                exact
                  congrArg Sum.inr
                    (Quotient.sound
                      ((sameCycle_sumCongr_inr
                        left right first second).mp
                          hsame)))
  invFun := fun orbit =>
    match orbit with
    | Sum.inl leftOrbit =>
        Quotient.lift
          (fun point =>
            (⟦Sum.inl point⟧ :
              OrbitQuotient
                (Equiv.Perm.sumCongr
                  left right)))
          (by
            intro first second hsame
            exact
              Quotient.sound
                ((sameCycle_sumCongr_inl
                  left right first second).mpr
                    hsame))
          leftOrbit
    | Sum.inr rightOrbit =>
        Quotient.lift
          (fun point =>
            (⟦Sum.inr point⟧ :
              OrbitQuotient
                (Equiv.Perm.sumCongr
                  left right)))
          (by
            intro first second hsame
            exact
              Quotient.sound
                ((sameCycle_sumCongr_inr
                  left right first second).mpr
                    hsame))
          rightOrbit
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro point
    cases point <;> rfl
  right_inv := by
    intro orbit
    cases orbit with
    | inl leftOrbit =>
        refine Quotient.inductionOn leftOrbit ?_
        intro point
        rfl
    | inr rightOrbit =>
        refine Quotient.inductionOn rightOrbit ?_
        intro point
        rfl

/-- Orbit count is additive under the disjoint sum of finite
permutations. -/
theorem orbitCount_sumCongr
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (left : Equiv.Perm α)
    (right : Equiv.Perm β) :
    orbitCount
        (Equiv.Perm.sumCongr left right) =
      orbitCount left + orbitCount right := by
  rw [← card_orbitQuotient
      (Equiv.Perm.sumCongr left right),
    ← card_orbitQuotient left,
    ← card_orbitQuotient right,
    Nat.card_congr
      (sumOrbitQuotientEquiv left right),
    Nat.card_sum]

end Undec.Core.Holant.Source.Permutation
