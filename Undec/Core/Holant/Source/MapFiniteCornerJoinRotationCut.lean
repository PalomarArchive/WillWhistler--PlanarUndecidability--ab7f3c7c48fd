module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinPredicateInvariant
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Vertex cuts through fixed-dart corner joins

A predicate invariant under rotation alone separates vertex cycles.
Corner joins preserve it when the two selected corners have equal
predicate values.  Pairing invariance is not needed for this resource.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

open scoped Classical

theorem joinFold_preserves_rotation_predicate
    {n : ℕ} (state : FixedDartMap n)
    (predicate : Fin n → Prop)
    (hrotation : ∀ dart,
      predicate (state.rotationTarget dart) ↔ predicate dart)
    (sites : List (Fin n × Fin n))
    (hsite : ∀ site ∈ sites,
      predicate site.1 ↔ predicate site.2) :
    ∀ dart,
      predicate ((state.joinFold sites).rotationTarget dart) ↔
        predicate dart := by
  induction sites generalizing state with
  | nil => simpa only [joinFold, List.foldl_nil] using hrotation
  | cons site rest ih =>
      have htargets :
          predicate (state.rotationTarget site.1) ↔
            predicate (state.rotationTarget site.2) :=
        (hrotation site.1).trans
          ((hsite site (by simp)).trans (hrotation site.2).symm)
      have hnext : ∀ dart,
          predicate ((state.join site).rotationTarget dart) ↔
            predicate dart := by
        intro dart
        rw [state.join_rotationTarget]
        have hswap (point : Fin n) :
            predicate (Equiv.swap
              (state.rotationTarget site.1)
              (state.rotationTarget site.2) point) ↔
                predicate point := by
          by_cases hfirst : point = state.rotationTarget site.1
          · subst point
            rw [Equiv.swap_apply_left]
            exact htargets.symm
          by_cases hsecond : point = state.rotationTarget site.2
          · subst point
            rw [Equiv.swap_apply_right]
            exact htargets
          rw [Equiv.swap_apply_of_ne_of_ne hfirst hsecond]
        exact (hswap _).trans (hrotation dart)
      have htail : ∀ item ∈ rest,
          predicate item.1 ↔ predicate item.2 := by
        intro item hmem
        exact hsite item (by simp [hmem])
      change ∀ dart,
        predicate (((state.join site).joinFold rest).rotationTarget dart) ↔
          predicate dart
      exact ih (state.join site) hnext htail

theorem notSameVertex_of_rotation_predicate
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (predicate : Fin n → Prop)
    (hrotation : ∀ dart,
      predicate (state.rotationTarget dart) ↔ predicate dart)
    (first second : Fin n)
    (hfirst : predicate first) (hsecond : ¬ predicate second) :
    ¬(state.val.rotationPermutation hwell).SameCycle
      (Fin.cast state.property.symm first)
      (Fin.cast state.property.symm second) := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  let permutation := code.rotationPermutation hwell
  have hinvariant : ∀ dart,
      predicate (permutation dart) ↔ predicate dart := hrotation
  have hpower : ∀ k : ℕ, ∀ dart,
      predicate ((permutation ^ k) dart) ↔ predicate dart := by
    intro k
    induction k with
    | zero => intro dart; simp
    | succ k ih =>
        intro dart
        rw [pow_succ, Equiv.Perm.mul_apply]
        exact (ih (permutation dart)).trans (hinvariant dart)
  intro hsame
  obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
  change (permutation ^ k) first = second at hk
  have hp := (hpower k first).mpr hfirst
  rw [hk] at hp
  exact hsecond hp

theorem joinFold_notSameVertex_of_rotation_predicate
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (predicate : Fin n → Prop)
    (hrotation : ∀ dart,
      predicate (state.rotationTarget dart) ↔ predicate dart)
    (sites : List (Fin n × Fin n))
    (hsite : ∀ site ∈ sites,
      predicate site.1 ↔ predicate site.2)
    (first second : Fin n)
    (hfirst : predicate first) (hsecond : ¬ predicate second) :
    let final := state.joinFold sites
    ¬(final.val.rotationPermutation
      (state.joinFold_wellFormed hwell sites)).SameCycle
        (Fin.cast final.property.symm first)
        (Fin.cast final.property.symm second) := by
  exact (state.joinFold sites).notSameVertex_of_rotation_predicate
    (state.joinFold_wellFormed hwell sites)
    predicate
    (state.joinFold_preserves_rotation_predicate
      predicate hrotation sites hsite)
    first second hfirst hsecond

end Undec.Core.Holant.Source.FixedDartMap
