module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinCrossComponentPointwise
public import Undec.Core.Holant.Source.GeneratedComponentInvariant

/-!
# Invariant cuts through fixed-dart corner joins

A predicate constant on the two corners of each join remains invariant
under rotation and pairing throughout the fold. Opposite sides of
such a cut cannot become connected. The lemma makes no planarity
assumption and applies to predicates induced by initial crossing
intervals.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open scoped Classical

private theorem swap_predicate_iff {α : Type*}
    (predicate : α → Prop) [DecidableEq α]
    (first second point : α)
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

namespace FixedDartMap

def pairingTarget {n : ℕ} (state : FixedDartMap n)
    (dart : Fin n) : Fin n :=
  Fin.cast state.property
    (state.val.pairing (Fin.cast state.property.symm dart))

theorem join_rotationTarget {n : ℕ} (state : FixedDartMap n)
    (site : Fin n × Fin n) (dart : Fin n) :
    (state.join site).rotationTarget dart =
      Equiv.swap (state.rotationTarget site.1)
        (state.rotationTarget site.2) (state.rotationTarget dart) := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  rfl

theorem join_pairingTarget {n : ℕ} (state : FixedDartMap n)
    (site : Fin n × Fin n) (dart : Fin n) :
    (state.join site).pairingTarget dart =
      state.pairingTarget dart := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  rfl

theorem join_preserves_predicate
    {n : ℕ} (state : FixedDartMap n)
    (predicate : Fin n → Prop)
    (hrotation : ∀ dart,
      predicate (state.rotationTarget dart) ↔ predicate dart)
    (hpairing : ∀ dart,
      predicate (state.pairingTarget dart) ↔ predicate dart)
    (site : Fin n × Fin n)
    (hsite : predicate site.1 ↔ predicate site.2) :
    (∀ dart,
      predicate ((state.join site).rotationTarget dart) ↔
        predicate dart) ∧
    (∀ dart,
      predicate ((state.join site).pairingTarget dart) ↔
        predicate dart) := by
  have htargets :
      predicate (state.rotationTarget site.1) ↔
        predicate (state.rotationTarget site.2) :=
    (hrotation site.1).trans (hsite.trans (hrotation site.2).symm)
  constructor
  · intro dart
    rw [state.join_rotationTarget site dart]
    exact (swap_predicate_iff predicate _ _ _ htargets).trans
      (hrotation dart)
  · intro dart
    rw [state.join_pairingTarget site dart]
    exact hpairing dart

theorem joinFold_preserves_predicate
    {n : ℕ} (state : FixedDartMap n)
    (predicate : Fin n → Prop)
    (hrotation : ∀ dart,
      predicate (state.rotationTarget dart) ↔ predicate dart)
    (hpairing : ∀ dart,
      predicate (state.pairingTarget dart) ↔ predicate dart)
    (sites : List (Fin n × Fin n))
    (hsite : ∀ site ∈ sites,
      predicate site.1 ↔ predicate site.2) :
    (∀ dart,
      predicate ((state.joinFold sites).rotationTarget dart) ↔
        predicate dart) ∧
    (∀ dart,
      predicate ((state.joinFold sites).pairingTarget dart) ↔
        predicate dart) := by
  induction sites generalizing state with
  | nil =>
      simpa only [joinFold, List.foldl_nil] using
        And.intro hrotation hpairing
  | cons site rest ih =>
      have hhead := state.join_preserves_predicate predicate
        hrotation hpairing site (hsite site (by simp))
      have htail : ∀ item ∈ rest,
          predicate item.1 ↔ predicate item.2 := by
        intro item hmem
        exact hsite item (by simp [hmem])
      change (∀ dart,
          predicate (((state.join site).joinFold rest).rotationTarget dart) ↔
            predicate dart) ∧
        (∀ dart,
          predicate (((state.join site).joinFold rest).pairingTarget dart) ↔
            predicate dart)
      exact ih (state.join site) hhead.1 hhead.2 htail

theorem notConnected_of_predicate
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (predicate : Fin n → Prop)
    (hrotation : ∀ dart,
      predicate (state.rotationTarget dart) ↔ predicate dart)
    (hpairing : ∀ dart,
      predicate (state.pairingTarget dart) ↔ predicate dart)
    (first second : Fin n)
    (hfirst : predicate first) (hsecond : ¬predicate second) :
    ¬(state.val.componentPermutationSystem hwell).Connected
      (Fin.cast state.property.symm first)
      (Fin.cast state.property.symm second) := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  let system := code.componentPermutationSystem hwell
  have hleft (dart : Fin code.dartCount) :
      predicate (system.left dart) ↔ predicate dart := by
    change predicate (code.rotation dart) ↔ predicate dart
    exact hrotation dart
  have hright (dart : Fin code.dartCount) :
      predicate (system.right dart) ↔ predicate dart := by
    change predicate (code.pairing dart) ↔ predicate dart
    exact hpairing dart
  intro hconnected
  have hinvariant := system.predicate_iff_of_connected
    predicate hleft hright hconnected
  exact hsecond (hinvariant.mp hfirst)

theorem joinFold_notConnected_of_predicate
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (predicate : Fin n → Prop)
    (hrotation : ∀ dart,
      predicate (state.rotationTarget dart) ↔ predicate dart)
    (hpairing : ∀ dart,
      predicate (state.pairingTarget dart) ↔ predicate dart)
    (sites : List (Fin n × Fin n))
    (hsite : ∀ site ∈ sites,
      predicate site.1 ↔ predicate site.2)
    (first second : Fin n)
    (hfirst : predicate first) (hsecond : ¬predicate second) :
    let final := state.joinFold sites
    ¬(final.val.componentPermutationSystem
      (state.joinFold_wellFormed hwell sites)).Connected
        (Fin.cast final.property.symm first)
        (Fin.cast final.property.symm second) := by
  have hinvariant := state.joinFold_preserves_predicate predicate
    hrotation hpairing sites hsite
  exact (state.joinFold sites).notConnected_of_predicate
    (state.joinFold_wellFormed hwell sites)
    predicate hinvariant.1 hinvariant.2 first second hfirst hsecond

end FixedDartMap
end Undec.Core.Holant.Source
