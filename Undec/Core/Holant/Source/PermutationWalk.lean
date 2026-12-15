module

public import Undec.Core.Holant.Source.PermutationOrbits

/-!
# Finite permutation walks

This module is the small relational front door for finite-permutation
surgery.  A forward permutation step generates exactly the usual
`Equiv.Perm.SameCycle` relation, and equivalence-closure paths can be mapped
one generating edge at a time.

Keeping these facts outside any deletion, gluing, map, or topology module
lets later orbit-surgery proofs expose their true neutral dependency.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α β : Type*}

/-- One forward application of a permutation. -/
def OrbitStep (permutation : Equiv.Perm α)
    (first second : α) : Prop :=
  permutation first = second

/-- Map an equivalence closure along a function when each generating edge
maps to an equivalence-closure path. -/
theorem eqvGen_map_of_rel
    {sourceRelation : α → α → Prop}
    {targetRelation : β → β → Prop}
    (map : α → β)
    (hmap :
      ∀ first second,
        sourceRelation first second →
          Relation.EqvGen targetRelation
            (map first) (map second))
    {first second : α}
    (hrelated :
      Relation.EqvGen sourceRelation
        first second) :
    Relation.EqvGen targetRelation
      (map first) (map second) := by
  induction hrelated with
  | rel first second hstep =>
      exact hmap first second hstep
  | refl point =>
      exact Relation.EqvGen.refl (map point)
  | symm first second _ inductionHypothesis =>
      exact Relation.EqvGen.symm _ _
        inductionHypothesis
  | trans first middle last _ _
      firstInduction secondInduction =>
      exact Relation.EqvGen.trans _ _ _
        firstInduction secondInduction

/-- On a finite type, the generated equivalence closure of forward
permutation steps is exactly `SameCycle`. -/
theorem eqvGen_orbitStep_iff_sameCycle
    [Finite α]
    (permutation : Equiv.Perm α)
    (first second : α) :
    Relation.EqvGen
        (OrbitStep permutation) first second ↔
      permutation.SameCycle first second := by
  constructor
  · intro hrelated
    induction hrelated with
    | rel first second hstep =>
        refine ⟨1, ?_⟩
        simpa [OrbitStep] using hstep
    | refl point =>
        exact Equiv.Perm.SameCycle.refl
          permutation point
    | symm first second _ inductionHypothesis =>
        exact inductionHypothesis.symm
    | trans first middle last _ _
        firstInduction secondInduction =>
        exact firstInduction.trans secondInduction
  · intro hsame
    obtain ⟨power, hpower⟩ :=
      hsame.exists_nat_pow_eq
    have hwalk : ∀ power,
        Relation.EqvGen
          (OrbitStep permutation)
          first ((permutation ^ power) first) := by
      intro power
      induction power with
      | zero =>
          simp only [pow_zero]
          exact Relation.EqvGen.refl first
      | succ power inductionHypothesis =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact Relation.EqvGen.trans _ _ _
            inductionHypothesis
            (Relation.EqvGen.rel _ _ rfl)
    have hwalkAtPower := hwalk power
    rwa [hpower] at hwalkAtPower

end Undec.Core.Holant.Source.Permutation
