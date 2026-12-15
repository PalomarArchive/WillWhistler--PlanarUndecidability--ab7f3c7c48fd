module

public import Undec.Core.Holant.Source.GeneratedComponents
public import Undec.Core.Holant.Source.PermutationOrbitSum

/-!
# Components of a disjoint sum of permutation systems

This module gives the two-generator component calculus its disjoint-sum
operation.  Both generators act independently on the two summands, so the
generated component quotient is explicitly the sum of the two old
quotients and component counts add.

The quotient equivalence is exposed rather than inferred from a numeric
representative algorithm.  This is the neutral initial-state theorem needed
before a later cross-summand swap can be audited as merging exactly two
components.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

variable {α β : Type*}

/-- Disjoint sum of two systems: each generator acts independently on each
summand. -/
def sum
    (first : PermutationSystem α)
    (second : PermutationSystem β) :
    PermutationSystem (α ⊕ β) where
  left :=
    Equiv.Perm.sumCongr
      first.left second.left
  right :=
    Equiv.Perm.sumCongr
      first.right second.right

/-- The separated relation obtained by retaining the generated component
relations within each summand and admitting no cross-summand relation. -/
def SumConnectedRel
    (first : PermutationSystem α)
    (second : PermutationSystem β) :
    (α ⊕ β) → (α ⊕ β) → Prop
  | Sum.inl source, Sum.inl target =>
      first.Connected source target
  | Sum.inr source, Sum.inr target =>
      second.Connected source target
  | _, _ => False

theorem sumConnectedRel_refl
    (first : PermutationSystem α)
    (second : PermutationSystem β)
    (point : α ⊕ β) :
    SumConnectedRel first second point point := by
  cases point <;>
    exact Relation.EqvGen.refl _

theorem sumConnectedRel_symm
    (first : PermutationSystem α)
    (second : PermutationSystem β)
    {source target : α ⊕ β}
    (hrelated :
      SumConnectedRel first second source target) :
    SumConnectedRel first second target source := by
  cases source <;> cases target
  · exact Relation.EqvGen.symm _ _ hrelated
  · exact False.elim hrelated
  · exact False.elim hrelated
  · exact Relation.EqvGen.symm _ _ hrelated

theorem sumConnectedRel_trans
    (first : PermutationSystem α)
    (second : PermutationSystem β)
    {source middle target : α ⊕ β}
    (hfirst :
      SumConnectedRel first second source middle)
    (hsecond :
      SumConnectedRel first second middle target) :
    SumConnectedRel first second source target := by
  cases middle with
  | inl middle =>
      cases source with
      | inl source =>
          cases target with
          | inl target =>
              exact
                Relation.EqvGen.trans _ _ _
                  hfirst hsecond
          | inr target =>
              exact False.elim hsecond
      | inr source =>
          exact False.elim hfirst
  | inr middle =>
      cases source with
      | inl source =>
          exact False.elim hfirst
      | inr source =>
          cases target with
          | inl target =>
              exact False.elim hsecond
          | inr target =>
              exact
                Relation.EqvGen.trans _ _ _
                  hfirst hsecond

/-- One summed-system step is exactly one old step within a single
summand. -/
theorem sum_step_iff
    (first : PermutationSystem α)
    (second : PermutationSystem β)
    (source target : α ⊕ β) :
    (sum first second).Step source target ↔
      match source, target with
      | Sum.inl firstSource, Sum.inl firstTarget =>
          first.Step firstSource firstTarget
      | Sum.inr secondSource, Sum.inr secondTarget =>
          second.Step secondSource secondTarget
      | _, _ => False := by
  cases source <;> cases target <;>
    simp [sum, Step, Permutation.OrbitStep]

/-- Generated connectivity in the summed system is exactly separated
connectivity within the corresponding old summand. -/
theorem sum_connected_iff
    (first : PermutationSystem α)
    (second : PermutationSystem β)
    (source target : α ⊕ β) :
    (sum first second).Connected source target ↔
      SumConnectedRel first second source target := by
  constructor
  · intro hconnected
    induction hconnected with
    | rel source target hstep =>
        have hseparated :=
          (sum_step_iff
            first second source target).mp hstep
        cases source with
        | inl source =>
            cases target with
            | inl target =>
                exact
                  Relation.EqvGen.rel _ _
                    hseparated
            | inr target =>
                exact False.elim hseparated
        | inr source =>
            cases target with
            | inl target =>
                exact False.elim hseparated
            | inr target =>
                exact
                  Relation.EqvGen.rel _ _
                    hseparated
    | refl point =>
        exact sumConnectedRel_refl
          first second point
    | symm source target _ inductionHypothesis =>
        exact sumConnectedRel_symm
          first second inductionHypothesis
    | trans source middle target _ _
        firstInduction secondInduction =>
        exact sumConnectedRel_trans
          first second
          firstInduction secondInduction
  · intro hconnected
    cases source with
    | inl source =>
        cases target with
        | inl target =>
            exact
              Permutation.eqvGen_map_of_rel
                Sum.inl
                (fun firstSource firstTarget hstep =>
                  Relation.EqvGen.rel _ _
                    ((sum_step_iff
                      first second
                      (Sum.inl firstSource)
                      (Sum.inl firstTarget)).mpr
                        hstep))
                hconnected
        | inr target =>
            exact False.elim hconnected
    | inr source =>
        cases target with
        | inl target =>
            exact False.elim hconnected
        | inr target =>
            exact
              Permutation.eqvGen_map_of_rel
                Sum.inr
                (fun secondSource secondTarget hstep =>
                  Relation.EqvGen.rel _ _
                    ((sum_step_iff
                      first second
                      (Sum.inr secondSource)
                      (Sum.inr secondTarget)).mpr
                        hstep))
                hconnected

/-- The component quotient of a disjoint system sum is explicitly the sum
of the two old component quotients. -/
noncomputable def sumComponentQuotientEquiv
    (first : PermutationSystem α)
    (second : PermutationSystem β) :
    (sum first second).ComponentQuotient ≃
      first.ComponentQuotient ⊕
        second.ComponentQuotient where
  toFun :=
    Quotient.lift
      (fun point =>
        match point with
        | Sum.inl firstPoint =>
            Sum.inl ⟦firstPoint⟧
        | Sum.inr secondPoint =>
            Sum.inr ⟦secondPoint⟧)
      (by
        intro source target hconnected
        have hseparated :=
          (sum_connected_iff
            first second source target).mp
              hconnected
        cases source with
        | inl source =>
            cases target with
            | inl target =>
                exact
                  congrArg Sum.inl
                    (Quotient.sound hseparated)
            | inr target =>
                exact False.elim hseparated
        | inr source =>
            cases target with
            | inl target =>
                exact False.elim hseparated
            | inr target =>
                exact
                  congrArg Sum.inr
                    (Quotient.sound hseparated))
  invFun := fun component =>
    match component with
    | Sum.inl firstComponent =>
        Quotient.lift
          (fun point =>
            (⟦Sum.inl point⟧ :
              (sum first second).ComponentQuotient))
          (by
            intro source target hconnected
            exact
              Quotient.sound
                ((sum_connected_iff
                  first second
                  (Sum.inl source)
                  (Sum.inl target)).mpr
                    hconnected))
          firstComponent
    | Sum.inr secondComponent =>
        Quotient.lift
          (fun point =>
            (⟦Sum.inr point⟧ :
              (sum first second).ComponentQuotient))
          (by
            intro source target hconnected
            exact
              Quotient.sound
                ((sum_connected_iff
                  first second
                  (Sum.inr source)
                  (Sum.inr target)).mpr
                    hconnected))
          secondComponent
  left_inv := by
    intro component
    refine Quotient.inductionOn component ?_
    intro point
    cases point <;> rfl
  right_inv := by
    intro component
    cases component with
    | inl firstComponent =>
        refine Quotient.inductionOn firstComponent ?_
        intro point
        rfl
    | inr secondComponent =>
        refine Quotient.inductionOn secondComponent ?_
        intro point
        rfl

/-- Proof-side component counts add under a disjoint system sum. -/
theorem componentCount_sum
    [Finite α] [Finite β]
    (first : PermutationSystem α)
    (second : PermutationSystem β) :
    (sum first second).componentCount =
      first.componentCount +
        second.componentCount := by
  unfold componentCount
  rw [
    Nat.card_congr
      (sumComponentQuotientEquiv
        first second),
    Nat.card_sum
  ]

end Undec.Core.Holant.Source.PermutationSystem
