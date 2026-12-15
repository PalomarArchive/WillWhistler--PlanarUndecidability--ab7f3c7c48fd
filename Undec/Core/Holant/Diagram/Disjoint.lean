module

public import Undec.Core.Holant.Diagram.HalfEdge
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Prod

/-!
# Semantic laws for disjoint union

Flag assignments on a disjoint union split into independent assignments on
the two components. Consequently compatibility splits, vertex weights
multiply, and evaluation is multiplicative.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {FirstBoundary SecondBoundary : Type}
variable [Fintype FirstBoundary] [DecidableEq FirstBoundary]
variable [Fintype SecondBoundary] [DecidableEq SecondBoundary]

/-- Compatibility on a disjoint union is componentwise compatibility. -/
theorem compatible_disjointUnion_iff
    (first : HalfEdge R domainCardinality FirstBoundary)
    (second : HalfEdge R domainCardinality SecondBoundary)
    (flagAssignment :
      (first.Flag ⊕ second.Flag) → Domain domainCardinality)
    (boundaryAssignment :
      (FirstBoundary ⊕ SecondBoundary) → Domain domainCardinality) :
    (first.disjointUnion second).Compatible flagAssignment
        boundaryAssignment ↔
      first.Compatible (flagAssignment ∘ Sum.inl)
          (boundaryAssignment ∘ Sum.inl) ∧
        second.Compatible (flagAssignment ∘ Sum.inr)
          (boundaryAssignment ∘ Sum.inr) := by
  constructor
  · rintro ⟨hedges, hboundary⟩
    refine
      ⟨⟨fun flag => ?_, fun boundary => ?_⟩,
        ⟨fun flag => ?_, fun boundary => ?_⟩⟩
    · simpa [disjointUnion] using hedges (Sum.inl flag)
    · simpa [disjointUnion] using hboundary (Sum.inl boundary)
    · simpa [disjointUnion] using hedges (Sum.inr flag)
    · simpa [disjointUnion] using hboundary (Sum.inr boundary)
  · rintro ⟨⟨hfirstEdges, hfirstBoundary⟩,
      ⟨hsecondEdges, hsecondBoundary⟩⟩
    refine ⟨fun flag => ?_, fun boundary => ?_⟩
    · cases flag with
      | inl flag =>
          simpa [disjointUnion] using hfirstEdges flag
      | inr flag =>
          simpa [disjointUnion] using hsecondEdges flag
    · cases boundary with
      | inl boundary =>
          simpa [disjointUnion] using hfirstBoundary boundary
      | inr boundary =>
          simpa [disjointUnion] using hsecondBoundary boundary

/-- Assignment weight on a disjoint union is the product of component
assignment weights. -/
theorem assignmentWeight_disjointUnion [CommMonoid R]
    (first : HalfEdge R domainCardinality FirstBoundary)
    (second : HalfEdge R domainCardinality SecondBoundary)
    (flagAssignment :
      (first.Flag ⊕ second.Flag) → Domain domainCardinality) :
    (first.disjointUnion second).assignmentWeight flagAssignment =
      first.assignmentWeight (flagAssignment ∘ Sum.inl) *
        second.assignmentWeight (flagAssignment ∘ Sum.inr) := by
  unfold assignmentWeight
  unfold vertexAssignment disjointUnion
  simp only [Function.comp_apply, Fintype.prod_sum_type]

/-- Evaluation is multiplicative under disjoint union. -/
theorem evaluate_disjointUnion [CommSemiring R]
    (first : HalfEdge R domainCardinality FirstBoundary)
    (second : HalfEdge R domainCardinality SecondBoundary)
    (boundaryAssignment :
      (FirstBoundary ⊕ SecondBoundary) → Domain domainCardinality) :
    (first.disjointUnion second).evaluate boundaryAssignment =
      first.evaluate (boundaryAssignment ∘ Sum.inl) *
        second.evaluate (boundaryAssignment ∘ Sum.inr) := by
  classical
  unfold evaluate
  let firstSummand :
      (first.Flag → Domain domainCardinality) → R :=
    fun flagAssignment =>
      if first.Compatible flagAssignment
          (boundaryAssignment ∘ Sum.inl) then
        (domainCardinality : R) ^ first.circles *
          first.assignmentWeight flagAssignment
      else 0
  let secondSummand :
      (second.Flag → Domain domainCardinality) → R :=
    fun flagAssignment =>
      if second.Compatible flagAssignment
          (boundaryAssignment ∘ Sum.inr) then
        (domainCardinality : R) ^ second.circles *
          second.assignmentWeight flagAssignment
      else 0
  let splitAssignments :
      ((first.Flag ⊕ second.Flag) → Domain domainCardinality) ≃
        (first.Flag → Domain domainCardinality) ×
          (second.Flag → Domain domainCardinality) :=
    Equiv.sumArrowEquivProdArrow first.Flag second.Flag
      (Domain domainCardinality)
  rw [Fintype.sum_mul_sum]
  refine Eq.trans (b :=
    ∑ assignments :
        (first.Flag → Domain domainCardinality) ×
          (second.Flag → Domain domainCardinality),
      firstSummand assignments.1 * secondSummand assignments.2) ?_ ?_
  · refine Fintype.sum_equiv splitAssignments _ _ ?_
    intro flagAssignment
    let firstAssignment := flagAssignment ∘ Sum.inl
    let secondAssignment := flagAssignment ∘ Sum.inr
    have hinl :
        (splitAssignments flagAssignment).1 = firstAssignment :=
      rfl
    have hinr :
        (splitAssignments flagAssignment).2 = secondAssignment :=
      rfl
    dsimp only [firstSummand, secondSummand]
    simp only [compatible_disjointUnion_iff, hinl, hinr,
      assignmentWeight_disjointUnion]
    change
      (if first.Compatible firstAssignment
            (boundaryAssignment ∘ Sum.inl) ∧
          second.Compatible secondAssignment
            (boundaryAssignment ∘ Sum.inr) then
        (domainCardinality : R) ^
            (first.circles + second.circles) *
          (first.assignmentWeight firstAssignment *
            second.assignmentWeight secondAssignment)
      else 0) = _
    by_cases hfirst :
        first.Compatible firstAssignment
          (boundaryAssignment ∘ Sum.inl)
    · by_cases hsecond :
          second.Compatible secondAssignment
            (boundaryAssignment ∘ Sum.inr)
      · simp [hfirst, hsecond, pow_add]
        ac_rfl
      · simp [hfirst, hsecond]
    · simp [hfirst]
  · simpa [firstSummand, secondSummand] using
      (Fintype.sum_prod_type
        (fun assignments :
          (first.Flag → Domain domainCardinality) ×
            (second.Flag → Domain domainCardinality) =>
          firstSummand assignments.1 * secondSummand assignments.2))

end Undec.Core.Holant.Diagram.HalfEdge
