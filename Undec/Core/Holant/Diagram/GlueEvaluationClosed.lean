module

public import Undec.Core.Holant.Diagram.GlueCompatibility
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Evaluation of a closed-edge pair glue

When the two boundary flags already form one edge, identifying their labels
turns that edge into a free circle. The old boundary values sum to the domain
cardinality, exactly matching the circle factor of the glued diagram.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

private theorem closed_summand_eq
    [CommSemiring R]
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (hclosed :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second)
    (survivingAssignment :
      SurvivingFlag diagram first second → Domain domainCardinality)
    (boundaryAssignment :
      SurvivingBoundary Boundary first second → Domain domainCardinality)
    (firstValue secondValue value : Domain domainCardinality) :
    (if diagram.Compatible
        (mergeGlueFlagAssignment diagram first second hdistinct
          survivingAssignment firstValue secondValue)
        (extendBoundaryAssignment first second boundaryAssignment value) then
      (domainCardinality : R) ^ diagram.circles *
        diagram.assignmentWeight
          (mergeGlueFlagAssignment diagram first second hdistinct
            survivingAssignment firstValue secondValue)
    else 0) =
      if (diagram.gluePairClosed first second hclosed).Compatible
          survivingAssignment boundaryAssignment ∧
          firstValue = value ∧ secondValue = value then
        (domainCardinality : R) ^ diagram.circles *
          (diagram.gluePairClosed first second hclosed).assignmentWeight
            survivingAssignment
      else 0 := by
  have hiff :=
    compatible_gluePairClosed_values_iff
      diagram first second hdistinct hclosed survivingAssignment
      boundaryAssignment firstValue secondValue value
  by_cases hold :
      diagram.Compatible
        (mergeGlueFlagAssignment diagram first second hdistinct
          survivingAssignment firstValue secondValue)
        (extendBoundaryAssignment first second boundaryAssignment value)
  · have hnew := hiff.mp hold
    simp only [ite_eq_left hold, ite_eq_left hnew]
    rw [← assignmentWeight_gluePairClosed
      diagram first second hdistinct hclosed
      survivingAssignment firstValue secondValue]
  · have hnew :
        ¬((diagram.gluePairClosed first second hclosed).Compatible
            survivingAssignment boundaryAssignment ∧
          firstValue = value ∧ secondValue = value) :=
      fun h => hold (hiff.mpr h)
    simp [hold, hnew]

private theorem evaluate_extended_closed
    [CommSemiring R]
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (hclosed :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second)
    (boundaryAssignment :
      SurvivingBoundary Boundary first second → Domain domainCardinality)
    (value : Domain domainCardinality) :
    diagram.evaluate
        (extendBoundaryAssignment first second boundaryAssignment value) =
      ∑ survivingAssignment :
          SurvivingFlag diagram first second → Domain domainCardinality,
        if (diagram.gluePairClosed first second hclosed).Compatible
            survivingAssignment boundaryAssignment then
          (domainCardinality : R) ^ diagram.circles *
            (diagram.gluePairClosed first second hclosed).assignmentWeight
              survivingAssignment
        else 0 := by
  classical
  let split :=
    glueFlagAssignmentEquiv diagram first second hdistinct
  calc
    diagram.evaluate
        (extendBoundaryAssignment first second boundaryAssignment value) =
      ∑ parts :
        (SurvivingFlag diagram first second → Domain domainCardinality) ×
          (Domain domainCardinality × Domain domainCardinality),
        if diagram.Compatible (split.symm parts)
            (extendBoundaryAssignment first second
              boundaryAssignment value) then
          (domainCardinality : R) ^ diagram.circles *
            diagram.assignmentWeight (split.symm parts)
        else 0 := by
      unfold evaluate
      apply Fintype.sum_equiv split
      intro assignment
      rw [split.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Fintype.sum_congr
      intro survivingAssignment
      rw [Fintype.sum_prod_type]
      change
        (∑ firstValue : Domain domainCardinality,
          ∑ secondValue : Domain domainCardinality,
            if diagram.Compatible
                (mergeGlueFlagAssignment diagram first second hdistinct
                  survivingAssignment firstValue secondValue)
                (extendBoundaryAssignment first second
                  boundaryAssignment value) then
              (domainCardinality : R) ^ diagram.circles *
                diagram.assignmentWeight
                  (mergeGlueFlagAssignment diagram first second hdistinct
                    survivingAssignment firstValue secondValue)
            else 0) = _
      simp_rw [closed_summand_eq
        diagram first second hdistinct hclosed
        survivingAssignment boundaryAssignment]
      by_cases hcompatible :
          (diagram.gluePairClosed first second hclosed).Compatible
            survivingAssignment boundaryAssignment
      · simp only [hcompatible, true_and]
        rw [Fintype.sum_eq_single value]
        · simp
        · intro other hother
          simp [hother]
      · simp [hcompatible]

/-- Pair gluing in the closed-edge branch evaluates to contraction of the
two old boundary positions. -/
theorem evaluate_gluePairClosed
    [CommSemiring R]
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (hclosed :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second)
    (boundaryAssignment :
      SurvivingBoundary Boundary first second → Domain domainCardinality) :
    (diagram.gluePairClosed first second hclosed).evaluate
        boundaryAssignment =
      contractBoundaryPair diagram.evaluate first second
        boundaryAssignment := by
  classical
  unfold contractBoundaryPair
  simp_rw [evaluate_extended_closed
    diagram first second hdistinct hclosed boundaryAssignment]
  calc
    (diagram.gluePairClosed first second hclosed).evaluate
        boundaryAssignment =
      ∑ survivingAssignment :
          SurvivingFlag diagram first second → Domain domainCardinality,
        (domainCardinality : R) *
          (if (diagram.gluePairClosed first second hclosed).Compatible
              survivingAssignment boundaryAssignment then
            (domainCardinality : R) ^ diagram.circles *
              (diagram.gluePairClosed first second hclosed).assignmentWeight
                survivingAssignment
          else 0) := by
      unfold evaluate
      apply Fintype.sum_congr
      intro survivingAssignment
      by_cases hcompatible :
          (diagram.gluePairClosed first second hclosed).Compatible
            survivingAssignment boundaryAssignment
      · simp [hcompatible, pow_succ]
        ac_rfl
      · simp [hcompatible]
    _ = (domainCardinality : R) *
        (∑ survivingAssignment :
          SurvivingFlag diagram first second → Domain domainCardinality,
          if (diagram.gluePairClosed first second hclosed).Compatible
              survivingAssignment boundaryAssignment then
            (domainCardinality : R) ^ diagram.circles *
              (diagram.gluePairClosed first second hclosed).assignmentWeight
                survivingAssignment
          else 0) := by
      rw [Finset.mul_sum]
    _ = _ := by
      simp [nsmul_eq_mul]

end Undec.Core.Holant.Diagram.HalfEdge
