module

public import Undec.Core.Holant.Diagram.GlueAssignment

/-!
# Compatibility under pair gluing

This module first handles the branch where the two removed boundary flags
were already paired. Their edge becomes a free circle. The old boundary
conditions force both removed values to equal the contracted value, while
every surviving edge and boundary condition is exactly the one in the glued
diagram.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

private theorem paired_survivor_closed
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary)
    (hclosed :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second)
    (flag : SurvivingFlag diagram first second) :
    diagram.pairing flag.val ≠ diagram.boundaryFlag first ∧
      diagram.pairing flag.val ≠ diagram.boundaryFlag second := by
  constructor
  · intro hpair
    apply flag.prop.2
    calc
      flag.val = diagram.pairing (diagram.pairing flag.val) :=
        (diagram.pairing_involutive flag.val).symm
      _ = diagram.pairing (diagram.boundaryFlag first) :=
        congrArg diagram.pairing hpair
      _ = diagram.boundaryFlag second := hclosed
  · intro hpair
    apply flag.prop.1
    calc
      flag.val = diagram.pairing (diagram.pairing flag.val) :=
        (diagram.pairing_involutive flag.val).symm
      _ = diagram.pairing (diagram.boundaryFlag second) :=
        congrArg diagram.pairing hpair
      _ = diagram.boundaryFlag first :=
        diagram.pairing_boundaryFlag_comm hclosed

/-- In the closed-edge branch, after assigning the same contracted value to
both deleted flags, compatibility is exactly compatibility of the surviving
assignment. -/
theorem compatible_gluePairClosed_iff
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (hclosed :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second)
    (survivingAssignment :
      SurvivingFlag diagram first second → Domain domainCardinality)
    (survivingBoundaryAssignment :
      SurvivingBoundary Boundary first second → Domain domainCardinality)
    (value : Domain domainCardinality) :
    diagram.Compatible
        (mergeGlueFlagAssignment diagram first second hdistinct
          survivingAssignment value value)
        (extendBoundaryAssignment first second
          survivingBoundaryAssignment value) ↔
      (diagram.gluePairClosed first second hclosed).Compatible
        survivingAssignment survivingBoundaryAssignment := by
  constructor
  · rintro ⟨hedges, hboundary⟩
    constructor
    · intro flag
      have h := hedges flag.val
      have hpair :=
        paired_survivor_closed diagram first second hclosed flag
      change
        survivingAssignment
            ((diagram.gluePairClosed first second hclosed).pairing
              flag) = survivingAssignment flag
      simpa [gluePairClosed, mergeGlueFlagAssignment,
        flag.prop.1, flag.prop.2, hpair.1, hpair.2] using h
    · intro boundary
      have h := hboundary boundary.val
      change
        mergeGlueFlagAssignment diagram first second hdistinct
            survivingAssignment value value
            (diagram.glueBoundaryFlag first second boundary).val =
          extendBoundaryAssignment first second
            survivingBoundaryAssignment value boundary.val at h
      rw [mergeGlueFlagAssignment_surviving,
        extendBoundaryAssignment_surviving] at h
      change
        survivingAssignment
            ((diagram.gluePairClosed first second hclosed).boundaryFlag
              boundary) = survivingBoundaryAssignment boundary
      exact h
  · rintro ⟨hedges, hboundary⟩
    constructor
    · intro flag
      by_cases hfirst : flag = diagram.boundaryFlag first
      · subst flag
        rw [hclosed]
        simp
      · by_cases hsecond : flag = diagram.boundaryFlag second
        · subst flag
          rw [diagram.pairing_boundaryFlag_comm hclosed]
          simp
        · let survivingFlag : SurvivingFlag diagram first second :=
            ⟨flag, hfirst, hsecond⟩
          have h := hedges survivingFlag
          have hpair :=
            paired_survivor_closed diagram first second hclosed
              survivingFlag
          have hpairFirst :
              diagram.pairing flag ≠ diagram.boundaryFlag first :=
            hpair.1
          have hpairSecond :
              diagram.pairing flag ≠ diagram.boundaryFlag second :=
            hpair.2
          simpa [gluePairClosed, mergeGlueFlagAssignment,
            hfirst, hsecond, hpairFirst, hpairSecond] using h
    · intro boundary
      by_cases hfirst : boundary = first
      · subst boundary
        simp
      · by_cases hsecond : boundary = second
        · subst boundary
          simp
        · let survivingBoundary :
            SurvivingBoundary Boundary first second :=
            ⟨boundary, hfirst, hsecond⟩
          have h := hboundary survivingBoundary
          change
            mergeGlueFlagAssignment diagram first second hdistinct
                survivingAssignment value value
                (diagram.glueBoundaryFlag first second
                  survivingBoundary).val =
              extendBoundaryAssignment first second
                survivingBoundaryAssignment value
                survivingBoundary.val
          rw [mergeGlueFlagAssignment_surviving,
            extendBoundaryAssignment_surviving]
          exact h

/-- For arbitrary values at the deleted flags, old compatibility holds
exactly when both values are the contracted value and the surviving
assignment is compatible with the glued diagram. -/
theorem compatible_gluePairClosed_values_iff
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (hclosed :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second)
    (survivingAssignment :
      SurvivingFlag diagram first second → Domain domainCardinality)
    (survivingBoundaryAssignment :
      SurvivingBoundary Boundary first second → Domain domainCardinality)
    (firstValue secondValue value : Domain domainCardinality) :
    diagram.Compatible
        (mergeGlueFlagAssignment diagram first second hdistinct
          survivingAssignment firstValue secondValue)
        (extendBoundaryAssignment first second
          survivingBoundaryAssignment value) ↔
      (diagram.gluePairClosed first second hclosed).Compatible
          survivingAssignment survivingBoundaryAssignment ∧
        firstValue = value ∧ secondValue = value := by
  constructor
  · intro hcompatible
    have hfirst : firstValue = value := by
      have h := hcompatible.2 first
      simpa using h
    have hsecond : secondValue = value := by
      have h := hcompatible.2 second
      simpa using h
    subst firstValue
    subst secondValue
    exact
      ⟨(compatible_gluePairClosed_iff
        diagram first second hdistinct hclosed
        survivingAssignment survivingBoundaryAssignment value).mp
          hcompatible, rfl, rfl⟩
  · rintro ⟨hcompatible, hfirst, hsecond⟩
    subst firstValue
    subst secondValue
    exact
      (compatible_gluePairClosed_iff
        diagram first second hdistinct hclosed
        survivingAssignment survivingBoundaryAssignment value).mpr
          hcompatible

/-- Removing a boundary edge does not change any vertex tensor input or
vertex weight. The removed values occur only at boundary flags. -/
theorem assignmentWeight_gluePairClosed [CommMonoid R]
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (hclosed :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second)
    (survivingAssignment :
      SurvivingFlag diagram first second → Domain domainCardinality)
    (firstValue secondValue : Domain domainCardinality) :
    (diagram.gluePairClosed first second hclosed).assignmentWeight
        survivingAssignment =
      diagram.assignmentWeight
        (mergeGlueFlagAssignment diagram first second hdistinct
          survivingAssignment firstValue secondValue) := by
  unfold HalfEdge.assignmentWeight
  apply Finset.prod_congr rfl
  intro vertex _
  congr 1
  funext port
  exact
    (mergeGlueFlagAssignment_surviving
      diagram first second hdistinct
      survivingAssignment firstValue secondValue
      ((diagram.gluePairClosed first second hclosed).portFlag
        vertex port)).symm

end Undec.Core.Holant.Diagram.HalfEdge
