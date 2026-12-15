module

public import Undec.Core.Holant.Diagram.Glue

/-!
# Flag assignments under pair gluing

Pair gluing removes precisely two boundary flags. An old flag assignment is
equivalent to an assignment on all surviving flags together with the two
removed values. This finite reindexing is the common first step of both the
closed-edge and open-edge contraction evaluation proofs.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- Restore the two removed boundary-flag values to an assignment on the
surviving flags. -/
def mergeGlueFlagAssignment
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (_hdistinct : first ≠ second)
    (survivingAssignment :
      SurvivingFlag diagram first second → Domain domainCardinality)
    (firstValue secondValue : Domain domainCardinality) :
    diagram.Flag → Domain domainCardinality :=
  fun flag =>
    if hfirst : flag = diagram.boundaryFlag first then firstValue
    else if hsecond : flag = diagram.boundaryFlag second then secondValue
    else survivingAssignment ⟨flag, hfirst, hsecond⟩

@[simp]
theorem mergeGlueFlagAssignment_first
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (survivingAssignment :
      SurvivingFlag diagram first second → Domain domainCardinality)
    (firstValue secondValue : Domain domainCardinality) :
    mergeGlueFlagAssignment diagram first second hdistinct
      survivingAssignment firstValue secondValue
      (diagram.boundaryFlag first) = firstValue := by
  simp [mergeGlueFlagAssignment]

@[simp]
theorem mergeGlueFlagAssignment_second
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (survivingAssignment :
      SurvivingFlag diagram first second → Domain domainCardinality)
    (firstValue secondValue : Domain domainCardinality) :
    mergeGlueFlagAssignment diagram first second hdistinct
      survivingAssignment firstValue secondValue
      (diagram.boundaryFlag second) = secondValue := by
  have hflags :
      diagram.boundaryFlag second ≠ diagram.boundaryFlag first :=
    fun h => hdistinct (diagram.boundaryFlag_injective h.symm)
  simp [mergeGlueFlagAssignment, hflags]

@[simp]
theorem mergeGlueFlagAssignment_surviving
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (survivingAssignment :
      SurvivingFlag diagram first second → Domain domainCardinality)
    (firstValue secondValue : Domain domainCardinality)
    (flag : SurvivingFlag diagram first second) :
    mergeGlueFlagAssignment diagram first second hdistinct
      survivingAssignment firstValue secondValue flag.val =
        survivingAssignment flag := by
  simp [mergeGlueFlagAssignment, flag.prop.1, flag.prop.2]

/-- Split an old assignment into its surviving part and the two removed
boundary-flag values. -/
def glueFlagAssignmentEquiv
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second) :
    (diagram.Flag → Domain domainCardinality) ≃
      (SurvivingFlag diagram first second → Domain domainCardinality) ×
        (Domain domainCardinality × Domain domainCardinality) where
  toFun assignment :=
    (fun flag => assignment flag.val,
      assignment (diagram.boundaryFlag first),
      assignment (diagram.boundaryFlag second))
  invFun parts :=
    mergeGlueFlagAssignment diagram first second hdistinct
      parts.1 parts.2.1 parts.2.2
  left_inv assignment := by
    funext flag
    by_cases hfirst : flag = diagram.boundaryFlag first
    · subst flag
      simp [mergeGlueFlagAssignment]
    · by_cases hsecond : flag = diagram.boundaryFlag second
      · subst flag
        simp [mergeGlueFlagAssignment, hfirst]
      · simp [mergeGlueFlagAssignment, hfirst, hsecond]
  right_inv parts := by
    rcases parts with ⟨survivingAssignment, firstValue, secondValue⟩
    apply Prod.ext
    · funext flag
      exact mergeGlueFlagAssignment_surviving
        diagram first second hdistinct
        survivingAssignment firstValue secondValue flag
    · apply Prod.ext
      · exact mergeGlueFlagAssignment_first
          diagram first second hdistinct
          survivingAssignment firstValue secondValue
      · exact mergeGlueFlagAssignment_second
          diagram first second hdistinct
          survivingAssignment firstValue secondValue

@[simp]
theorem glueFlagAssignmentEquiv_apply
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (assignment : diagram.Flag → Domain domainCardinality) :
    glueFlagAssignmentEquiv diagram first second hdistinct assignment =
      (fun flag => assignment flag.val,
        assignment (diagram.boundaryFlag first),
        assignment (diagram.boundaryFlag second)) :=
  rfl

@[simp]
theorem glueFlagAssignmentEquiv_symm_apply
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (parts :
      (SurvivingFlag diagram first second → Domain domainCardinality) ×
        (Domain domainCardinality × Domain domainCardinality)) :
    (glueFlagAssignmentEquiv diagram first second hdistinct).symm parts =
      mergeGlueFlagAssignment diagram first second hdistinct
        parts.1 parts.2.1 parts.2.2 :=
  rfl

end Undec.Core.Holant.Diagram.HalfEdge
