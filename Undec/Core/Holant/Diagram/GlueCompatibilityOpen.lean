module

public import Undec.Core.Holant.Diagram.GlueCompatibility

/-!
# Compatibility under distinct-edge pair gluing

When the two removed boundary flags lie on different edges, their partners
survive and are rewired to each other. The value on this new edge is the
unique boundary value that can appear in the contraction sum.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- The surviving partner of the first removed boundary flag. -/
def firstGluePartner
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
        diagram.boundaryFlag second) :
    SurvivingFlag diagram first second :=
  ⟨diagram.pairing (diagram.boundaryFlag first),
    diagram.pairing_fixedPointFree _, hopen⟩

/-- The surviving partner of the second removed boundary flag. -/
def secondGluePartner
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
        diagram.boundaryFlag second) :
    SurvivingFlag diagram first second :=
  ⟨diagram.pairing (diagram.boundaryFlag second),
    fun h => hopen (diagram.pairing_boundaryFlag_comm h),
    diagram.pairing_fixedPointFree _⟩

/-- Rewiring pairs the two old partners. -/
theorem rewire_firstGluePartner
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (_hdistinct : first ≠ second)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
        diagram.boundaryFlag second) :
    rewire hopen (firstGluePartner diagram first second hopen) =
      secondGluePartner diagram first second hopen := by
  apply Subtype.ext
  simp [rewire, firstGluePartner, secondGluePartner,
    diagram.pairing_involutive (diagram.boundaryFlag first)]

/-- Compatibility before gluing at a fixed common boundary value is
equivalent to glued compatibility and the new edge carrying that value. -/
theorem compatible_gluePairOpen_iff
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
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
      (diagram.gluePairOpen first second hdistinct hopen).Compatible
          survivingAssignment survivingBoundaryAssignment ∧
        survivingAssignment (firstGluePartner diagram first second hopen) =
          value := by
  constructor
  · rintro ⟨holdEdges, holdBoundary⟩
    have hfirstPartner :
        survivingAssignment (firstGluePartner diagram first second hopen) =
          value := by
      have h := holdEdges (diagram.boundaryFlag first)
      rw [mergeGlueFlagAssignment_first] at h
      change
        mergeGlueFlagAssignment diagram first second hdistinct
            survivingAssignment value value
            (firstGluePartner diagram first second hopen).val = value at h
      rw [mergeGlueFlagAssignment_surviving] at h
      exact h
    have hsecondPartner :
        survivingAssignment (secondGluePartner diagram first second hopen) =
          value := by
      have h := holdEdges (diagram.boundaryFlag second)
      rw [mergeGlueFlagAssignment_second] at h
      change
        mergeGlueFlagAssignment diagram first second hdistinct
            survivingAssignment value value
            (secondGluePartner diagram first second hopen).val = value at h
      rw [mergeGlueFlagAssignment_surviving] at h
      exact h
    refine ⟨⟨?_, ?_⟩, hfirstPartner⟩
    · intro flag
      change
        survivingAssignment (rewire hopen flag) =
          survivingAssignment flag
      by_cases hfirst :
          diagram.pairing flag.val = diagram.boundaryFlag first
      · have hflag : flag = firstGluePartner diagram first second hopen := by
          apply Subtype.ext
          calc
            flag.val = diagram.pairing (diagram.pairing flag.val) :=
              (diagram.pairing_involutive flag.val).symm
            _ = diagram.pairing (diagram.boundaryFlag first) :=
              congrArg diagram.pairing hfirst
        subst flag
        rw [rewire_firstGluePartner diagram first second hdistinct hopen,
          hfirstPartner, hsecondPartner]
      · by_cases hsecond :
            diagram.pairing flag.val = diagram.boundaryFlag second
        · have hflag : flag = secondGluePartner diagram first second hopen := by
            apply Subtype.ext
            calc
              flag.val = diagram.pairing (diagram.pairing flag.val) :=
                (diagram.pairing_involutive flag.val).symm
              _ = diagram.pairing (diagram.boundaryFlag second) :=
                congrArg diagram.pairing hsecond
          subst flag
          have hrewire :
              rewire hopen (secondGluePartner diagram first second hopen) =
                firstGluePartner diagram first second hopen := by
            have hinvolutive :=
              rewire_involutive (diagram := diagram)
                hdistinct hopen
                (firstGluePartner diagram first second hopen)
            rw [rewire_firstGluePartner
              diagram first second hdistinct hopen] at hinvolutive
            exact hinvolutive
          rw [hrewire, hfirstPartner, hsecondPartner]
        · have h := holdEdges flag.val
          simpa [rewire, hfirst, hsecond,
            mergeGlueFlagAssignment, flag.prop.1, flag.prop.2] using h
    · intro boundary
      have h := holdBoundary boundary.val
      change
        mergeGlueFlagAssignment diagram first second hdistinct
            survivingAssignment value value
            (diagram.glueBoundaryFlag first second boundary).val =
          extendBoundaryAssignment first second
            survivingBoundaryAssignment value boundary.val at h
      rw [mergeGlueFlagAssignment_surviving,
        extendBoundaryAssignment_surviving] at h
      exact h
  · rintro ⟨⟨hnewEdges, hnewBoundary⟩, hfirstPartner⟩
    have hsecondPartner :
        survivingAssignment (secondGluePartner diagram first second hopen) =
          value := by
      have h := hnewEdges (firstGluePartner diagram first second hopen)
      change survivingAssignment
          (rewire hopen (firstGluePartner diagram first second hopen)) =
        survivingAssignment
          (firstGluePartner diagram first second hopen) at h
      rw [rewire_firstGluePartner
        diagram first second hdistinct hopen] at h
      exact h.trans hfirstPartner
    constructor
    · intro flag
      by_cases hfirstFlag : flag = diagram.boundaryFlag first
      · subst flag
        change
          mergeGlueFlagAssignment diagram first second hdistinct
              survivingAssignment value value
              (firstGluePartner diagram first second hopen).val =
            mergeGlueFlagAssignment diagram first second hdistinct
              survivingAssignment value value
              (diagram.boundaryFlag first)
        rw [mergeGlueFlagAssignment_surviving,
          mergeGlueFlagAssignment_first]
        exact hfirstPartner
      · by_cases hsecondFlag : flag = diagram.boundaryFlag second
        · subst flag
          change
            mergeGlueFlagAssignment diagram first second hdistinct
                survivingAssignment value value
                (secondGluePartner diagram first second hopen).val =
              mergeGlueFlagAssignment diagram first second hdistinct
                survivingAssignment value value
                (diagram.boundaryFlag second)
          rw [mergeGlueFlagAssignment_surviving,
            mergeGlueFlagAssignment_second]
          exact hsecondPartner
        · let survivor : SurvivingFlag diagram first second :=
            ⟨flag, hfirstFlag, hsecondFlag⟩
          by_cases hfirst :
              diagram.pairing flag = diagram.boundaryFlag first
          · have hflag : survivor = firstGluePartner diagram first second hopen := by
              apply Subtype.ext
              calc
                flag = diagram.pairing (diagram.pairing flag) :=
                  (diagram.pairing_involutive flag).symm
                _ = diagram.pairing (diagram.boundaryFlag first) :=
                  congrArg diagram.pairing hfirst
            subst survivor
            have hflagValue := congrArg Subtype.val hflag
            change flag =
              (firstGluePartner diagram first second hopen).val at hflagValue
            rw [hflagValue]
            change
              mergeGlueFlagAssignment diagram first second hdistinct
                  survivingAssignment value value
                  (diagram.pairing
                    (diagram.pairing (diagram.boundaryFlag first))) =
                mergeGlueFlagAssignment diagram first second hdistinct
                  survivingAssignment value value
                  (firstGluePartner diagram first second hopen).val
            rw [diagram.pairing_involutive,
              mergeGlueFlagAssignment_first,
              mergeGlueFlagAssignment_surviving]
            exact hfirstPartner.symm
          · by_cases hsecond :
                diagram.pairing flag = diagram.boundaryFlag second
            · have hflag : survivor = secondGluePartner diagram first second hopen := by
                apply Subtype.ext
                calc
                  flag = diagram.pairing (diagram.pairing flag) :=
                    (diagram.pairing_involutive flag).symm
                  _ = diagram.pairing (diagram.boundaryFlag second) :=
                    congrArg diagram.pairing hsecond
              subst survivor
              have hflagValue := congrArg Subtype.val hflag
              change flag =
                (secondGluePartner diagram first second hopen).val at hflagValue
              rw [hflagValue]
              change
                mergeGlueFlagAssignment diagram first second hdistinct
                    survivingAssignment value value
                    (diagram.pairing
                      (diagram.pairing (diagram.boundaryFlag second))) =
                  mergeGlueFlagAssignment diagram first second hdistinct
                    survivingAssignment value value
                    (secondGluePartner diagram first second hopen).val
              rw [diagram.pairing_involutive,
                mergeGlueFlagAssignment_second,
                mergeGlueFlagAssignment_surviving]
              exact hsecondPartner.symm
            · have h := hnewEdges survivor
              dsimp only [survivor] at h
              simpa [rewire, hfirst, hsecond,
                mergeGlueFlagAssignment, hfirstFlag, hsecondFlag] using h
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
          have h := hnewBoundary survivingBoundary
          change
            mergeGlueFlagAssignment diagram first second hdistinct
                survivingAssignment value value
                (diagram.glueBoundaryFlag first second
                  survivingBoundary).val =
              extendBoundaryAssignment first second
                survivingBoundaryAssignment value survivingBoundary.val
          rw [mergeGlueFlagAssignment_surviving,
            extendBoundaryAssignment_surviving]
          exact h

/-- Arbitrary removed values are compatible precisely when they both equal
the contracted value and the glued edge carries that value. -/
theorem compatible_gluePairOpen_values_iff
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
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
      (diagram.gluePairOpen first second hdistinct hopen).Compatible
          survivingAssignment survivingBoundaryAssignment ∧
        survivingAssignment (firstGluePartner diagram first second hopen) =
          value ∧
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
    obtain ⟨hglued, hpartner⟩ :=
      (compatible_gluePairOpen_iff
        diagram first second hdistinct hopen
        survivingAssignment survivingBoundaryAssignment value).mp
          hcompatible
    exact ⟨hglued, hpartner, rfl, rfl⟩
  · rintro ⟨hglued, hpartner, hfirst, hsecond⟩
    subst firstValue
    subst secondValue
    exact
      (compatible_gluePairOpen_iff
        diagram first second hdistinct hopen
        survivingAssignment survivingBoundaryAssignment value).mpr
          ⟨hglued, hpartner⟩

/-- Distinct-edge gluing also leaves every vertex tensor input unchanged. -/
theorem assignmentWeight_gluePairOpen [CommMonoid R]
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
        diagram.boundaryFlag second)
    (survivingAssignment :
      SurvivingFlag diagram first second → Domain domainCardinality)
    (firstValue secondValue : Domain domainCardinality) :
    (diagram.gluePairOpen first second hdistinct hopen).assignmentWeight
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
      ((diagram.gluePairOpen first second hdistinct hopen).portFlag
        vertex port)).symm

end Undec.Core.Holant.Diagram.HalfEdge
