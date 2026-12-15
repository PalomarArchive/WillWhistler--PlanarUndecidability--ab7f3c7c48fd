module

public import Undec.Core.Holant.Diagram.VertexExcision
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Evaluation after excising one tensor vertex

The cut diagram has the same flags and edge pairing as the original. Its
extra boundary block records the ordered values on the removed vertex's
ports. Summing the cut tensor against the removed signature restores the
original open tensor.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

open scoped BigOperators

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- Compatibility after excision means old compatibility plus the specified
ordered values on the removed vertex's ports. -/
theorem exciseVertex_compatible_iff
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (flagAssignment : diagram.FlagAssignment)
    (outerAssignment : Boundary → Domain domainCardinality)
    (portAssignment : Assignment domainCardinality (diagram.arity removed)) :
    (diagram.exciseVertex removed).Compatible flagAssignment
      (Sum.elim outerAssignment portAssignment) ↔
      diagram.Compatible flagAssignment outerAssignment ∧
        diagram.vertexAssignment flagAssignment removed =
          portAssignment := by
  constructor
  · rintro ⟨hpair, hboundary⟩
    constructor
    · constructor
      · exact hpair
      · intro boundary
        exact hboundary (Sum.inl boundary)
    · funext port
      exact hboundary (Sum.inr port)
  · rintro ⟨⟨hpair, houter⟩, hports⟩
    constructor
    · exact hpair
    · intro boundary
      cases boundary with
      | inl old => exact houter old
      | inr port => exact congrFun hports port

/-- The vertex product splits into the removed signature and the product of
all surviving vertex signatures. -/
theorem assignmentWeight_eq_removed_mul_excise
    [CommMonoid R]
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (flagAssignment : diagram.FlagAssignment) :
    diagram.assignmentWeight flagAssignment =
      diagram.signature removed
          (diagram.vertexAssignment flagAssignment removed) *
        (diagram.exciseVertex removed).assignmentWeight
          flagAssignment := by
  classical
  let term : diagram.Vertex → R :=
    fun vertex =>
      diagram.signature vertex
        (diagram.vertexAssignment flagAssignment vertex)
  let splitTerm : Unit ⊕ SurvivingVertex diagram removed → R
    | Sum.inl _ => term removed
    | Sum.inr vertex => term vertex.val
  have hproduct :=
    Fintype.prod_equiv (diagram.removedVertexSumEquiv removed)
      term splitTerm (by
        intro vertex
        by_cases h : vertex = removed
        · subst vertex
          simp [removedVertexSumEquiv, splitTerm]
        · simp [removedVertexSumEquiv, splitTerm, h])
  have hsurvive :
      (diagram.exciseVertex removed).assignmentWeight flagAssignment =
        ∏ vertex : SurvivingVertex diagram removed, term vertex.val := by
    rfl
  rw [Fintype.prod_sum_type] at hproduct
  rw [hsurvive]
  simpa [assignmentWeight, term, splitTerm] using hproduct

/-- Summing the cut tensor against the removed vertex signature restores
the original tensor. This includes nullary vertices and an empty domain. -/
theorem evaluate_eq_sum_exciseVertex
    [CommSemiring R]
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (outerAssignment : Boundary → Domain domainCardinality) :
    diagram.evaluate outerAssignment =
      ∑ portAssignment : Assignment domainCardinality (diagram.arity removed),
        diagram.signature removed portAssignment *
          (diagram.exciseVertex removed).evaluate
            (Sum.elim outerAssignment portAssignment) := by
  classical
  let excised := diagram.exciseVertex removed
  let remainingWeight : diagram.FlagAssignment → R :=
    fun flags =>
      (domainCardinality : R) ^ diagram.circles *
        excised.assignmentWeight flags
  have hcollapse (flags : diagram.FlagAssignment) :
      (∑ ports : Assignment domainCardinality (diagram.arity removed),
        if excised.Compatible flags (Sum.elim outerAssignment ports) then
          diagram.signature removed ports * remainingWeight flags
        else 0) =
        if diagram.Compatible flags outerAssignment then
          diagram.signature removed
              (diagram.vertexAssignment flags removed) *
            remainingWeight flags
        else 0 := by
    dsimp only [excised]
    simp_rw [exciseVertex_compatible_iff]
    by_cases hcompatible : diagram.Compatible flags outerAssignment
    · simp only [hcompatible, true_and, ↓reduceIte]
      rw [Fintype.sum_eq_single
        (diagram.vertexAssignment flags removed)]
      · simp
      · intro other hother
        simp [Ne.symm hother]
    · simp [hcompatible]
  calc
    diagram.evaluate outerAssignment =
        ∑ flags : diagram.FlagAssignment,
          if diagram.Compatible flags outerAssignment then
            diagram.signature removed
                (diagram.vertexAssignment flags removed) *
              remainingWeight flags
          else 0 := by
      unfold evaluate
      apply Fintype.sum_congr
      intro flags
      by_cases hcompatible : diagram.Compatible flags outerAssignment
      · simp only [hcompatible, ↓reduceIte]
        rw [diagram.assignmentWeight_eq_removed_mul_excise removed flags]
        simp only [remainingWeight]
        ac_rfl
      · simp [hcompatible]
    _ = ∑ flags : diagram.FlagAssignment,
          ∑ ports : Assignment domainCardinality (diagram.arity removed),
            if excised.Compatible flags (Sum.elim outerAssignment ports) then
              diagram.signature removed ports * remainingWeight flags
            else 0 := by
      apply Fintype.sum_congr
      intro flags
      exact (hcollapse flags).symm
    _ = ∑ ports : Assignment domainCardinality (diagram.arity removed),
          diagram.signature removed ports *
            excised.evaluate
              (Sum.elim outerAssignment ports) := by
      rw [Finset.sum_comm]
      apply Fintype.sum_congr
      intro ports
      dsimp only [excised, evaluate]
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro flags
      by_cases hcompatible :
          excised.Compatible flags (Sum.elim outerAssignment ports)
      · dsimp only [excised] at hcompatible
        simp [hcompatible, remainingWeight, excised]
      · dsimp only [excised] at hcompatible
        simp [hcompatible]

end Undec.Core.Holant.Diagram.HalfEdge
