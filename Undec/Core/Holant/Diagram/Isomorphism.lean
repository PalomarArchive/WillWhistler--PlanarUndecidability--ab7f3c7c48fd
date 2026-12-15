module

public import Undec.Core.Holant.Diagram.HalfEdge
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Isomorphisms of semantic half-edge diagrams

An isomorphism explicitly reindexes flags, internal vertices, and boundary
labels while preserving pairing, ordered ports, signatures, and free
circles.  Its principal theorem proves that evaluation is invariant under
this reindexing.

This is the comparison layer between canonical `Fin`-indexed codes and
semantic operations whose natural carrier types are sums.  Keeping the
comparison here avoids duplicating assignment-reindexing arguments in every
effective diagram operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {FirstBoundary SecondBoundary : Type}
variable [Fintype FirstBoundary] [DecidableEq FirstBoundary]
variable [Fintype SecondBoundary] [DecidableEq SecondBoundary]

/-- An ordered, signature-preserving isomorphism of half-edge diagrams. -/
structure Isomorphism
    (first : HalfEdge R domainCardinality FirstBoundary)
    (second : HalfEdge R domainCardinality SecondBoundary) where
  /-- Bijection on flags. -/
  flagEquiv : first.Flag ≃ second.Flag
  /-- Bijection on internal vertices. -/
  vertexEquiv : first.Vertex ≃ second.Vertex
  /-- Bijection on ordered boundary labels. -/
  boundaryEquiv : FirstBoundary ≃ SecondBoundary
  /-- Attachments commute with all three bijections. -/
  attach_commutes :
    ∀ flag,
      second.attach (flagEquiv flag) =
        (first.attach flag).map vertexEquiv boundaryEquiv
  /-- Edge pairing commutes with the flag bijection. -/
  pairing_commutes :
    ∀ flag,
      second.pairing (flagEquiv flag) =
        flagEquiv (first.pairing flag)
  /-- Corresponding vertices have the same arity. -/
  arity_eq :
    ∀ vertex,
      second.arity (vertexEquiv vertex) =
        first.arity vertex
  /-- Corresponding vertices carry the same ordered signature.

  The assignment on the second vertex is transported to the first port
  index through `arity_eq`. -/
  signature_eq :
    ∀ vertex
      (assignment :
        Assignment domainCardinality (first.arity vertex)),
      second.signature (vertexEquiv vertex)
          (fun port =>
            assignment (Fin.cast (arity_eq vertex) port)) =
        first.signature vertex assignment
  /-- Ordered port flags commute with the vertex and flag bijections. -/
  portFlag_commutes :
    ∀ vertex
      (port :
        Fin (second.arity (vertexEquiv vertex))),
      second.portFlag (vertexEquiv vertex) port =
        flagEquiv
          (first.portFlag vertex
            (Fin.cast (arity_eq vertex) port))
  /-- Boundary flags commute with the boundary and flag bijections. -/
  boundaryFlag_commutes :
    ∀ boundary,
      second.boundaryFlag (boundaryEquiv boundary) =
        flagEquiv (first.boundaryFlag boundary)
  /-- The number of closed wire components is invariant. -/
  circles_eq : second.circles = first.circles

namespace Isomorphism

variable {first : HalfEdge R domainCardinality FirstBoundary}
variable {second : HalfEdge R domainCardinality SecondBoundary}

/-- Compatibility is invariant under a diagram isomorphism. -/
theorem compatible_iff
    (isomorphism : Isomorphism first second)
    (flagAssignment :
      second.Flag → Domain domainCardinality)
    (boundaryAssignment :
      SecondBoundary → Domain domainCardinality) :
    second.Compatible flagAssignment boundaryAssignment ↔
      first.Compatible
        (flagAssignment ∘ isomorphism.flagEquiv)
        (boundaryAssignment ∘ isomorphism.boundaryEquiv) := by
  constructor
  · rintro ⟨hedges, hboundary⟩
    constructor
    · intro flag
      change
        flagAssignment
            (isomorphism.flagEquiv
              (first.pairing flag)) =
          flagAssignment (isomorphism.flagEquiv flag)
      rw [← isomorphism.pairing_commutes flag]
      exact hedges (isomorphism.flagEquiv flag)
    · intro boundary
      change
        flagAssignment
            (isomorphism.flagEquiv
              (first.boundaryFlag boundary)) =
          boundaryAssignment
            (isomorphism.boundaryEquiv boundary)
      rw [← isomorphism.boundaryFlag_commutes boundary]
      exact
        hboundary
          (isomorphism.boundaryEquiv boundary)
  · rintro ⟨hedges, hboundary⟩
    constructor
    · intro flag
      have hold :=
        hedges (isomorphism.flagEquiv.symm flag)
      change
        flagAssignment
            (isomorphism.flagEquiv
              (first.pairing
                (isomorphism.flagEquiv.symm flag))) =
          flagAssignment
            (isomorphism.flagEquiv
              (isomorphism.flagEquiv.symm flag)) at hold
      rw [← isomorphism.pairing_commutes,
        isomorphism.flagEquiv.apply_symm_apply] at hold
      exact hold
    · intro boundary
      have hold :=
        hboundary
          (isomorphism.boundaryEquiv.symm boundary)
      change
        flagAssignment
            (isomorphism.flagEquiv
              (first.boundaryFlag
                (isomorphism.boundaryEquiv.symm boundary))) =
          boundaryAssignment
            (isomorphism.boundaryEquiv
              (isomorphism.boundaryEquiv.symm boundary)) at hold
      rw [← isomorphism.boundaryFlag_commutes,
        isomorphism.boundaryEquiv.apply_symm_apply] at hold
      exact hold

/-- Assignment weights are invariant under a diagram isomorphism. -/
theorem assignmentWeight_eq [CommMonoid R]
    (isomorphism : Isomorphism first second)
    (flagAssignment :
      second.Flag → Domain domainCardinality) :
    second.assignmentWeight flagAssignment =
      first.assignmentWeight
        (flagAssignment ∘ isomorphism.flagEquiv) := by
  unfold HalfEdge.assignmentWeight
  symm
  apply
    Fintype.prod_equiv isomorphism.vertexEquiv
      (fun vertex =>
        first.signature vertex
          (first.vertexAssignment
            (flagAssignment ∘ isomorphism.flagEquiv)
            vertex))
      (fun vertex =>
        second.signature vertex
          (second.vertexAssignment flagAssignment vertex))
  intro vertex
  rw [← isomorphism.signature_eq]
  congr 1
  funext port
  unfold HalfEdge.vertexAssignment
  rw [isomorphism.portFlag_commutes]
  rfl

/-- Evaluation is invariant under a diagram isomorphism, with boundary
assignments transported contravariantly. -/
theorem evaluate_eq [CommSemiring R]
    (isomorphism : Isomorphism first second)
    (boundaryAssignment :
      SecondBoundary → Domain domainCardinality) :
    second.evaluate boundaryAssignment =
      first.evaluate
        (boundaryAssignment ∘ isomorphism.boundaryEquiv) := by
  classical
  unfold HalfEdge.evaluate
  let assignmentEquiv :
      (second.Flag → Domain domainCardinality) ≃
        (first.Flag → Domain domainCardinality) :=
    Equiv.arrowCongr isomorphism.flagEquiv.symm
      (Equiv.refl (Domain domainCardinality))
  apply
    Fintype.sum_equiv assignmentEquiv
      (fun flagAssignment =>
        if second.Compatible flagAssignment
            boundaryAssignment then
          (domainCardinality : R) ^ second.circles *
            second.assignmentWeight flagAssignment
        else 0)
      (fun flagAssignment =>
        if first.Compatible flagAssignment
            (boundaryAssignment ∘
              isomorphism.boundaryEquiv) then
          (domainCardinality : R) ^ first.circles *
            first.assignmentWeight flagAssignment
        else 0)
  intro flagAssignment
  have hassignment :
      assignmentEquiv flagAssignment =
        flagAssignment ∘ isomorphism.flagEquiv :=
    rfl
  rw [hassignment]
  have hcompatible :=
    isomorphism.compatible_iff
      flagAssignment boundaryAssignment
  by_cases h :
      second.Compatible flagAssignment boundaryAssignment
  · rw [ite_eq_left h, ite_eq_left (hcompatible.mp h),
      isomorphism.circles_eq,
      isomorphism.assignmentWeight_eq]
  · rw [ite_eq_right h,
      ite_eq_right (fun hold => h (hcompatible.mpr hold))]

end Isomorphism

end Undec.Core.Holant.Diagram.HalfEdge
