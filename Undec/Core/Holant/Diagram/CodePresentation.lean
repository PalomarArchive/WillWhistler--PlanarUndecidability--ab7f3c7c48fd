module

public import Undec.Core.Holant.Diagram.Code
public import Undec.Core.Holant.Diagram.Isomorphism

/-!
# Explicit finite presentations of semantic half-edge diagrams

A semantic `HalfEdge` may use arbitrary finite types for flags, vertices,
and boundary labels.  This module turns explicit equivalences of those types
with canonical `Fin` ranges into a `ShapeCode`, and proves all seven shape
invariants from the semantic diagram.

The construction is a reusable audit bridge: code operations may first be
defined semantically, then choose transparent canonical survivor
equivalences, without reproving the generic pairing, port, and boundary
invariants for every operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- A signature-irrelevant semantic realisation of a dependent shape.
Natural-valued zero signatures are used only so structural diagram
operations can be reused when defining canonical code operations. -/
@[reducible]
def structuralDiagram
    (code : ShapeCode) (hwellFormed : code.WellFormed) :
    HalfEdge ℕ 0 (Fin code.boundaryCount) :=
  code.denote hwellFormed (fun _ _ => 0)

/-- Present a finite semantic half-edge diagram by explicit canonical
equivalences for flags, vertices, and boundary labels. -/
@[reducible]
def ofHalfEdge
    (diagram : HalfEdge R domainCardinality Boundary)
    {flagCount vertexCount boundaryCount : ℕ}
    (flagEquiv : diagram.Flag ≃ Fin flagCount)
    (vertexEquiv : diagram.Vertex ≃ Fin vertexCount)
    (boundaryEquiv : Boundary ≃ Fin boundaryCount) :
    ShapeCode where
  flagCount := flagCount
  vertexCount := vertexCount
  boundaryCount := boundaryCount
  attach := fun flag =>
    (diagram.attach (flagEquiv.symm flag)).map
      vertexEquiv boundaryEquiv
  pairing := fun flag =>
    flagEquiv (diagram.pairing (flagEquiv.symm flag))
  arity := fun vertex =>
    diagram.arity (vertexEquiv.symm vertex)
  portFlag := fun vertex port =>
    flagEquiv
      (diagram.portFlag (vertexEquiv.symm vertex) port)
  boundaryFlag := fun boundary =>
    flagEquiv
      (diagram.boundaryFlag (boundaryEquiv.symm boundary))
  circles := diagram.circles

/-- An explicit finite presentation of a semantic half-edge diagram always
satisfies the complete dependent shape invariant. -/
theorem ofHalfEdge_wellFormed
    (diagram : HalfEdge R domainCardinality Boundary)
    {flagCount vertexCount boundaryCount : ℕ}
    (flagEquiv : diagram.Flag ≃ Fin flagCount)
    (vertexEquiv : diagram.Vertex ≃ Fin vertexCount)
    (boundaryEquiv : Boundary ≃ Fin boundaryCount) :
    (ofHalfEdge diagram flagEquiv
      vertexEquiv boundaryEquiv).WellFormed := by
  constructor
  · intro flag
    simp only [ofHalfEdge]
    rw [flagEquiv.symm_apply_apply,
      diagram.pairing_involutive,
      flagEquiv.apply_symm_apply]
  · intro flag hfixed
    apply diagram.pairing_fixedPointFree
      (flagEquiv.symm flag)
    apply flagEquiv.injective
    simpa [ofHalfEdge] using hfixed
  · intro vertex port
    simp [ofHalfEdge, diagram.attach_portFlag]
  · intro vertex firstPort secondPort heq
    apply diagram.portFlag_injective
      (vertexEquiv.symm vertex)
    apply flagEquiv.injective
    exact heq
  · intro vertex flag hattach
    change
      (diagram.attach (flagEquiv.symm flag)).map
          vertexEquiv boundaryEquiv =
        Sum.inl vertex at hattach
    cases hold :
        diagram.attach (flagEquiv.symm flag) with
    | inl oldVertex =>
        rw [hold] at hattach
        simp only [Sum.map_inl, Sum.inl.injEq] at hattach
        have holdVertex :
            oldVertex = vertexEquiv.symm vertex := by
          apply vertexEquiv.injective
          simpa using hattach
        subst oldVertex
        obtain ⟨port, hport⟩ :=
          diagram.portFlag_complete
            (vertexEquiv.symm vertex)
            (flagEquiv.symm flag) hold
        refine ⟨port, ?_⟩
        change
          flagEquiv
              (diagram.portFlag
                (vertexEquiv.symm vertex) port) =
            flag
        rw [hport, flagEquiv.apply_symm_apply]
    | inr oldBoundary =>
        rw [hold] at hattach
        exact (Sum.inr_ne_inl hattach).elim
  · intro boundary
    simp [ofHalfEdge, diagram.attach_boundaryFlag]
  · intro boundary flag hattach
    change
      (diagram.attach (flagEquiv.symm flag)).map
          vertexEquiv boundaryEquiv =
        Sum.inr boundary at hattach
    cases hold :
        diagram.attach (flagEquiv.symm flag) with
    | inl oldVertex =>
        rw [hold] at hattach
        exact (Sum.inl_ne_inr hattach).elim
    | inr oldBoundary =>
        rw [hold] at hattach
        simp only [Sum.map_inr, Sum.inr.injEq] at hattach
        have holdBoundary :
            oldBoundary = boundaryEquiv.symm boundary := by
          apply boundaryEquiv.injective
          simpa using hattach
        subst oldBoundary
        have hflag :=
          diagram.boundaryFlag_complete
            (boundaryEquiv.symm boundary)
            (flagEquiv.symm flag) hold
        change
          flag =
            flagEquiv
              (diagram.boundaryFlag
                (boundaryEquiv.symm boundary))
        rw [← hflag, flagEquiv.apply_symm_apply]

/-- Transport the signatures of a semantic diagram to its canonical finite
presentation. -/
def ofHalfEdgeSignature
    (diagram : HalfEdge R domainCardinality Boundary)
    {flagCount vertexCount boundaryCount : ℕ}
    (flagEquiv : diagram.Flag ≃ Fin flagCount)
    (vertexEquiv : diagram.Vertex ≃ Fin vertexCount)
    (boundaryEquiv : Boundary ≃ Fin boundaryCount) :
    (vertex :
      Fin (ofHalfEdge diagram flagEquiv
        vertexEquiv boundaryEquiv).vertexCount) →
      Signature R domainCardinality
        ((ofHalfEdge diagram flagEquiv
          vertexEquiv boundaryEquiv).arity vertex) :=
  fun vertex => diagram.signature (vertexEquiv.symm vertex)

private theorem signature_transport
    (diagram : HalfEdge R domainCardinality Boundary)
    {first second : diagram.Vertex}
    (hvertex : first = second)
    (assignment :
      Assignment domainCardinality (diagram.arity second)) :
    diagram.signature first
        (fun port =>
          assignment
            (Fin.cast
              (congrArg diagram.arity hvertex) port)) =
      diagram.signature second assignment := by
  cases hvertex
  rfl

private theorem portFlag_transport
    (diagram : HalfEdge R domainCardinality Boundary)
    {first second : diagram.Vertex}
    (hvertex : first = second)
    (port : Fin (diagram.arity first)) :
    diagram.portFlag first port =
      diagram.portFlag second
        (Fin.cast (congrArg diagram.arity hvertex) port) := by
  cases hvertex
  rfl

/-- A semantic finite diagram and the denotation of any explicit finite
presentation of it are canonically isomorphic. -/
def ofHalfEdgeIsomorphism
    (diagram : HalfEdge R domainCardinality Boundary)
    {flagCount vertexCount boundaryCount : ℕ}
    (flagEquiv : diagram.Flag ≃ Fin flagCount)
    (vertexEquiv : diagram.Vertex ≃ Fin vertexCount)
    (boundaryEquiv : Boundary ≃ Fin boundaryCount) :
    HalfEdge.Isomorphism diagram
      ((ofHalfEdge diagram flagEquiv
          vertexEquiv boundaryEquiv).denote
        (ofHalfEdge_wellFormed diagram flagEquiv
          vertexEquiv boundaryEquiv)
        (ofHalfEdgeSignature diagram flagEquiv
          vertexEquiv boundaryEquiv)) where
  flagEquiv := flagEquiv
  vertexEquiv := vertexEquiv
  boundaryEquiv := boundaryEquiv
  attach_commutes := by
    intro flag
    simp [ofHalfEdge]
  pairing_commutes := by
    intro flag
    simp [ofHalfEdge]
  arity_eq := by
    intro vertex
    exact congrArg diagram.arity
      (vertexEquiv.symm_apply_apply vertex)
  signature_eq := by
    intro vertex assignment
    exact signature_transport diagram
      (vertexEquiv.symm_apply_apply vertex) assignment
  portFlag_commutes := by
    intro vertex port
    exact congrArg flagEquiv
      (portFlag_transport diagram
        (vertexEquiv.symm_apply_apply vertex) port)
  boundaryFlag_commutes := by
    intro boundary
    simp [ofHalfEdge]
  circles_eq := rfl

/-- Evaluation of a canonical finite presentation is evaluation of the
original semantic diagram with the boundary assignment transported through
the supplied boundary equivalence. -/
theorem evaluate_denote_ofHalfEdge
    [CommSemiring R]
    (diagram : HalfEdge R domainCardinality Boundary)
    {flagCount vertexCount boundaryCount : ℕ}
    (flagEquiv : diagram.Flag ≃ Fin flagCount)
    (vertexEquiv : diagram.Vertex ≃ Fin vertexCount)
    (boundaryEquiv : Boundary ≃ Fin boundaryCount)
    (boundaryAssignment :
      Fin boundaryCount → Domain domainCardinality) :
    ((ofHalfEdge diagram flagEquiv
          vertexEquiv boundaryEquiv).denote
        (ofHalfEdge_wellFormed diagram flagEquiv
          vertexEquiv boundaryEquiv)
        (ofHalfEdgeSignature diagram flagEquiv
          vertexEquiv boundaryEquiv)).evaluate
      boundaryAssignment =
        diagram.evaluate
          (boundaryAssignment ∘ boundaryEquiv) := by
  exact
    (ofHalfEdgeIsomorphism diagram flagEquiv
      vertexEquiv boundaryEquiv).evaluate_eq boundaryAssignment

end Undec.Core.Holant.Diagram.ShapeCode
