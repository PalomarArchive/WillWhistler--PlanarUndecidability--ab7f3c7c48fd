module

public import Undec.Core.Holant.Diagram.CodeGlue
public import Undec.Core.Holant.Diagram.GlueEvaluation

/-!
# Denotation of dependent code-level pair gluing

The numeric pair-glue preserves all internal tensor labels. Its denotation
agrees with semantic pair gluing in each branch, so its exact value is the
boundary contraction under the canonical two-index compression.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

open Undec.Core.Holant.Diagram.HalfEdge

universe u

/-- Equal numeric shapes with heterogeneously equal signature assignments
have equal denotations; well-formedness witnesses are proof irrelevant. -/
private theorem evaluate_eq_of_shape_eq
    {R : Type u} {domainCardinality : ℕ} [CommSemiring R]
    {first second : ShapeCode} (hshape : first = second)
    (hfirst : first.WellFormed) (hsecond : second.WellFormed)
    (firstSignature :
      (vertex : Fin first.vertexCount) →
        Signature R domainCardinality (first.arity vertex))
    (secondSignature :
      (vertex : Fin second.vertexCount) →
        Signature R domainCardinality (second.arity vertex))
    (hsignature : HEq firstSignature secondSignature)
    (firstAssignment : Fin first.boundaryCount → Domain domainCardinality)
    (secondAssignment : Fin second.boundaryCount → Domain domainCardinality)
    (hassignment : HEq firstAssignment secondAssignment) :
    (first.denote hfirst firstSignature).evaluate firstAssignment =
      (second.denote hsecond secondSignature).evaluate
        secondAssignment := by
  cases hshape
  cases hsignature
  cases hassignment
  rfl

/-- Vertex signatures remain at the same vertex and arity after numeric
pair gluing. -/
def gluePairSignature
    {R : Type u} {domainCardinality : ℕ}
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (vertex : Fin (code.gluePair hwellFormed
      first second hdistinct).vertexCount) →
      Signature R domainCardinality
        ((code.gluePair hwellFormed
          first second hdistinct).arity vertex) :=
  signature

/-- The numeric pair-glue evaluates to the contraction of the old open
tensor, with surviving boundary labels compressed to their new Fin range. -/
theorem evaluate_denote_gluePair
    {R : Type u} {domainCardinality : ℕ}
    [CommSemiring R]
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (boundaryAssignment :
      Fin (code.boundaryCount - 2) → Domain domainCardinality) :
    ((code.gluePair hwellFormed first second hdistinct).denote
        (code.gluePair_wellFormed hwellFormed
          first second hdistinct)
        (gluePairSignature code hwellFormed signature
          first second hdistinct)).evaluate boundaryAssignment =
      contractBoundaryPair
        (code.denote hwellFormed signature).evaluate
        first second
        (boundaryAssignment ∘
          Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct) := by
  by_cases hclosed :
      code.pairing (code.boundaryFlag first) =
        code.boundaryFlag second
  · let diagram := code.denote hwellFormed signature
    let glued := diagram.gluePairClosed first second hclosed
    let flagEquiv :=
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
    let boundaryEquiv :=
      Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct
    calc
      ((code.gluePair hwellFormed first second hdistinct).denote
          (code.gluePair_wellFormed hwellFormed
            first second hdistinct)
          (gluePairSignature code hwellFormed signature
            first second hdistinct)).evaluate boundaryAssignment =
        ((ofHalfEdge glued flagEquiv
            (Equiv.refl (Fin code.vertexCount))
            boundaryEquiv).denote
          (ofHalfEdge_wellFormed glued flagEquiv
            (Equiv.refl (Fin code.vertexCount))
            boundaryEquiv)
          (ofHalfEdgeSignature glued flagEquiv
            (Equiv.refl (Fin code.vertexCount))
            boundaryEquiv)).evaluate boundaryAssignment := by
        have hsignature :
            HEq
              (gluePairSignature code hwellFormed signature
                first second hdistinct)
              (ofHalfEdgeSignature glued flagEquiv
                (Equiv.refl (Fin code.vertexCount))
                boundaryEquiv) := by
          rfl
        exact evaluate_eq_of_shape_eq
          (code.gluePair_eq_ofHalfEdge_closed
            hwellFormed signature first second hdistinct hclosed)
          _ _ _ _ hsignature _ _ HEq.rfl
      _ = glued.evaluate
          (boundaryAssignment ∘ boundaryEquiv) :=
        evaluate_denote_ofHalfEdge glued flagEquiv
          (Equiv.refl (Fin code.vertexCount))
          boundaryEquiv boundaryAssignment
      _ = _ :=
        HalfEdge.evaluate_gluePairClosed
          diagram first second hdistinct hclosed
          (boundaryAssignment ∘ boundaryEquiv)
  · let diagram := code.denote hwellFormed signature
    let glued := diagram.gluePairOpen first second hdistinct hclosed
    let flagEquiv :=
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
    let boundaryEquiv :=
      Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct
    calc
      ((code.gluePair hwellFormed first second hdistinct).denote
          (code.gluePair_wellFormed hwellFormed
            first second hdistinct)
          (gluePairSignature code hwellFormed signature
            first second hdistinct)).evaluate boundaryAssignment =
        ((ofHalfEdge glued flagEquiv
            (Equiv.refl (Fin code.vertexCount))
            boundaryEquiv).denote
          (ofHalfEdge_wellFormed glued flagEquiv
            (Equiv.refl (Fin code.vertexCount))
            boundaryEquiv)
          (ofHalfEdgeSignature glued flagEquiv
            (Equiv.refl (Fin code.vertexCount))
            boundaryEquiv)).evaluate boundaryAssignment := by
        have hsignature :
            HEq
              (gluePairSignature code hwellFormed signature
                first second hdistinct)
              (ofHalfEdgeSignature glued flagEquiv
                (Equiv.refl (Fin code.vertexCount))
                boundaryEquiv) := by
          rfl
        exact evaluate_eq_of_shape_eq
          (code.gluePair_eq_ofHalfEdge_open
            hwellFormed signature first second hdistinct hclosed)
          _ _ _ _ hsignature _ _ HEq.rfl
      _ = glued.evaluate
          (boundaryAssignment ∘ boundaryEquiv) :=
        evaluate_denote_ofHalfEdge glued flagEquiv
          (Equiv.refl (Fin code.vertexCount))
          boundaryEquiv boundaryAssignment
      _ = _ :=
        HalfEdge.evaluate_gluePairOpen
          diagram first second hdistinct hclosed
          (boundaryAssignment ∘ boundaryEquiv)

end Undec.Core.Holant.Diagram.ShapeCode
