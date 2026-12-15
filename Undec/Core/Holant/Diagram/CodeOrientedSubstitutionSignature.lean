module

public import Undec.Core.Holant.Diagram.CodeOrientedSubstitution
public import Undec.Core.Holant.Diagram.CodeDisjoint
public import Undec.Core.Holant.Diagram.CodeGlueFoldSignature

/-!
# Internal signatures of oriented vertex substitution

The selected host vertex is deleted. Its surviving vertices keep their
ordered tensors, and every gadget vertex keeps its tensor. Reversing the
gadget boundary affects only the attachment of external flags; the vertex
signatures themselves are unchanged. The interface fold then removes only
boundary flags. This module transports actual signatures through those
structural operations.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

universe u

/-- Keep the signatures of all surviving host vertices after excision. -/
def exciseVertexSignature
    {R : Type u} {domainCardinality : ℕ}
    (host : ShapeCode) (hhost : host.WellFormed)
    (signature :
      (vertex : Fin host.vertexCount) →
        Signature R domainCardinality (host.arity vertex))
    (removed : Fin host.vertexCount) :
    (vertex : Fin (host.exciseVertex hhost removed).vertexCount) →
      Signature R domainCardinality
        ((host.exciseVertex hhost removed).arity vertex) :=
  fun vertex =>
    signature ((host.survivingVertexEquiv removed).symm vertex).val

/-- The typed signature after excision agrees with the explicit
arity-indexed cast used by dependent labelled codes. -/
theorem exciseVertexSignature_eq_cast
    {R : Type u} {domainCardinality : ℕ}
    (host : ShapeCode) (hhost : host.WellFormed)
    (signature : (vertex : Fin host.vertexCount) →
      Signature R domainCardinality (host.arity vertex))
    (removed : Fin host.vertexCount)
    (vertex : Fin (host.exciseVertex hhost removed).vertexCount) :
    exciseVertexSignature host hhost signature removed vertex =
      cast (congrArg (Signature R domainCardinality)
        (host.exciseVertex_arity hhost removed vertex).symm)
        (signature ((host.survivingVertexEquiv removed).symm vertex).val) := by
  rfl

/-- Assign signatures to the prepared shape with the flat boundary order
`host boundary, exposed host ports, reversed gadget boundary`. -/
noncomputable def prepareReversedSubstitutionSignature
    {R : Type u} {domainCardinality : ℕ}
    (host : ShapeCode) (hhost : host.WellFormed)
    (hostSignature :
      (vertex : Fin host.vertexCount) →
        Signature R domainCardinality (host.arity vertex))
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (gadgetSignature :
      (vertex : Fin gadget.vertexCount) →
        Signature R domainCardinality (gadget.arity vertex))
    (hinterface : gadget.boundaryCount = host.arity removed) :
    (vertex : Fin
      (prepareSubstitution host hhost removed
        gadget.reverseBoundary
        (gadget.reverseBoundary_wellFormed hgadget)
        hinterface).code.vertexCount) →
      Signature R domainCardinality
        ((prepareSubstitution host hhost removed
          gadget.reverseBoundary
          (gadget.reverseBoundary_wellFormed hgadget)
          hinterface).code.arity vertex) :=
  disjointUnionSignature
    (host.exciseVertex hhost removed)
    gadget.reverseBoundary
    (exciseVertexSignature host hhost hostSignature removed)
    gadgetSignature

/-- The exact signature assignment on the shape produced by
reversed-boundary vertex substitution. -/
noncomputable def substituteReversedBoundarySignature
    {R : Type u} {domainCardinality : ℕ}
    (host : ShapeCode) (hhost : host.WellFormed)
    (hostSignature :
      (vertex : Fin host.vertexCount) →
        Signature R domainCardinality (host.arity vertex))
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (gadgetSignature :
      (vertex : Fin gadget.vertexCount) →
        Signature R domainCardinality (gadget.arity vertex))
    (hinterface : gadget.boundaryCount = host.arity removed) :
    (vertex : Fin
      (host.substituteReversedBoundary hhost removed
        gadget hgadget hinterface).vertexCount) →
      Signature R domainCardinality
        ((host.substituteReversedBoundary hhost removed
          gadget hgadget hinterface).arity vertex) :=
  (prepareSubstitution host hhost removed
    gadget.reverseBoundary
    (gadget.reverseBoundary_wellFormed hgadget)
    hinterface).glueInterfaceSignature
      (prepareReversedSubstitutionSignature
        host hhost hostSignature removed gadget hgadget
        gadgetSignature hinterface)

end Undec.Core.Holant.Diagram.ShapeCode
