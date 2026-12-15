module

public import Undec.Core.Holant.Diagram.CodeGlueFoldDenotation
public import Undec.Core.Holant.Diagram.CodeOrientedSubstitutionSignature
public import Undec.Core.Holant.Diagram.CodeBoundaryRelabelDenotation

/-!
# Denotation of oriented code substitution

A host vertex is excised, its ordered ports are exposed, the gadget boundary
is reversed, and the flat interface is glued last-to-first. The value of the
result is exactly the corresponding ordered fold of pair contractions on the
prepared disjoint-union tensor. This theorem does not yet simplify the
excised-host tensor to a closed formula involving the removed signature.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

universe u

/-- The tensor prepared for oriented substitution factors into the excised
host tensor and the gadget tensor. The right interface reads the gadget's
boundary in reverse order. -/
theorem evaluate_denote_prepareReversedSubstitution
    {R : Type u} {domainCardinality : ℕ}
    [CommSemiring R]
    (host : ShapeCode) (hhost : host.WellFormed)
    (hostSignature :
      (vertex : Fin host.vertexCount) →
        Signature R domainCardinality (host.arity vertex))
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (gadgetSignature :
      (vertex : Fin gadget.vertexCount) →
        Signature R domainCardinality (gadget.arity vertex))
    (hinterface : gadget.boundaryCount = host.arity removed)
    (boundaryAssignment :
      Fin (prepareSubstitution host hhost removed
        gadget.reverseBoundary
        (gadget.reverseBoundary_wellFormed hgadget)
        hinterface).code.boundaryCount → Domain domainCardinality) :
    ((prepareSubstitution host hhost removed
        gadget.reverseBoundary
        (gadget.reverseBoundary_wellFormed hgadget)
        hinterface).code.denote
      (prepareSubstitution host hhost removed
        gadget.reverseBoundary
        (gadget.reverseBoundary_wellFormed hgadget)
        hinterface).wellFormed
      (prepareReversedSubstitutionSignature
        host hhost hostSignature removed gadget hgadget
        gadgetSignature hinterface)).evaluate boundaryAssignment =
      ((host.exciseVertex hhost removed).denote
        (host.exciseVertex_wellFormed hhost removed)
        (exciseVertexSignature host hhost hostSignature removed)).evaluate
          (boundaryAssignment ∘ Fin.castAdd gadget.boundaryCount) *
      (gadget.denote hgadget gadgetSignature).evaluate
        ((boundaryAssignment ∘
          Fin.natAdd (host.boundaryCount + host.arity removed)) ∘
          Fin.revPerm) := by
  change
    (((host.exciseVertex hhost removed).disjointUnion
        gadget.reverseBoundary).denote
      (disjointUnion_wellFormed
        (host.exciseVertex_wellFormed hhost removed)
        (gadget.reverseBoundary_wellFormed hgadget))
      (disjointUnionSignature
        (host.exciseVertex hhost removed) gadget.reverseBoundary
        (exciseVertexSignature
          host hhost hostSignature removed) gadgetSignature)).evaluate
      boundaryAssignment = _
  have hfactor :=
    evaluate_denote_disjointUnion
      (host.exciseVertex hhost removed) gadget.reverseBoundary
      (host.exciseVertex_wellFormed hhost removed)
      (gadget.reverseBoundary_wellFormed hgadget)
      (exciseVertexSignature host hhost hostSignature removed)
      gadgetSignature boundaryAssignment
  have hreverse :=
    evaluate_denote_reverseBoundary
      gadget hgadget gadgetSignature
      (boundaryAssignment ∘
        Fin.natAdd (host.exciseVertex hhost removed).boundaryCount)
  exact hfactor.trans
    (congrArg
      (fun value : R =>
        ((host.exciseVertex hhost removed).denote
          (host.exciseVertex_wellFormed hhost removed)
          (exciseVertexSignature
            host hhost hostSignature removed)).evaluate
            (boundaryAssignment ∘ Fin.castAdd gadget.boundaryCount) *
          value)
      hreverse)

/-- Value of a reversed-boundary code substitution as an explicit ordered
interface contraction. -/
theorem evaluate_denote_substituteReversedBoundary
    {R : Type u} {domainCardinality : ℕ}
    [CommSemiring R]
    (host : ShapeCode) (hhost : host.WellFormed)
    (hostSignature :
      (vertex : Fin host.vertexCount) →
        Signature R domainCardinality (host.arity vertex))
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (gadgetSignature :
      (vertex : Fin gadget.vertexCount) →
        Signature R domainCardinality (gadget.arity vertex))
    (hinterface : gadget.boundaryCount = host.arity removed)
    (boundaryAssignment :
      Fin (host.substituteReversedBoundary hhost removed
        gadget hgadget hinterface).boundaryCount →
        Domain domainCardinality) :
    ((host.substituteReversedBoundary hhost removed
        gadget hgadget hinterface).denote
      (host.substituteReversedBoundary_wellFormed
        hhost removed gadget hgadget hinterface)
      (substituteReversedBoundarySignature
        host hhost hostSignature removed gadget hgadget
        gadgetSignature hinterface)).evaluate boundaryAssignment =
      let prepared :=
        prepareSubstitution host hhost removed
          gadget.reverseBoundary
          (gadget.reverseBoundary_wellFormed hgadget)
          hinterface
      InterfaceCode.contractFoldValue
        (host.arity removed) prepared
        (prepared.code.denote prepared.wellFormed
          (prepareReversedSubstitutionSignature
            host hhost hostSignature removed gadget hgadget
            gadgetSignature hinterface)).evaluate
        boundaryAssignment := by
  let prepared :=
    prepareSubstitution host hhost removed
      gadget.reverseBoundary
      (gadget.reverseBoundary_wellFormed hgadget)
      hinterface
  exact InterfaceCode.evaluate_close
    (host.arity removed) prepared
    (prepareReversedSubstitutionSignature
      host hhost hostSignature removed gadget hgadget
      gadgetSignature hinterface)
    boundaryAssignment

/-- Oriented substitution contracts the tensor product of the excised host
and the reversed-boundary gadget. This is an exact value law for all finite
domains, including zero. -/
theorem evaluate_denote_substituteReversedBoundary_factorized
    {R : Type u} {domainCardinality : ℕ}
    [CommSemiring R]
    (host : ShapeCode) (hhost : host.WellFormed)
    (hostSignature :
      (vertex : Fin host.vertexCount) →
        Signature R domainCardinality (host.arity vertex))
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (gadgetSignature :
      (vertex : Fin gadget.vertexCount) →
        Signature R domainCardinality (gadget.arity vertex))
    (hinterface : gadget.boundaryCount = host.arity removed)
    (boundaryAssignment :
      Fin (host.substituteReversedBoundary hhost removed
        gadget hgadget hinterface).boundaryCount →
        Domain domainCardinality) :
    ((host.substituteReversedBoundary hhost removed
        gadget hgadget hinterface).denote
      (host.substituteReversedBoundary_wellFormed
        hhost removed gadget hgadget hinterface)
      (substituteReversedBoundarySignature
        host hhost hostSignature removed gadget hgadget
        gadgetSignature hinterface)).evaluate boundaryAssignment =
      let prepared :=
        prepareSubstitution host hhost removed
          gadget.reverseBoundary
          (gadget.reverseBoundary_wellFormed hgadget)
          hinterface
      InterfaceCode.contractFoldValue
        (host.arity removed) prepared
        (fun assignment =>
          ((host.exciseVertex hhost removed).denote
            (host.exciseVertex_wellFormed hhost removed)
            (exciseVertexSignature
              host hhost hostSignature removed)).evaluate
              (assignment ∘ Fin.castAdd gadget.boundaryCount) *
          (gadget.denote hgadget gadgetSignature).evaluate
            ((assignment ∘
              Fin.natAdd (host.boundaryCount + host.arity removed)) ∘
              Fin.revPerm))
        boundaryAssignment := by
  let prepared :=
    prepareSubstitution host hhost removed
      gadget.reverseBoundary
      (gadget.reverseBoundary_wellFormed hgadget)
      hinterface
  have hfold :=
    evaluate_denote_substituteReversedBoundary
      host hhost hostSignature removed gadget hgadget
      gadgetSignature hinterface boundaryAssignment
  have hprepare :
      (prepared.code.denote prepared.wellFormed
        (prepareReversedSubstitutionSignature
          host hhost hostSignature removed gadget hgadget
          gadgetSignature hinterface)).evaluate =
        fun assignment =>
          ((host.exciseVertex hhost removed).denote
            (host.exciseVertex_wellFormed hhost removed)
            (exciseVertexSignature
              host hhost hostSignature removed)).evaluate
              (assignment ∘ Fin.castAdd gadget.boundaryCount) *
          (gadget.denote hgadget gadgetSignature).evaluate
            ((assignment ∘
              Fin.natAdd (host.boundaryCount + host.arity removed)) ∘
              Fin.revPerm) := by
    funext assignment
    exact evaluate_denote_prepareReversedSubstitution
      host hhost hostSignature removed gadget hgadget
      gadgetSignature hinterface assignment
  exact hfold.trans
    (congrArg
      (fun value =>
        InterfaceCode.contractFoldValue
          (host.arity removed) prepared value boundaryAssignment)
      hprepare)

end Undec.Core.Holant.Diagram.ShapeCode
