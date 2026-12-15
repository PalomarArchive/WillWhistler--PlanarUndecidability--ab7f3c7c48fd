module

public import Undec.Core.Holant.Diagram.OrderedGadgetInsertion
public import Undec.Core.Holant.Diagram.CodeOrientedSubstitutionDenotation
public import Undec.Core.Holant.Diagram.CodeVertexExcisionEvaluation

/-!
# Value of oriented typed-gadget insertion

The typed insertion uses the same transported signatures as code-level
reversed-boundary substitution. Its value is the ordered contraction of the
prepared tensor, including the free-circle cases in the interface fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- The typed host tensor is the contraction of its numeric vertex cut with
the removed vertex's ordered signature. -/
theorem evaluate_eq_sum_exciseVertex [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (assignment : Fin n → Domain domainCardinality) :
    host.evaluate assignment =
      ∑ ports : Assignment domainCardinality (host.shape.arity removed),
        host.signature removed ports *
          ((host.shape.exciseVertex host.wellFormed removed).denote
            (host.shape.exciseVertex_wellFormed host.wellFormed removed)
            (ShapeCode.exciseVertexSignature
              host.shape host.wellFormed host.signature removed)).evaluate
              (Fin.append (assignment ∘ host.boundaryEquiv) ports) := by
  exact ShapeCode.evaluate_eq_sum_denote_exciseVertex
    host.shape host.wellFormed host.signature removed
    (assignment ∘ host.boundaryEquiv)

/-- Evaluation of the fully signed oriented insertion as an ordered
interface contraction. The prepared tensor contains the surviving host
vertices and the gadget vertices. -/
theorem evaluate_insertVertex [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (assignment : Fin n → Domain domainCardinality) :
    (host.insertVertex removed gadget).evaluate assignment =
      let prepared :=
        ShapeCode.prepareSubstitution
          host.shape host.wellFormed removed
          gadget.shape.reverseBoundary
          (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
          gadget.boundaryCount_eq
      ShapeCode.InterfaceCode.contractFoldValue
        (host.shape.arity removed) prepared
        (prepared.code.denote prepared.wellFormed
          (ShapeCode.prepareReversedSubstitutionSignature
            host.shape host.wellFormed host.signature removed
            gadget.shape gadget.wellFormed gadget.signature
            gadget.boundaryCount_eq)).evaluate
        (assignment ∘ (host.insertVertex removed gadget).boundaryEquiv) := by
  exact ShapeCode.evaluate_denote_substituteReversedBoundary
    host.shape host.wellFormed host.signature removed
    gadget.shape gadget.wellFormed gadget.signature
    gadget.boundaryCount_eq
    (assignment ∘ (host.insertVertex removed gadget).boundaryEquiv)

/-- The prepared value in `evaluate_insertVertex` is the product of the
excised host and the gadget, with the latter's boundary read backwards. -/
theorem evaluate_insertVertex_factorized [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (assignment : Fin n → Domain domainCardinality) :
    (host.insertVertex removed gadget).evaluate assignment =
      let prepared :=
        ShapeCode.prepareSubstitution
          host.shape host.wellFormed removed
          gadget.shape.reverseBoundary
          (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
          gadget.boundaryCount_eq
      ShapeCode.InterfaceCode.contractFoldValue
        (host.shape.arity removed) prepared
        (fun values =>
          ((host.shape.exciseVertex host.wellFormed removed).denote
            (host.shape.exciseVertex_wellFormed host.wellFormed removed)
            (ShapeCode.exciseVertexSignature
              host.shape host.wellFormed host.signature removed)).evaluate
              (values ∘ Fin.castAdd gadget.shape.boundaryCount) *
          (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
            ((values ∘
              Fin.natAdd
                (host.shape.boundaryCount + host.shape.arity removed)) ∘
              Fin.revPerm))
        (assignment ∘ (host.insertVertex removed gadget).boundaryEquiv) := by
  exact ShapeCode.evaluate_denote_substituteReversedBoundary_factorized
    host.shape host.wellFormed host.signature removed
    gadget.shape gadget.wellFormed gadget.signature
    gadget.boundaryCount_eq
    (assignment ∘ (host.insertVertex removed gadget).boundaryEquiv)

end Undec.Core.Holant.Diagram.OrderedGadget
