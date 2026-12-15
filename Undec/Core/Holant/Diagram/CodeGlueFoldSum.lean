module

public import Undec.Core.Holant.Diagram.CodeGlueFoldDenotation

/-!
# Finite-sum form of interface contraction

The recursive interface fold contracts one pair at a time, last to first.
This module indexes the complete choice of contracted values by a function
on `Fin interfaceArity` and proves that the recursive value is a single
finite sum over those functions. The boundary assignment is built by the
same survivor compressions as the numeric code operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode

open Undec.Core.Holant.Diagram.HalfEdge
open Undec.Core.Holant.Encoding.FinRemoval

universe u

variable {R : Type u} {domainCardinality outerBoundaryCount : ℕ}

/-- Restore the deleted interface flags from a complete assignment to
the final outer boundary and one value for each glued pair. -/
def expandFoldAssignment :
    (interfaceArity : ℕ) →
    (input : InterfaceCode outerBoundaryCount interfaceArity) →
    (Fin (close interfaceArity input).code.boundaryCount →
      Domain domainCardinality) →
    (Fin interfaceArity → Domain domainCardinality) →
    Fin input.code.boundaryCount → Domain domainCardinality
  | 0, _input, outer, _ports => outer
  | n + 1, input, outer, ports =>
      extendBoundaryAssignment
        input.leftLastIndex input.rightLastIndex
        ((expandFoldAssignment n input.step outer
          (ports ∘ Fin.castSucc)) ∘
          removeTwoEquivOfDistinct
            input.leftLastIndex input.rightLastIndex
            input.leftLastIndex_ne_rightLastIndex)
        (ports (Fin.last n))

/-- Complete interface contraction is one sum over assignments to its
ordered list of glued pairs. This holds even when the domain is empty. -/
theorem contractFoldValue_eq_sum
    [AddCommMonoid R]
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (value :
      (Fin input.code.boundaryCount → Domain domainCardinality) → R)
    (outer :
      Fin (close interfaceArity input).code.boundaryCount →
        Domain domainCardinality) :
    contractFoldValue interfaceArity input value outer =
      ∑ ports : Fin interfaceArity → Domain domainCardinality,
        value (expandFoldAssignment
          interfaceArity input outer ports) := by
  induction interfaceArity with
  | zero =>
      simp [contractFoldValue, expandFoldAssignment, one_nsmul]
  | succ n induction =>
      let stepValue :
          (Fin input.step.code.boundaryCount →
            Domain domainCardinality) → R :=
        fun boundary =>
          contractBoundaryPair value
            input.leftLastIndex input.rightLastIndex
            (boundary ∘
              removeTwoEquivOfDistinct
                input.leftLastIndex input.rightLastIndex
                input.leftLastIndex_ne_rightLastIndex)
      have hIH := induction input.step stepValue outer
      change contractFoldValue n input.step stepValue outer = _
      rw [hIH]
      simp only [stepValue, contractBoundaryPair]
      let reindex :
          ((Fin n → Domain domainCardinality) ×
            Domain domainCardinality) ≃
              (Fin (n + 1) → Domain domainCardinality) :=
        (Equiv.prodComm _ _).trans
          (Fin.snocEquiv (fun _ => Domain domainCardinality))
      calc
        (∑ ports : Fin n → Domain domainCardinality,
          ∑ contractedValue : Domain domainCardinality,
            value
              (extendBoundaryAssignment
                input.leftLastIndex input.rightLastIndex
                (expandFoldAssignment n input.step outer ports ∘
                  removeTwoEquivOfDistinct
                    input.leftLastIndex input.rightLastIndex
                    input.leftLastIndex_ne_rightLastIndex)
                contractedValue)) =
          ∑ choice :
              (Fin n → Domain domainCardinality) ×
                Domain domainCardinality,
            value
              (extendBoundaryAssignment
                input.leftLastIndex input.rightLastIndex
                (expandFoldAssignment n input.step outer choice.1 ∘
                  removeTwoEquivOfDistinct
                    input.leftLastIndex input.rightLastIndex
                    input.leftLastIndex_ne_rightLastIndex)
                choice.2) := by
          rw [Fintype.sum_prod_type]
        _ = ∑ ports : Fin (n + 1) → Domain domainCardinality,
              value (expandFoldAssignment (n + 1) input outer ports) := by
          apply Fintype.sum_equiv reindex
          intro choice
          congr 1
          simp only [expandFoldAssignment, reindex,
            Equiv.trans_apply, Equiv.prodComm_apply,
            Fin.snocEquiv_apply]
          congr 1
          · funext port
            have hprefix :
                ((Fin.snocEquiv
                    (fun _ => Domain domainCardinality))
                    choice.swap ∘ Fin.castSucc) = choice.1 := by
              funext index
              simp only [Function.comp_apply,
                Fin.snocEquiv_apply, Fin.snoc_castSucc]
              rfl
            rw [hprefix]
          · simp

/-- The value of the fully glued code is a single sum over all ordered
interface values in its original tensor. -/
theorem evaluate_close_eq_sum
    [CommSemiring R]
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (signature :
      (vertex : Fin input.code.vertexCount) →
        Signature R domainCardinality (input.code.arity vertex))
    (outer :
      Fin (close interfaceArity input).code.boundaryCount →
        Domain domainCardinality) :
    ((close interfaceArity input).code.denote
      (close interfaceArity input).wellFormed
      (closeSignature interfaceArity input signature)).evaluate outer =
      ∑ ports : Fin interfaceArity → Domain domainCardinality,
        (input.code.denote input.wellFormed signature).evaluate
          (expandFoldAssignment interfaceArity input outer ports) := by
  exact (evaluate_close interfaceArity input signature outer).trans
    (contractFoldValue_eq_sum interfaceArity input
      (input.code.denote input.wellFormed signature).evaluate outer)

end Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
