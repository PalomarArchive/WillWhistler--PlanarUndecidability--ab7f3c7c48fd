module

public import Undec.Core.Holant.Diagram.CodeGlueDenotation
public import Undec.Core.Holant.Diagram.CodeGlueFoldSignature

/-!
# Denotation of iterated interface gluing

An interface code has outer, left, and right boundary blocks. The canonical
fold joins the last left/right pair at each step. This module states its
value as the corresponding ordered sequence of boundary contractions,
including every possible free-circle branch.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode

open Undec.Core.Holant.Diagram.HalfEdge
open Undec.Core.Holant.Encoding.FinRemoval

universe u

variable {R : Type u} {domainCardinality outerBoundaryCount : ℕ}

/-- The vertex signatures are definitionally unchanged at one interface
step. -/
def stepSignature {n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (signature :
      (vertex : Fin input.code.vertexCount) →
        Signature R domainCardinality (input.code.arity vertex)) :
    (vertex : Fin input.step.code.vertexCount) →
      Signature R domainCardinality (input.step.code.arity vertex) :=
  signature

/-- Evaluation after one canonical interface step is contraction of the
selected last pair of boundary positions. -/
theorem evaluate_step
    [CommSemiring R] {n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (signature :
      (vertex : Fin input.code.vertexCount) →
        Signature R domainCardinality (input.code.arity vertex))
    (boundaryAssignment :
      Fin input.step.code.boundaryCount → Domain domainCardinality) :
    (input.step.code.denote input.step.wellFormed
        (input.stepSignature signature)).evaluate
        boundaryAssignment =
      contractBoundaryPair
        (input.code.denote input.wellFormed signature).evaluate
        input.leftLastIndex input.rightLastIndex
        (boundaryAssignment ∘
          removeTwoEquivOfDistinct
            input.leftLastIndex input.rightLastIndex
            input.leftLastIndex_ne_rightLastIndex) := by
  exact ShapeCode.evaluate_denote_gluePair
    input.code input.wellFormed signature
    input.leftLastIndex input.rightLastIndex
    input.leftLastIndex_ne_rightLastIndex
    boundaryAssignment

/-- The value-level recursion that contracts an interface in the same
last-to-first order as the numeric code fold. -/
def contractFoldValue [AddCommMonoid R] :
    (interfaceArity : ℕ) →
    (input : InterfaceCode outerBoundaryCount interfaceArity) →
    ((Fin input.code.boundaryCount → Domain domainCardinality) → R) →
    (Fin (close interfaceArity input).code.boundaryCount →
      Domain domainCardinality) → R
  | 0, _, value => value
  | _ + 1, input, value =>
      contractFoldValue _ input.step
        (fun boundaryAssignment =>
          contractBoundaryPair value
            input.leftLastIndex input.rightLastIndex
            (boundaryAssignment ∘
              removeTwoEquivOfDistinct
                input.leftLastIndex input.rightLastIndex
                input.leftLastIndex_ne_rightLastIndex))

/-- The denotation of a completely glued interface is exactly the ordered
fold of boundary contractions of its original open tensor. -/
theorem evaluate_close
    [CommSemiring R]
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (signature :
      (vertex : Fin input.code.vertexCount) →
        Signature R domainCardinality (input.code.arity vertex))
    (boundaryAssignment :
      Fin (close interfaceArity input).code.boundaryCount →
        Domain domainCardinality) :
    ((close interfaceArity input).code.denote
        (close interfaceArity input).wellFormed
        (closeSignature interfaceArity input signature)).evaluate
        boundaryAssignment =
      contractFoldValue interfaceArity input
        (input.code.denote input.wellFormed signature).evaluate
        boundaryAssignment := by
  induction interfaceArity with
  | zero =>
      rfl
  | succ n induction =>
      have hstep :
          (input.step.code.denote input.step.wellFormed
            (input.stepSignature signature)).evaluate =
          fun assignment =>
            contractBoundaryPair
              (input.code.denote input.wellFormed signature).evaluate
              input.leftLastIndex input.rightLastIndex
              (assignment ∘
                removeTwoEquivOfDistinct
                  input.leftLastIndex input.rightLastIndex
                  input.leftLastIndex_ne_rightLastIndex) := by
        funext assignment
        exact evaluate_step input signature assignment
      change
        ((close n input.step).code.denote
          (close n input.step).wellFormed
          (closeSignature n input.step
            (input.stepSignature signature))).evaluate
          boundaryAssignment =
        contractFoldValue n input.step
          (fun assignment =>
            contractBoundaryPair
              (input.code.denote input.wellFormed signature).evaluate
              input.leftLastIndex input.rightLastIndex
              (assignment ∘
                removeTwoEquivOfDistinct
                  input.leftLastIndex input.rightLastIndex
                  input.leftLastIndex_ne_rightLastIndex))
          boundaryAssignment
      exact
        (induction input.step
          (input.stepSignature signature) boundaryAssignment).trans
          (congrArg
            (fun value =>
              contractFoldValue n input.step value
                boundaryAssignment)
            hstep)

end Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
