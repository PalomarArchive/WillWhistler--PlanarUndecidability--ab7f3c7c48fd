module

public import Undec.Core.Holant.Diagram.CodeBoundaryRelabel
public import Undec.Core.Holant.Diagram.Isomorphism

/-!
# Denotation of boundary relabelling

Relabelling a numeric boundary table has exactly the expected effect on the
open tensor. The first theorem compares the complete semantic diagrams; the
evaluation theorem then follows without an assignment-level calculation.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

universe u

/-- Numeric boundary relabelling and semantic boundary relabelling produce
the same ordered open diagram. -/
theorem denote_relabelBoundary
    {R : Type u} {domainCardinality : ℕ}
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (permutation : Equiv.Perm (Fin code.boundaryCount)) :
    (code.relabelBoundary permutation).denote
        (code.relabelBoundary_wellFormed hwellFormed permutation)
        signature =
      (code.denote hwellFormed signature).relabel permutation := by
  rfl

/-- Renaming the exposed boundary leaves every internal vertex weight
unchanged for a fixed physical flag assignment. -/
theorem assignmentWeight_relabelBoundary
    {R : Type u} [CommMonoid R] {domainCardinality : ℕ}
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (permutation : Equiv.Perm (Fin code.boundaryCount))
    (flags : Fin code.flagCount → Fin domainCardinality) :
    ((code.relabelBoundary permutation).denote
      (code.relabelBoundary_wellFormed hwellFormed permutation)
      signature).assignmentWeight flags =
      (code.denote hwellFormed signature).assignmentWeight flags := by
  rfl

/-- Boundary relabelling permutes the inputs of the denoted tensor. -/
theorem evaluate_denote_relabelBoundary
    {R : Type u} {domainCardinality : ℕ}
    [CommSemiring R]
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (permutation : Equiv.Perm (Fin code.boundaryCount))
    (boundaryAssignment :
      Fin code.boundaryCount → Domain domainCardinality) :
    ((code.relabelBoundary permutation).denote
        (code.relabelBoundary_wellFormed hwellFormed permutation)
        signature).evaluate boundaryAssignment =
      (code.denote hwellFormed signature).evaluate
        (boundaryAssignment ∘ permutation) := by
  rw [denote_relabelBoundary]
  exact HalfEdge.evaluate_relabel _ _ _

/-- Reversing the boundary order reverses the inputs of the denoted tensor. -/
theorem evaluate_denote_reverseBoundary
    {R : Type u} {domainCardinality : ℕ}
    [CommSemiring R]
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (boundaryAssignment :
      Fin code.boundaryCount → Domain domainCardinality) :
    (code.reverseBoundary.denote
        (code.reverseBoundary_wellFormed hwellFormed)
        signature).evaluate boundaryAssignment =
      (code.denote hwellFormed signature).evaluate
        (boundaryAssignment ∘ Fin.revPerm) := by
  exact evaluate_denote_relabelBoundary
    code hwellFormed signature Fin.revPerm boundaryAssignment

/-- Boundary relabelling keeps the exact number of port slots. -/
@[simp]
theorem relabelBoundary_portCount
    (code : ShapeCode)
    (permutation : Equiv.Perm (Fin code.boundaryCount)) :
    (code.relabelBoundary permutation).portCount = code.portCount := by
  rfl

/-- Boundary relabelling keeps the exact number of table items. -/
@[simp]
theorem relabelBoundary_itemCount
    (code : ShapeCode)
    (permutation : Equiv.Perm (Fin code.boundaryCount)) :
    (code.relabelBoundary permutation).itemCount = code.itemCount := by
  rfl

@[simp]
theorem reverseBoundary_itemCount (code : ShapeCode) :
    code.reverseBoundary.itemCount = code.itemCount := by
  rfl

end Undec.Core.Holant.Diagram.ShapeCode
