module

public import Undec.Core.Holant.Diagram.CodeOrientedSubstitution

/-!
# Arity of vertices in reversed-boundary substitution

Substitution leaves the ordered ports of every surviving host vertex and
every gadget vertex unchanged. These two block equations make that fact
available independently of a signature table or a chosen source encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- Every surviving host vertex keeps its arity in the initial block. -/
theorem substituteReversedBoundary_arity_survivor
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed)
    (vertex : Fin (host.vertexCount - 1)) :
    (host.substituteReversedBoundary hhost removed
      gadget hgadget hinterface).arity
        (Fin.cast
          (host.substituteReversedBoundary_vertexCount hhost removed
            gadget hgadget hinterface).symm
          (Fin.castAdd gadget.vertexCount vertex)) =
      host.arity ((host.survivingVertexEquiv removed).symm vertex).val := by
  unfold substituteReversedBoundary substitute
  rw [InterfaceCode.glueInterface_arity]
  change ((host.exciseVertex hhost removed).disjointUnion
    gadget.reverseBoundary).arity
      (Fin.castAdd gadget.vertexCount vertex) = _
  have hblock := disjointUnion_arity_castAdd
    (host.exciseVertex hhost removed) gadget.reverseBoundary vertex
  change ((host.exciseVertex hhost removed).disjointUnion
    gadget.reverseBoundary).arity
      (Fin.castAdd gadget.vertexCount vertex) =
        (host.exciseVertex hhost removed).arity vertex at hblock
  exact hblock.trans (host.exciseVertex_arity hhost removed vertex)

/-- The same equation indexed by an original host vertex instead of
its compressed survivor index. -/
theorem substituteReversedBoundary_arity_original
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed)
    (vertex : Fin host.vertexCount) (hne : vertex ≠ removed) :
    (host.substituteReversedBoundary hhost removed
      gadget hgadget hinterface).arity
        (Fin.cast
          (host.substituteReversedBoundary_vertexCount hhost removed
            gadget hgadget hinterface).symm
          (Fin.castAdd gadget.vertexCount
            (host.survivingVertexEquiv removed ⟨vertex, hne⟩))) =
      host.arity vertex := by
  have h := host.substituteReversedBoundary_arity_survivor
    hhost removed gadget hgadget hinterface
      (host.survivingVertexEquiv removed ⟨vertex, hne⟩)
  simpa only [Equiv.symm_apply_apply] using h

/-- Every gadget vertex keeps its arity in the final block. -/
theorem substituteReversedBoundary_arity_gadget
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed)
    (vertex : Fin gadget.vertexCount) :
    (host.substituteReversedBoundary hhost removed
      gadget hgadget hinterface).arity
        (Fin.cast
          (host.substituteReversedBoundary_vertexCount hhost removed
            gadget hgadget hinterface).symm
          (Fin.natAdd (host.vertexCount - 1) vertex)) =
      gadget.arity vertex := by
  unfold substituteReversedBoundary substitute
  rw [InterfaceCode.glueInterface_arity]
  change ((host.exciseVertex hhost removed).disjointUnion
    gadget.reverseBoundary).arity
      (Fin.natAdd (host.vertexCount - 1) vertex) = _
  have hblock := disjointUnion_arity_natAdd
    (host.exciseVertex hhost removed) gadget.reverseBoundary vertex
  change ((host.exciseVertex hhost removed).disjointUnion
    gadget.reverseBoundary).arity
      (Fin.natAdd (host.vertexCount - 1) vertex) =
        gadget.arity vertex at hblock
  exact hblock

end Undec.Core.Holant.Diagram.ShapeCode
