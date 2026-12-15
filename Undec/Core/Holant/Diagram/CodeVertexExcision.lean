module

public import Undec.Core.Holant.Diagram.CodePresentation
public import Undec.Core.Holant.Diagram.VertexExcision
public import Undec.Core.Holant.Encoding.FinRemoval

/-!
# Canonical ordered vertex excision on dependent shape codes

This module presents semantic vertex excision as a canonical dependent
`ShapeCode`.  Flags retain their indices, the removed vertex is deleted by
the order-preserving one-index equivalence, and the old boundary followed by
the exposed ordered ports is flattened through `finSumFinEquiv`.

The generic finite-presentation theorem supplies the complete shape
invariant.  Raw tables, parser preservation, denotational evaluation,
effectivity, size, and complexity are separate layers.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

open Undec.Core.Holant.Encoding.FinRemoval

/-- Canonical order-preserving equivalence for vertices surviving one
selected vertex. -/
def survivingVertexEquiv
    (code : ShapeCode) (removed : Fin code.vertexCount) :
    {vertex : Fin code.vertexCount // vertex ≠ removed} ≃
      Fin (code.vertexCount - 1) :=
  removeOneEquivOfIndex removed

/-- Canonical dependent-code vertex excision.  The new boundary lists the
old boundary first and the selected vertex's ordered ports second. -/
@[reducible]
noncomputable def exciseVertex
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) : ShapeCode :=
  ofHalfEdge
    ((code.structuralDiagram hwellFormed).exciseVertex removed)
    (Equiv.refl (Fin code.flagCount))
    (code.survivingVertexEquiv removed)
    finSumFinEquiv

/-- Canonical dependent vertex excision preserves the complete shape
invariant. -/
theorem exciseVertex_wellFormed
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    (code.exciseVertex hwellFormed removed).WellFormed :=
  ofHalfEdge_wellFormed
    ((code.structuralDiagram hwellFormed).exciseVertex removed)
    (Equiv.refl (Fin code.flagCount))
    (code.survivingVertexEquiv removed)
    finSumFinEquiv

@[simp]
theorem exciseVertex_flagCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    (code.exciseVertex hwellFormed removed).flagCount =
      code.flagCount :=
  rfl

@[simp]
theorem exciseVertex_vertexCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    (code.exciseVertex hwellFormed removed).vertexCount =
      code.vertexCount - 1 :=
  rfl

@[simp]
theorem exciseVertex_boundaryCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    (code.exciseVertex hwellFormed removed).boundaryCount =
      code.boundaryCount + code.arity removed :=
  rfl

@[simp]
theorem exciseVertex_circles
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    (code.exciseVertex hwellFormed removed).circles =
      code.circles :=
  rfl

/-- A surviving vertex retains the arity of its expanded old index. -/
theorem exciseVertex_arity
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (vertex : Fin (code.vertexCount - 1)) :
    (code.exciseVertex hwellFormed removed).arity vertex =
      code.arity
        ((code.survivingVertexEquiv removed).symm vertex).val :=
  rfl

/-- A surviving vertex's ordered port flag keeps its original flag index. -/
theorem exciseVertex_portFlag
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (vertex : Fin (code.vertexCount - 1))
    (port :
      Fin
        (code.arity
          ((code.survivingVertexEquiv removed).symm vertex).val)) :
    (code.exciseVertex hwellFormed removed).portFlag
        vertex
        (Fin.cast
          (code.exciseVertex_arity
            hwellFormed removed vertex).symm port) =
      code.portFlag
        ((code.survivingVertexEquiv removed).symm vertex).val
        port := by
  rfl

/-- An old boundary flag keeps its original flag index. -/
theorem exciseVertex_boundaryFlag_old
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (boundary : Fin code.boundaryCount) :
    (code.exciseVertex hwellFormed removed).boundaryFlag
        (Fin.castAdd (code.arity removed) boundary) =
      code.boundaryFlag boundary := by
  change
    ((code.structuralDiagram hwellFormed).exciseVertex
        removed).boundaryFlag
        (finSumFinEquiv.symm
          (Fin.castAdd (code.arity removed) boundary)) =
      code.boundaryFlag boundary
  unfold structuralDiagram
  rw [finSumFinEquiv_symm_apply_castAdd]
  exact
    HalfEdge.exciseVertex_boundaryFlag_old
      (code.structuralDiagram hwellFormed)
      removed boundary

/-- The new boundary position for a removed tensor port carries that port's
old flag index. -/
theorem exciseVertex_boundaryFlag_port
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (port : Fin (code.arity removed)) :
    (code.exciseVertex hwellFormed removed).boundaryFlag
        (Fin.natAdd code.boundaryCount port) =
      code.portFlag removed port := by
  change
    ((code.structuralDiagram hwellFormed).exciseVertex
        removed).boundaryFlag
        (finSumFinEquiv.symm
          (Fin.natAdd code.boundaryCount port)) =
      code.portFlag removed port
  unfold structuralDiagram
  rw [finSumFinEquiv_symm_apply_natAdd]
  exact
    HalfEdge.exciseVertex_boundaryFlag_port
      (code.structuralDiagram hwellFormed)
      removed port

/-- Before case-splitting the two boundary blocks, canonical code excision
is exactly semantic excision followed by `finSumFinEquiv`.  This form is the
most convenient audit bridge for denotation and isomorphism proofs. -/
theorem exciseVertex_boundaryFlag_sum
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (boundary :
      Fin code.boundaryCount ⊕ Fin (code.arity removed)) :
    (code.exciseVertex hwellFormed removed).boundaryFlag
        (finSumFinEquiv boundary) =
      ((code.structuralDiagram hwellFormed).exciseVertex
        removed).boundaryFlag boundary := by
  change
    ((code.structuralDiagram hwellFormed).exciseVertex
        removed).boundaryFlag
        (finSumFinEquiv.symm
          (finSumFinEquiv boundary)) =
      ((code.structuralDiagram hwellFormed).exciseVertex
        removed).boundaryFlag boundary
  exact congrArg
    ((code.structuralDiagram hwellFormed).exciseVertex
      removed).boundaryFlag
    (finSumFinEquiv.symm_apply_apply boundary)

end Undec.Core.Holant.Diagram.ShapeCode
