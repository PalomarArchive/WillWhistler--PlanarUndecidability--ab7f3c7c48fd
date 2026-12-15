module

public import Undec.Core.Holant.Diagram.CodeGlueFold
public import Undec.Core.Holant.Diagram.CodeOperations
public import Undec.Core.Holant.Diagram.CodeVertexExcision

/-!
# Canonical vertex substitution on dependent shape codes

This module is the structural dependent-code counterpart of semantic vertex
substitution.  It visibly performs the same three operations:

1. excise the selected host vertex, placing its ordered ports after the old
   host boundary;
2. take disjoint union with a gadget whose complete boundary has the selected
   arity;
3. close the two resulting interface blocks with `InterfaceCode`.

The resulting flat order is therefore

`host boundary, selected host ports, gadget boundary`.

Denotation, raw correspondence, parser preservation, effectivity, encoded
size, source preservation, and bit-machine time are separate modules and
audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- Arithmetic boundary equality underlying the flat substitution layout,
independent of all well-formedness witnesses. -/
theorem substitutionFlatBoundaryCount_eq
    (host : ShapeCode)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    host.boundaryCount + host.arity removed +
        gadget.boundaryCount =
      interfaceBoundaryCount
        host.boundaryCount (host.arity removed) := by
  rw [hinterface]
  rfl

/-- Prepare the exact proof-carrying outer/left/right boundary layout used
by dependent substitution.  The left interface is the selected host
vertex's ordered port block; the right interface is the complete gadget
boundary. -/
@[reducible]
noncomputable def prepareSubstitution
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    InterfaceCode host.boundaryCount
      (host.arity removed) where
  code :=
    (host.exciseVertex hhost removed).disjointUnion gadget
  wellFormed :=
    disjointUnion_wellFormed
      (host.exciseVertex_wellFormed hhost removed)
      hgadget
  boundaryCount_eq :=
    substitutionFlatBoundaryCount_eq
      host removed gadget hinterface

@[simp]
theorem prepareSubstitution_flagCount
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (prepareSubstitution host hhost removed
        gadget hgadget hinterface).code.flagCount =
      host.flagCount + gadget.flagCount := by
  simp

@[simp]
theorem prepareSubstitution_vertexCount
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (prepareSubstitution host hhost removed
        gadget hgadget hinterface).code.vertexCount =
      (host.vertexCount - 1) + gadget.vertexCount := by
  simp

@[simp]
theorem prepareSubstitution_boundaryCount
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (prepareSubstitution host hhost removed
        gadget hgadget hinterface).code.boundaryCount =
      interfaceBoundaryCount
        host.boundaryCount (host.arity removed) :=
  (prepareSubstitution host hhost removed
    gadget hgadget hinterface).boundaryCount_eq

/-- Canonical dependent shape code obtained by substituting the gadget at
the selected host vertex. -/
@[reducible]
noncomputable def substitute
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    ShapeCode :=
  (prepareSubstitution host hhost removed
    gadget hgadget hinterface).glueInterface

/-- Canonical dependent substitution preserves the complete shape
invariant. -/
theorem substitute_wellFormed
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (host.substitute hhost removed
      gadget hgadget hinterface).WellFormed :=
  (prepareSubstitution host hhost removed
    gadget hgadget hinterface).glueInterface_wellFormed

/-- Substitution retains exactly the old host boundary block. -/
@[simp]
theorem substitute_boundaryCount
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (host.substitute hhost removed
      gadget hgadget hinterface).boundaryCount =
      host.boundaryCount :=
  (prepareSubstitution host hhost removed
    gadget hgadget hinterface).glueInterface_boundaryCount

/-- Substitution removes the selected host vertex and retains every gadget
vertex. -/
@[simp]
theorem substitute_vertexCount
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (host.substitute hhost removed
      gadget hgadget hinterface).vertexCount =
      (host.vertexCount - 1) + gadget.vertexCount := by
  unfold substitute
  rw [InterfaceCode.glueInterface_vertexCount]

/-- Each interface glue removes its two boundary flags; all other host and
gadget flags remain. -/
@[simp]
theorem substitute_flagCount
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (host.substitute hhost removed
      gadget hgadget hinterface).flagCount =
      host.flagCount + gadget.flagCount -
        2 * host.arity removed := by
  unfold substitute
  rw [InterfaceCode.glueInterface_flagCount]

end Undec.Core.Holant.Diagram.ShapeCode
