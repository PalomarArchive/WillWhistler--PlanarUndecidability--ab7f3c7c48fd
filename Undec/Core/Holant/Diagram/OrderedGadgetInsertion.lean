module

public import Undec.Core.Holant.Diagram.OrderedGadget
public import Undec.Core.Holant.Diagram.CodeOrientedSubstitutionSignature
public import Undec.Core.Holant.Diagram.CodeGlueFoldSize
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceSubadditivity

/-!
# The planar shape of oriented gadget insertion

The gadget boundary is reversed before it is joined to a selected host
vertex. This module exposes the already proved shape-level planarity theorem
at the typed-gadget interface, and gives the output its transported vertex
signatures. The contraction evaluation law is in
`OrderedGadgetInsertionDenotation`.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Insert the shape of a gadget into a host vertex, with the complete
gadget boundary order reversed at the interface. -/
noncomputable def insertedShape {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    ShapeCode :=
  host.shape.substituteReversedBoundary
    host.wellFormed removed gadget.shape gadget.wellFormed
    gadget.boundaryCount_eq

/-- The oriented insertion produces valid half-edge tables. -/
theorem insertedShape_wellFormed {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertedShape removed gadget).WellFormed :=
  host.shape.substituteReversedBoundary_wellFormed
    host.wellFormed removed gadget.shape gadget.wellFormed
    gadget.boundaryCount_eq

/-- Insertion retains the host's ordered external-port count. -/
@[simp]
theorem insertedShape_boundaryCount {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertedShape removed gadget).boundaryCount = n := by
  rw [insertedShape, ShapeCode.substituteReversedBoundary_boundaryCount]
  exact host.boundaryCount_eq

/-- Exactly one host vertex is removed and all gadget vertices survive. -/
@[simp]
theorem insertedShape_vertexCount {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertedShape removed gadget).vertexCount =
      (host.shape.vertexCount - 1) + gadget.shape.vertexCount := by
  exact ShapeCode.substituteReversedBoundary_vertexCount
    host.shape host.wellFormed removed
    gadget.shape gadget.wellFormed gadget.boundaryCount_eq

/-- Every interface wire consumes two flags. -/
@[simp]
theorem insertedShape_flagCount {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertedShape removed gadget).flagCount =
      host.shape.flagCount + gadget.shape.flagCount -
        2 * host.shape.arity removed := by
  exact ShapeCode.substituteReversedBoundary_flagCount
    host.shape host.wellFormed removed
    gadget.shape gadget.wellFormed gadget.boundaryCount_eq

/-- Componentwise outer-planarity is preserved by the actual
reversed-boundary shape insertion. -/
theorem insertedShape_isComponentwiseOuterPlane {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (hhost : host.IsComponentwiseOuterPlane)
    (hgadget : gadget.IsComponentwiseOuterPlane) :
    (Source.canonicalMap
      (host.insertedShape removed gadget)
      (host.insertedShape_wellFormed removed gadget)).HasTotalGenus 0 := by
  exact Source.ShapeCode.substituteReversedBoundary_isPlanar
    host.shape host.wellFormed removed
    gadget.shape gadget.wellFormed gadget.boundaryCount_eq
    hhost hgadget

/-- The full inserted gadget: surviving host vertices and all gadget
vertices carry their original ordered tensors. -/
noncomputable def insertVertex {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    OrderedGadget R domainCardinality n where
  shape := host.insertedShape removed gadget
  boundaryCount_eq := host.insertedShape_boundaryCount removed gadget
  wellFormed := host.insertedShape_wellFormed removed gadget
  signature :=
    ShapeCode.substituteReversedBoundarySignature
      host.shape host.wellFormed host.signature removed
      gadget.shape gadget.wellFormed gadget.signature
      gadget.boundaryCount_eq

@[simp]
theorem insertVertex_shape {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertVertex removed gadget).shape =
      host.insertedShape removed gadget :=
  rfl

/-- Oriented insertion is closed on componentwise outer-plane typed
gadgets. -/
theorem insertVertex_isComponentwiseOuterPlane {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (hhost : host.IsComponentwiseOuterPlane)
    (hgadget : gadget.IsComponentwiseOuterPlane) :
    (host.insertVertex removed gadget).IsComponentwiseOuterPlane :=
  host.insertedShape_isComponentwiseOuterPlane
    removed gadget hhost hgadget

@[simp]
theorem insertVertex_flagCount {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertVertex removed gadget).shape.flagCount =
      host.shape.flagCount + gadget.shape.flagCount -
        2 * host.shape.arity removed :=
  host.insertedShape_flagCount removed gadget

@[simp]
theorem insertVertex_vertexCount {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertVertex removed gadget).shape.vertexCount =
      (host.shape.vertexCount - 1) + gadget.shape.vertexCount :=
  host.insertedShape_vertexCount removed gadget

/-- Interface closure can add at most one free circle for each joined port. -/
theorem insertVertex_circles_le {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertVertex removed gadget).shape.circles ≤
      host.shape.circles + gadget.shape.circles +
        host.shape.arity removed := by
  let prepared :=
    ShapeCode.prepareSubstitution
      host.shape host.wellFormed removed
      gadget.shape.reverseBoundary
      (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
      gadget.boundaryCount_eq
  have hinput :
      prepared.code.circles =
        host.shape.circles + gadget.shape.circles := by
    simp [prepared, ShapeCode.reverseBoundary]
  have hbound := prepared.glueInterface_circles_le
  change prepared.glueInterface.circles ≤
    host.shape.circles + gadget.shape.circles +
      host.shape.arity removed
  omega

/-- The structural table-item count grows by at most the interface arity
beyond the sum of the two input counts. Signature payloads and binary index
widths are separate. -/
theorem itemCount_insertVertex_le {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertVertex removed gadget).itemCount ≤
      host.itemCount + gadget.itemCount +
        host.shape.arity removed := by
  have hcircles := host.insertVertex_circles_le removed gadget
  have houtput := (host.insertVertex removed gadget).itemCount_eq
  have hhost := host.itemCount_eq
  have hgadget := gadget.itemCount_eq
  rw [insertVertex_flagCount, insertVertex_vertexCount] at houtput
  omega

end Undec.Core.Holant.Diagram.OrderedGadget
