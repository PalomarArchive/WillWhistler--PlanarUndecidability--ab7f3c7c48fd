module

public import Undec.Core.Holant.Diagram.CodeBoundaryRelabel
public import Undec.Core.Holant.Diagram.CodeSubstitution

/-!
# Orientation-explicit dependent vertex substitution

This module fixes one source-sensitive variant of dependent vertex
substitution: before the gadget is inserted, its complete ordered boundary
is reversed.  The operation is named separately from canonical
`ShapeCode.substitute`, so a later planar or surface-preservation theorem
cannot hide its orientation convention in an index transport.

Only structural shape statements are proved here.  Tensor denotation,
raw-table effectivity, representation size, face splicing, genus
preservation, and bit-machine time have separate modules and audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- Re-express an interface-count equality after reversing the gadget
boundary.  Naming this proof keeps dependent transports at the
orientation-explicit API boundary rather than dispersing them through
downstream denotation theorems. -/
abbrev reversedBoundaryInterfaceEq
    (host : ShapeCode)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    gadget.reverseBoundary.boundaryCount =
      host.arity removed :=
  hinterface

/-- Substitute a gadget after reversing its complete ordered boundary.

The host boundary and every internal gadget table retain their original
orders.  Only the correspondence between the selected host ports and the
gadget boundary positions is reversed. -/
@[reducible]
noncomputable def substituteReversedBoundary
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    ShapeCode :=
  host.substitute hhost removed
    gadget.reverseBoundary
    (gadget.reverseBoundary_wellFormed hgadget)
    (reversedBoundaryInterfaceEq
      host removed gadget hinterface)

/-- Orientation-explicit substitution preserves the complete shape
invariant. -/
theorem substituteReversedBoundary_wellFormed
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (host.substituteReversedBoundary hhost removed
      gadget hgadget hinterface).WellFormed :=
  host.substitute_wellFormed hhost removed
    gadget.reverseBoundary
    (gadget.reverseBoundary_wellFormed hgadget)
    (reversedBoundaryInterfaceEq
      host removed gadget hinterface)

/-- Reversed-boundary substitution retains exactly the old host boundary
block. -/
@[simp]
theorem substituteReversedBoundary_boundaryCount
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (host.substituteReversedBoundary hhost removed
      gadget hgadget hinterface).boundaryCount =
      host.boundaryCount :=
  host.substitute_boundaryCount hhost removed
    gadget.reverseBoundary
    (gadget.reverseBoundary_wellFormed hgadget)
    (reversedBoundaryInterfaceEq
      host removed gadget hinterface)

/-- Reversed-boundary substitution removes the selected host vertex and
retains every gadget vertex. -/
@[simp]
theorem substituteReversedBoundary_vertexCount
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (host.substituteReversedBoundary hhost removed
      gadget hgadget hinterface).vertexCount =
      (host.vertexCount - 1) + gadget.vertexCount :=
  host.substitute_vertexCount hhost removed
    gadget.reverseBoundary
    (gadget.reverseBoundary_wellFormed hgadget)
    (reversedBoundaryInterfaceEq
      host removed gadget hinterface)

/-- Reversing the interface order changes no flag count. -/
@[simp]
theorem substituteReversedBoundary_flagCount
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount = host.arity removed) :
    (host.substituteReversedBoundary hhost removed
      gadget hgadget hinterface).flagCount =
      host.flagCount + gadget.flagCount -
        2 * host.arity removed :=
  host.substitute_flagCount hhost removed
    gadget.reverseBoundary
    (gadget.reverseBoundary_wellFormed hgadget)
    (reversedBoundaryInterfaceEq
      host removed gadget hinterface)

end Undec.Core.Holant.Diagram.ShapeCode
