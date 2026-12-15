module

public import Undec.Core.Holant.Diagram.Code
public import Undec.Core.Holant.Source.CombinatorialMap

/-!
# Rotation systems for open half-edge diagram codes

An open diagram is closed for embedding purposes by treating all ordered
boundary flags as the darts of one distinguished outer vertex. Internal
port order and boundary order are read clockwise, while `rotation` is the
counterclockwise predecessor permutation. The resulting closed rotation
system is plane precisely when its combinatorial Euler characteristic is
two.

This finite convention certifies outerplanarity of the open diagram. It is
independent of the Four Colour Theorem and imports no colouring result.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

/-- `second` is the cyclic predecessor of `first` in a canonically ordered
nonempty `Fin` type.

The relation is also meaningful for `Fin 0`, where it is vacuous because
there are no arguments. -/
def IsCyclicPredecessor {count : ℕ}
    (first second : Fin count) : Prop :=
  (first.val = 0 ∧ second.val + 1 = count) ∨
    first.val = second.val + 1

/-- Cyclic predecessor is decidable by arithmetic on the finite indices. -/
instance instDecidableIsCyclicPredecessor {count : ℕ}
    (first second : Fin count) :
    Decidable (IsCyclicPredecessor first second) := by
  unfold IsCyclicPredecessor
  infer_instance

/-- A numeric half-edge shape together with a rotation of all its flags.

The well-formedness predicate fixes how this rotation interacts with
ordered tensor ports and with the distinguished outer boundary vertex. -/
structure EmbeddedShapeCode where
  /-- Underlying open half-edge shape. -/
  shape : ShapeCode
  /-- Counterclockwise predecessor around internal and outer vertices. -/
  rotation : Fin shape.flagCount → Fin shape.flagCount

namespace EmbeddedShapeCode

/-- Structural validity of an embedded open shape.

The rotation follows the reverse of the declared clockwise order at every
internal vertex and at the collapsed outer boundary vertex. Requiring it to
be bijective makes the resulting closed dart table directly usable as a
combinatorial map. -/
structure WellFormed (code : EmbeddedShapeCode) : Prop where
  /-- The underlying half-edge tables are valid. -/
  shape_wellFormed : code.shape.WellFormed
  /-- Rotation is a permutation of all flags. -/
  rotation_bijective : Function.Bijective code.rotation
  /-- Rotation follows cyclic predecessor order at each tensor vertex. -/
  rotation_portFlag :
    ∀ vertex firstPort secondPort,
      code.rotation (code.shape.portFlag vertex firstPort) =
          code.shape.portFlag vertex secondPort ↔
        IsCyclicPredecessor firstPort secondPort
  /-- Rotation follows cyclic predecessor order at the outer vertex. -/
  rotation_boundaryFlag :
    ∀ firstBoundary secondBoundary,
      code.rotation (code.shape.boundaryFlag firstBoundary) =
          code.shape.boundaryFlag secondBoundary ↔
        IsCyclicPredecessor firstBoundary secondBoundary

/-- Embedded-shape well-formedness is decidable from its finite tables. -/
instance instDecidableWellFormed (code : EmbeddedShapeCode) :
    Decidable code.WellFormed := by
  apply decidable_of_iff (
    code.shape.WellFormed ∧
    Function.Bijective code.rotation ∧
    (∀ vertex firstPort secondPort,
      code.rotation (code.shape.portFlag vertex firstPort) =
          code.shape.portFlag vertex secondPort ↔
        IsCyclicPredecessor firstPort secondPort) ∧
    (∀ firstBoundary secondBoundary,
      code.rotation (code.shape.boundaryFlag firstBoundary) =
          code.shape.boundaryFlag secondBoundary ↔
        IsCyclicPredecessor firstBoundary secondBoundary))
  constructor
  · rintro ⟨hshape, hrotation, hports, hboundary⟩
    exact
      { shape_wellFormed := hshape
        rotation_bijective := hrotation
        rotation_portFlag := hports
        rotation_boundaryFlag := hboundary }
  · intro h
    exact
      ⟨h.shape_wellFormed, h.rotation_bijective,
        h.rotation_portFlag, h.rotation_boundaryFlag⟩

/-- Close the boundary to one outer vertex and forget attachment labels,
obtaining a closed combinatorial map on the same flags. -/
def toMapCode (code : EmbeddedShapeCode) : MapCode where
  dartCount := code.shape.flagCount
  rotation := code.rotation
  pairing := code.shape.pairing

/-- A well-formed embedded shape gives a well-formed closed map code. -/
theorem toMapCode_wellFormed {code : EmbeddedShapeCode}
    (hwellFormed : code.WellFormed) :
    code.toMapCode.WellFormed :=
  ⟨hwellFormed.rotation_bijective,
    hwellFormed.shape_wellFormed.pairing_involutive,
    hwellFormed.shape_wellFormed.pairing_fixedPointFree⟩

/-- An embedded open diagram is outer-plane when its ordered boundary,
collapsed to one outer vertex, gives a connected genus-zero map.

This is the project's finite rotation-system definition of outerplanarity;
it does not assert or consume a separate topological drawing theorem. -/
def IsOuterPlane (code : EmbeddedShapeCode) : Prop :=
  code.WellFormed ∧ code.toMapCode.IsPlane

/-- Outerplanarity of a fixed embedded code is decidable. -/
instance instDecidableIsOuterPlane (code : EmbeddedShapeCode) :
    Decidable code.IsOuterPlane := by
  unfold IsOuterPlane
  infer_instance

/-- A structurally valid embedded open shape has prescribed orientable
genus after its ordered boundary is collapsed to the distinguished outer
vertex. -/
def HasGenus (code : EmbeddedShapeCode) (genus : ℕ) : Prop :=
  code.WellFormed ∧ code.toMapCode.HasGenus genus

/-- A prescribed genus claim for an embedded shape is decidable from its
finite rotation tables. -/
instance instDecidableHasGenus
    (code : EmbeddedShapeCode) (genus : ℕ) :
    Decidable (code.HasGenus genus) := by
  unfold HasGenus
  infer_instance

/-- Outer-plane embedded shapes are exactly embedded shapes of genus zero
under the common boundary-closure convention. -/
theorem isOuterPlane_iff_hasGenus_zero
    (code : EmbeddedShapeCode) :
    code.IsOuterPlane ↔ code.HasGenus 0 := by
  simp only [IsOuterPlane, HasGenus,
    code.toMapCode.isPlane_iff_hasGenus_zero]

/-- A well-formed outer-plane code has a well-formed closed map. -/
theorem map_wellFormed_of_isOuterPlane {code : EmbeddedShapeCode}
    (houter : code.IsOuterPlane) :
    code.toMapCode.WellFormed :=
  houter.2.1

/-- Outer-plane codes have genus zero after boundary closure. -/
theorem hasGenus_zero_of_isOuterPlane {code : EmbeddedShapeCode}
    (houter : code.IsOuterPlane) :
    code.toMapCode.HasGenus 0 :=
  (code.toMapCode.isPlane_iff_hasGenus_zero).mp houter.2

end EmbeddedShapeCode

end Undec.Core.Holant.Source
