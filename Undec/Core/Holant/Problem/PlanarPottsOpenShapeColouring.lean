module

public import Undec.Core.Holant.Problem.PlanarPottsOrderedShapeColouring
public import Undec.Core.Holant.Diagram.CodeBoundaryRelabel

/-!
# Proper colours on an open ordered map

An open shape has one boundary flag per external edge. Its boundary labels
are independent ports: requiring them all to have the same colour would
silently add a vertex to a gadget. This predicate constrains the internal
vertex rotations and every actual paired edge, while leaving boundary
colours independent until a later gluing operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

/-- Proper internal vertices and edges of an open ordered shape, with
independent boundary colours. -/
def OpenShapeProperThreeColouring
    (code : ShapeCode)
    (colour : Fin code.flagCount → Fin 3) : Prop :=
  (∀ vertex : Fin code.vertexCount,
    ∀ port : Fin (code.arity vertex),
      colour (code.portFlag vertex
        ((finRotate (code.arity vertex)).symm port)) =
        colour (code.portFlag vertex port)) ∧
    (∀ flag : Fin code.flagCount,
      colour (code.pairing flag) ≠ colour flag)

/-- A closed canonical map has one extra boundary-vertex constraint. It is
vacuous when the shape has no boundary positions. -/
theorem properThreeColouring_canonicalMap_iff_openShape
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.flagCount → Fin 3) :
    ProperThreeColouring (canonicalMap code hwell) colour ↔
      OpenShapeProperThreeColouring code colour ∧
        (∀ boundary : Fin code.boundaryCount,
          colour (code.boundaryFlag
            ((finRotate code.boundaryCount).symm boundary)) =
            colour (code.boundaryFlag boundary)) := by
  constructor
  · rintro ⟨hrotation, hpairing⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro vertex port
      rw [← canonicalRotation_port code hwell vertex port]
      exact hrotation _
    · intro flag
      exact hpairing flag
    · intro boundary
      rw [← canonicalRotation_boundary code hwell boundary]
      exact hrotation _
  · rintro ⟨⟨hport, hpairing⟩, hboundary⟩
    constructor
    · intro flag
      obtain ⟨slot, rfl⟩ :=
        (flagSlotEquiv code hwell).surjective flag
      cases slot with
      | inl vp =>
          rcases vp with ⟨vertex, port⟩
          change colour
              (canonicalRotation code hwell
                (code.portFlag vertex port)) =
              colour (code.portFlag vertex port)
          rw [canonicalRotation_port]
          exact hport vertex port
      | inr boundary =>
          change colour
              (canonicalRotation code hwell
                (code.boundaryFlag boundary)) =
              colour (code.boundaryFlag boundary)
          rw [canonicalRotation_boundary]
          exact hboundary boundary
    · exact hpairing

/-- Boundary relabelling changes only the names and order of external
positions. It preserves the internal proper-colouring predicate literally. -/
theorem openShapeProperThreeColouring_relabelBoundary_iff
    (code : ShapeCode)
    (permutation : Equiv.Perm (Fin code.boundaryCount))
    (colour : Fin code.flagCount → Fin 3) :
    OpenShapeProperThreeColouring
      (code.relabelBoundary permutation) colour ↔
        OpenShapeProperThreeColouring code colour :=
  Iff.rfl

/-- In particular reversing a gadget boundary never changes its internal
proper-colouring constraints; it only changes interface port matching. -/
theorem openShapeProperThreeColouring_reverseBoundary_iff
    (code : ShapeCode) (colour : Fin code.flagCount → Fin 3) :
    OpenShapeProperThreeColouring code.reverseBoundary colour ↔
      OpenShapeProperThreeColouring code colour :=
  openShapeProperThreeColouring_relabelBoundary_iff
    code Fin.revPerm colour

/-- A global permutation of the three colours preserves the internal
vertex and paired-edge constraints of an open shape. Boundary colours
remain independent and are permuted pointwise. -/
theorem openShapeProperThreeColouring_perm_iff
    (code : ShapeCode)
    (frame : Equiv.Perm (Fin 3))
    (colour : Fin code.flagCount → Fin 3) :
    OpenShapeProperThreeColouring code
        (fun flag => frame (colour flag)) ↔
      OpenShapeProperThreeColouring code colour := by
  constructor
  · rintro ⟨hrotation, hpairing⟩
    constructor
    · intro vertex port
      exact frame.injective (hrotation vertex port)
    · intro flag heq
      exact hpairing flag (congrArg frame heq)
  · rintro ⟨hrotation, hpairing⟩
    constructor
    · intro vertex port
      exact congrArg frame (hrotation vertex port)
    · intro flag heq
      exact hpairing flag (frame.injective heq)

end Undec.Core.Holant.Problem
