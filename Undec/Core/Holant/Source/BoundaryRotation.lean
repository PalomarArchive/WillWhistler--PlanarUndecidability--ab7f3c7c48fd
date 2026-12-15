module

public import Undec.Core.Holant.Source.CanonicalRotation
public import Undec.Core.Holant.Diagram.CodeBoundaryRelabel

/-!
# Cyclic rotation of an open boundary

A one-step cyclic shift only changes the chosen first boundary position. It
does not change the boundary-closed rotation system or its genus. This is
specific to cyclic shifts; an arbitrary boundary permutation need not
preserve a planar embedding.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- Rotate the chosen first external port by one step. -/
@[reducible]
def rotateBoundary (code : ShapeCode) : ShapeCode :=
  code.relabelBoundary (finRotate code.boundaryCount)

theorem rotateBoundary_wellFormed
    (code : ShapeCode) (hwellFormed : code.WellFormed) :
    code.rotateBoundary.WellFormed :=
  code.relabelBoundary_wellFormed hwellFormed
    (finRotate code.boundaryCount)

end Undec.Core.Holant.Diagram.ShapeCode

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

/-- Cyclically shifting the boundary leaves the canonical flag rotation
unchanged. -/
theorem canonicalRotation_rotateBoundary
    (code : ShapeCode) (hwellFormed : code.WellFormed) :
    canonicalRotation code.rotateBoundary
        (code.rotateBoundary_wellFormed hwellFormed) =
      canonicalRotation code hwellFormed := by
  apply Equiv.ext
  intro flag
  obtain ⟨slot, rfl⟩ :=
    (flagSlotEquiv code hwellFormed).surjective flag
  cases slot with
  | inl vertexPort =>
      rcases vertexPort with ⟨vertex, port⟩
      have hnew :=
        canonicalRotation_port code.rotateBoundary
          (code.rotateBoundary_wellFormed hwellFormed)
          vertex port
      have hold :=
        canonicalRotation_port code hwellFormed vertex port
      change
        (canonicalRotation code.rotateBoundary
          (code.rotateBoundary_wellFormed hwellFormed))
            (code.portFlag vertex port) =
          (canonicalRotation code hwellFormed)
            (code.portFlag vertex port)
      rw [hold]
      exact hnew
  | inr boundary =>
      let rotation := finRotate code.boundaryCount
      have hflag :
          code.rotateBoundary.boundaryFlag (rotation boundary) =
            code.boundaryFlag boundary := by
        change
          code.boundaryFlag (rotation.symm (rotation boundary)) =
            code.boundaryFlag boundary
        simp
      have hnew :=
        canonicalRotation_boundary code.rotateBoundary
          (code.rotateBoundary_wellFormed hwellFormed)
          (rotation boundary)
      have hold :=
        canonicalRotation_boundary code hwellFormed boundary
      change
        (canonicalRotation code.rotateBoundary
          (code.rotateBoundary_wellFormed hwellFormed))
            (code.boundaryFlag boundary) =
          (canonicalRotation code hwellFormed)
            (code.boundaryFlag boundary)
      rw [hold]
      rw [← hflag]
      have hright :
          code.rotateBoundary.boundaryFlag
              ((finRotate code.rotateBoundary.boundaryCount).symm
                (rotation boundary)) =
            code.boundaryFlag (rotation.symm boundary) := by
        change
          code.boundaryFlag
              (rotation.symm (rotation.symm (rotation boundary))) =
            code.boundaryFlag (rotation.symm boundary)
        rw [Equiv.symm_apply_apply]
      rw [← hright]
      exact hnew

/-- The full boundary-closed combinatorial map is identical after a cyclic
shift. -/
theorem canonicalMap_rotateBoundary
    (code : ShapeCode) (hwellFormed : code.WellFormed) :
    canonicalMap code.rotateBoundary
        (code.rotateBoundary_wellFormed hwellFormed) =
      canonicalMap code hwellFormed := by
  unfold canonicalMap canonicalEmbeddedShapeCode
    EmbeddedShapeCode.toMapCode
  congr 1
  funext flag
  exact congrArg
    (fun rotation : Equiv.Perm (Fin code.flagCount) => rotation flag)
    (canonicalRotation_rotateBoundary code hwellFormed)

/-- Cyclic boundary rotation preserves componentwise outer-planarity. -/
theorem rotateBoundary_isPlanar
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (hplanar : (canonicalMap code hwellFormed).IsPlanar) :
    (canonicalMap code.rotateBoundary
      (code.rotateBoundary_wellFormed hwellFormed)).IsPlanar := by
  rw [canonicalMap_rotateBoundary]
  exact hplanar

end Undec.Core.Holant.Source
