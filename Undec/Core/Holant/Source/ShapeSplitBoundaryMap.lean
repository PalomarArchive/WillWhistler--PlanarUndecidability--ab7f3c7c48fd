module

public import Undec.Core.Holant.Source.CanonicalRotation

/-!
# A leaf-split map for an open shape

The canonical map joins every exposed boundary flag into one ordered
outer vertex. For geometric forest arguments it is useful first to
regard each exposed flag as its own degree-one vertex, retaining the
same internal vertex rotations and edge pairing. This file defines
that finite map; it makes no planarity claim.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

/-- Internal port rotations are unchanged, while every boundary slot
is fixed as a separate degree-one vertex. -/
noncomputable def splitBoundarySlotRotation (code : ShapeCode) :
    Equiv.Perm (FlagSlot code) :=
  Equiv.sumCongr
    (Equiv.sigmaCongrRight fun vertex =>
      (finRotate (code.arity vertex)).symm)
    (Equiv.refl (Fin code.boundaryCount))

/-- The corresponding permutation of the actual physical flags. -/
noncomputable def splitBoundaryRotation
    (code : ShapeCode) (hwell : code.WellFormed) :
    Equiv.Perm (Fin code.flagCount) :=
  (flagSlotEquiv code hwell).symm.trans
    ((splitBoundarySlotRotation code).trans (flagSlotEquiv code hwell))

@[simp] theorem splitBoundaryRotation_port
    (code : ShapeCode) (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (slot : Fin (code.arity vertex)) :
    splitBoundaryRotation code hwell (code.portFlag vertex slot) =
      code.portFlag vertex ((finRotate (code.arity vertex)).symm slot) := by
  simp [splitBoundaryRotation, splitBoundarySlotRotation]

@[simp] theorem splitBoundaryRotation_boundary
    (code : ShapeCode) (hwell : code.WellFormed)
    (boundary : Fin code.boundaryCount) :
    splitBoundaryRotation code hwell (code.boundaryFlag boundary) =
      code.boundaryFlag boundary := by
  simp [splitBoundaryRotation, splitBoundarySlotRotation]

/-- A structurally valid finite map with singleton boundary vertices
and unchanged internal edges. -/
noncomputable def splitBoundaryMap
    (code : ShapeCode) (hwell : code.WellFormed) : MapCode where
  dartCount := code.flagCount
  rotation := splitBoundaryRotation code hwell
  pairing := code.pairing

theorem splitBoundaryMap_wellFormed
    (code : ShapeCode) (hwell : code.WellFormed) :
    (splitBoundaryMap code hwell).WellFormed :=
  ⟨(splitBoundaryRotation code hwell).bijective,
    hwell.pairing_involutive, hwell.pairing_fixedPointFree⟩

end Undec.Core.Holant.Source
